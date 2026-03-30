from flask import Flask, render_template_string, request, redirect, jsonify
from pymodbus.client.sync import ModbusSerialClient
import threading
import time
import csv
import adafruit_dht
import board
from datetime import datetime, timedelta
import RPi.GPIO as GPIO
import json
import signal
import sys
import firebase_admin
from firebase_admin import credentials, firestore
import heapq
from zoneinfo import ZoneInfo
import uuid


# -----------------------------
# GPIO SETUP (ACTIVE HIGH RELAYS)
# -----------------------------
GPIO.setmode(GPIO.BCM)
GPIO.setwarnings(False)

# -----------------------------
# DHT22 CONFIG
# -----------------------------
DHT_PIN = board.D4
try:
    dht_device = adafruit_dht.DHT22(DHT_PIN)
    dht_available = True
except Exception as e:
    print("DHT22 init error:", e)
    dht_available = False

latest_dht = {"temp": 0, "hum": 0}

# -------------------------
# FERTILIZERS CONFIG (NPK SENSORS)
# Thresholds: N=2, P=2, K=5 (original values)
# Expanded to 10 sensors (F1-F10)
# Note: F4-F10 need proper port/relay configuration - update as needed
# =====================================================================
FERTILIZERS = {
    "F1":  {"port": "/dev/serial/by-path/platform-fd500000.pcie-pci-0000:01:00.0-usbv2-0:1.3.3:1.0-port0", "unit": 1, "relay": 27, "time": 0.1, "N": 45, "P": 45, "K": 30},
    "F2":  {"port": "/dev/serial/by-path/platform-fd500000.pcie-pci-0000:01:00.0-usbv2-0:1.3.4:1.0-port0", "unit": 1, "relay": 23,  "time": 0.1, "N": 45, "P": 45, "K": 30},
    "F3":  {"port": "/dev/serial/by-path/platform-fd500000.pcie-pci-0000:01:00.0-usbv2-0:1.3.1.1:1.0-port0", "unit": 1, "relay": 10,  "time": 0.1, "N": 45, "P":45, "K": 30},
    "F4":  {"port": "/dev/serial/by-path/platform-fd500000.pcie-pci-0000:01:00.0-usbv2-0:1.3.2.1:1.0-port0", "unit": 1, "relay": 3,  "time": 0.1, "N": 45, "P": 45, "K": 30},
    "F5":  {"port": "/dev/serial/by-path/platform-fd500000.pcie-pci-0000:01:00.0-usbv2-0:1.3.1.2:1.0-port0", "unit": 1, "relay": 17,  "time": 0.1, "N": 45, "P": 45, "K": 30},
    "F6":  {"port": "/dev/serial/by-path/platform-fd500000.pcie-pci-0000:01:00.0-usbv2-0:1.3.2.2:1.0-port0", "unit": 1, "relay": 5,  "time": 0.1, "N": 45, "P": 45, "K": 30},
    "F7":  {"port": "/dev/serial/by-path/platform-fd500000.pcie-pci-0000:01:00.0-usbv2-0:1.3.1.3:1.0-port0", "unit": 1, "relay": 7,  "time": 0.1, "N": 45, "P": 45, "K": 30},
    "F8":  {"port": "/dev/serial/by-path/platform-fd500000.pcie-pci-0000:01:00.0-usbv2-0:1.3.2.3:1.0-port0", "unit": 1, "relay": 8,  "time": 0.1, "N": 45, "P": 45, "K": 30},
    "F9":  {"port": "/dev/serial/by-path/platform-fd500000.pcie-pci-0000:01:00.0-usbv2-0:1.3.1.4:1.0-port0", "unit": 1, "relay": 6,  "time": 0.1, "N": 45, "P": 45, "K": 30},
    "F10": {"port": "/dev/serial/by-path/platform-fd500000.pcie-pci-0000:01:00.0-usbv2-0:1.3.2.4:1.0-port0", "unit": 1, "relay": 17, "time": 0.1, "N": 45, "P": 45, "K": 30},
}

BAUDRATE = 9600
READ_REGISTER = 0x001E
REGISTER_COUNT = 3
DELAY = 5
CSV_FILE = "fertilizers_log.csv"
COOLDOWN_HOURS = 2  # cooldown for fertilizers

# INIT RELAYS
for f in FERTILIZERS.values():
    GPIO.setup(f["relay"], GPIO.OUT)
    GPIO.output(f["relay"], GPIO.HIGH)

# DATA STORAGE
latest = {name: {"N":0, "P":0, "K":0} for name in FERTILIZERS}
watering = {name: False for name in FERTILIZERS}
cooldown = {name: 0 for name in FERTILIZERS}

# -----------------------------
# WATER SYSTEM CONFIG
# WATERING (one schedule for all) - waters all plants
# FERTILIZING (individual schedule for each NPK sensor) - dispenses 10 for each
# =====================================================================
WATER = {
    "relay": 2,
    "time": 0.1,       # relay pulse time
    "schedule": [],    # HH:MM strings for watering
    "active": False,
    "last_schedule_run": {}  # track schedule triggers
}
GPIO.setup(WATER["relay"], GPIO.OUT)
GPIO.output(WATER["relay"], GPIO.HIGH)

WATER_SCHEDULE_FILE = "water_schedule.json"
try:
    with open(WATER_SCHEDULE_FILE, "r") as f:
        data = json.load(f)
        WATER["schedule"] = [str(item) for item in data if isinstance(item, str)]
except (FileNotFoundError, json.JSONDecodeError):
    WATER["schedule"] = []
    with open(WATER_SCHEDULE_FILE, "w") as f:
        json.dump(WATER["schedule"], f)

FIREBASE_KEY_PATH = "/home/npksensor/firebase-key.json"
RASPI_ID = "raspi4"
PUMP_SECONDS_DEFAULT = 0.1
MANILA_TZ = ZoneInfo("Asia/Manila")
AUTO_TEMP_THRESHOLD_C = 40.0

ENV_COLLECTION = "environment_monitoring"
ENV_DOC = "dht22_hourly"
DHT_HOURLY_SOURCE = "dht22"
NPK_COLLECTION = "npk_sensor"

try:
    if not firebase_admin._apps:
        firebase_admin.initialize_app(credentials.Certificate(FIREBASE_KEY_PATH))
    db = firestore.client()
except Exception as e:
    db = None
    print(f"Firestore init error: {e}")

_watchers = []
_doc_known_keys = {
    "manual_watering": set(),
    "scheduled_watering": set(),
    "automatic_watering": set(),
}
_doc_inflight_keys = {
    "manual_watering": set(),
    "scheduled_watering": set(),
    "automatic_watering": set(),
}
_doc_lock = threading.Lock()

_schedule_cv = threading.Condition()
_scheduled_jobs_heap = []
_scheduled_job_keys = set()

_fert_watchers = []
_fert_doc_known_event_keys = {"1": set(), "2": set(), "3": set(), "4": set(), "5": set()}
_fert_doc_inflight_event_keys = {"1": set(), "2": set(), "3": set(), "4": set(), "5": set()}
_fert_doc_initialized = {"1": False, "2": False, "3": False, "4": False, "5": False}
_fert_lock = threading.Lock()

AUTOMATED_PLANTS_COLLECTION = "Automated_Plants"
AUTOMATED_PLANTS_DOC_TO_FERT = {"1": "F1", "2": "F2", "3": "F3", "4": "F4", "5": "F5"}
FERTILIZE_EVENTS_FIELD = "FertilizeEvents"
FERTILIZE_EVENTS_FIELD_ALT = "fertilizeEvents"
FERTILIZE_DEFAULT_DURATION_SEC = 5
FERTILIZE_GPIO_MAP = {"1": 27, "2": 23, "3": 10, "4": 3, "5": 17}
MANUAL_FERTILIZER_DURATION_SEC = 5
FERT_DEBUG = True


def _pump_on_for_seconds(seconds: float):
    pulse_sec = WATER.get("time", PUMP_SECONDS_DEFAULT)
    try:
        pulse_sec = float(pulse_sec)
    except Exception:
        pulse_sec = PUMP_SECONDS_DEFAULT
    if pulse_sec <= 0:
        pulse_sec = PUMP_SECONDS_DEFAULT
    if WATER["active"]:
        print("Pump request ignored: pump already active")
        return
    WATER["active"] = True
    try:
        print(f"PUMP ON ({pulse_sec}s)")
        GPIO.output(WATER["relay"], GPIO.LOW)
        time.sleep(pulse_sec)
    finally:
        GPIO.output(WATER["relay"], GPIO.HIGH)
        WATER["active"] = False
        print("PUMP OFF")


def _fertilize_on_for_seconds(doc_id: str, seconds: float):
    pin = FERTILIZE_GPIO_MAP.get(str(doc_id))
    if pin is None:
        print(f"[FERT] No GPIO mapping for Automated_Plants/{doc_id}")
        return

    if seconds is None:
        seconds = FERTILIZE_DEFAULT_DURATION_SEC
    try:
        seconds = float(seconds)
    except Exception:
        seconds = FERTILIZE_DEFAULT_DURATION_SEC
    if seconds <= 0:
        seconds = FERTILIZE_DEFAULT_DURATION_SEC

    GPIO.setup(pin, GPIO.OUT)
    GPIO.output(pin, GPIO.HIGH)
    print(f"[FERT] GPIO trigger doc={doc_id} pin=GPIO{pin} duration={seconds}s")
    start_ts = time.time()
    print(f"[FERT] RELAY ON doc={doc_id} pin=GPIO{pin} at={start_ts}")
    try:
        GPIO.output(pin, GPIO.LOW)
        time.sleep(seconds)
    finally:
        GPIO.output(pin, GPIO.HIGH)
        end_ts = time.time()
        print(f"[FERT] RELAY OFF doc={doc_id} pin=GPIO{pin} at={end_ts} elapsed={end_ts - start_ts:.3f}s")


def _field_seconds(field_value: dict) -> float:
    if not isinstance(field_value, dict):
        return PUMP_SECONDS_DEFAULT
    for k in ("seconds", "durationSeconds", "duration", "secs"):
        if k in field_value:
            return field_value.get(k)
    if "durationSec" in field_value:
        return field_value.get("durationSec")
    return PUMP_SECONDS_DEFAULT


def _is_processed(field_value: dict) -> bool:
    if not isinstance(field_value, dict):
        return False
    return field_value.get("processed") is True


def _mark_field_processed(doc_name: str, field_key: str):
    doc_ref = db.collection("water_management").document(doc_name)
    doc_ref.update({
        f"{field_key}.processed": True,
        f"{field_key}.processedAt": firestore.SERVER_TIMESTAMP,
        f"{field_key}.processedBy": RASPI_ID,
    })


def _mark_field_missed(doc_name: str, field_key: str):
    doc_ref = db.collection("water_management").document(doc_name)
    doc_ref.update({
        f"{field_key}.missed": True,
        f"{field_key}.missedAt": firestore.SERVER_TIMESTAMP,
        f"{field_key}.missedBy": RASPI_ID,
        f"{field_key}.processed": True,
        f"{field_key}.processedAt": firestore.SERVER_TIMESTAMP,
        f"{field_key}.processedBy": RASPI_ID,
    })


def _mark_field_skipped(doc_name: str, field_key: str, reason: str):
    doc_ref = db.collection("water_management").document(doc_name)
    doc_ref.update({
        f"{field_key}.skipped": True,
        f"{field_key}.skippedReason": str(reason),
        f"{field_key}.skippedAt": firestore.SERVER_TIMESTAMP,
        f"{field_key}.skippedBy": RASPI_ID,
        f"{field_key}.processed": True,
        f"{field_key}.processedAt": firestore.SERVER_TIMESTAMP,
        f"{field_key}.processedBy": RASPI_ID,
    })


def _process_manual_field(field_key: str, field_value: dict):
    if db is None:
        print("Firestore not initialized; cannot process manual watering")
        return

    if _is_processed(field_value):
        print(f"Ignored manual_watering.{field_key}: already processed")
        return

    seconds = _field_seconds(field_value)
    print(f"Manual trigger {field_key} -> pump {seconds}s")
    _pump_on_for_seconds(seconds)
    _mark_field_processed("manual_watering", field_key)
    print(f"Manual marked processed {field_key}")


def _parse_schedule_datetime(field_value: dict):
    if not isinstance(field_value, dict):
        return None
    scheduled_at = field_value.get("scheduledAt")
    if scheduled_at:
        try:
            if isinstance(scheduled_at, datetime):
                dt = scheduled_at
            else:
                dt = None
            if dt is not None:
                if dt.tzinfo is None:
                    dt = dt.replace(tzinfo=ZoneInfo("UTC"))
                return dt.astimezone(MANILA_TZ)
        except Exception:
            pass
    date_s = field_value.get("scheduledDate")
    time24 = field_value.get("scheduledTime24")
    if not date_s or not time24:
        return None
    try:
        dt = datetime.strptime(f"{date_s} {time24}", "%Y-%m-%d %H:%M")
        return dt.replace(tzinfo=MANILA_TZ)
    except Exception:
        return None


def _queue_scheduled_field(field_key: str, field_value: dict):
    if db is None:
        print("Firestore not initialized; cannot queue scheduled watering")
        return

    if _is_processed(field_value):
        print(f"Ignored scheduled_watering.{field_key}: already processed")
        return

    run_dt = _parse_schedule_datetime(field_value)
    if run_dt is None:
        print(f"Scheduled ignored {field_key}: missing/invalid date or time24")
        _mark_field_skipped("scheduled_watering", field_key, "missing_or_invalid_date_time24")
        return

    now_dt = datetime.now(MANILA_TZ)
    if run_dt <= now_dt:
        print(f"Scheduled missed {field_key}: time in the past ({run_dt.isoformat()})")
        _mark_field_missed("scheduled_watering", field_key)
        return

    seconds = _field_seconds(field_value)
    run_ts = run_dt.timestamp()
    with _schedule_cv:
        if field_key in _scheduled_job_keys:
            print(f"Scheduled already queued: {field_key}")
            return
        _scheduled_job_keys.add(field_key)
        heapq.heappush(_scheduled_jobs_heap, (run_ts, field_key, seconds))
        _schedule_cv.notify()
    print(f"Scheduled queued {field_key} at {run_dt.isoformat()} for {seconds}s")


def _scheduled_worker():
    while True:
        with _schedule_cv:
            while not _scheduled_jobs_heap:
                _schedule_cv.wait()
            run_ts, field_key, seconds = _scheduled_jobs_heap[0]
            now_ts = datetime.now(MANILA_TZ).timestamp()
            delay = run_ts - now_ts
            if delay > 0:
                _schedule_cv.wait(timeout=delay)
                continue
            heapq.heappop(_scheduled_jobs_heap)

        try:
            print(f"Scheduled trigger {field_key} -> pump {seconds}s")
            _pump_on_for_seconds(seconds)
            _mark_field_processed("scheduled_watering", field_key)
            print(f"Scheduled marked processed {field_key}")
        except Exception as e:
            print(f"Error running scheduled job {field_key}: {e}")
        finally:
            with _schedule_cv:
                _scheduled_job_keys.discard(field_key)


def _process_automatic_field(field_key: str, field_value: dict):
    if db is None:
        print("Firestore not initialized; cannot process automatic watering")
        return

    if _is_processed(field_value):
        print(f"Ignored automatic_watering.{field_key}: already processed")
        return

    if not isinstance(field_value, dict) or ("tempC" not in field_value) or ("hum" not in field_value):
        print(f"Automatic ignored {field_key}: missing tempC/hum")
        _mark_field_skipped("automatic_watering", field_key, "missing_tempC_or_hum")
        return

    try:
        temp_c = float(field_value.get("tempC"))
    except Exception:
        temp_c = None

    if temp_c is None:
        print(f"Automatic ignored {field_key}: invalid tempC")
        _mark_field_skipped("automatic_watering", field_key, "invalid_tempC")
        return

    if temp_c < AUTO_TEMP_THRESHOLD_C:
        print(f"Automatic skipped {field_key}: tempC {temp_c} < {AUTO_TEMP_THRESHOLD_C}")
        _mark_field_skipped("automatic_watering", field_key, "temp_below_threshold")
        return

    seconds = _field_seconds(field_value)
    print(f"Automatic trigger {field_key} (tempC={temp_c}) -> pump {seconds}s")
    _pump_on_for_seconds(seconds)
    _mark_field_processed("automatic_watering", field_key)
    print(f"Automatic marked processed {field_key}")


def _dht_hourly_logger():
    while True:
        now = datetime.now(MANILA_TZ)
        next_run = (now.replace(minute=0, second=0, microsecond=0) + timedelta(hours=1))
        sleep_sec = (next_run - now).total_seconds()
        if sleep_sec > 0:
            time.sleep(sleep_sec)

        if db is None:
            print("Firestore not initialized; skipping DHT hourly log")
            time.sleep(60)
            continue

        if not dht_available:
            print("DHT22 not available; skipping DHT hourly log")
            time.sleep(60)
            continue

        temp_c = None
        hum = None
        last_err = None
        for _ in range(5):
            try:
                t = dht_device.temperature
                h = dht_device.humidity
                if t is None or h is None:
                    raise RuntimeError("DHT returned None")
                temp_c = float(t)
                hum = float(h)
                break
            except Exception as e:
                last_err = e
                time.sleep(2)

        if temp_c is None or hum is None:
            print(f"DHT22 hourly read failed: {last_err}")
            continue

        ts = datetime.now(MANILA_TZ).replace(second=0, microsecond=0)
        field_key = uuid.uuid4().hex
        payload = {
            field_key: {
                "tempC": temp_c,
                "hum": hum,
                "recordedAt": firestore.SERVER_TIMESTAMP,
                "date": ts.strftime("%Y-%m-%d"),
                "time24": ts.strftime("%H:%M"),
                "source": DHT_HOURLY_SOURCE,
                "device": RASPI_ID,
            }
        }

        try:
            db.collection(ENV_COLLECTION).document(ENV_DOC).set(payload, merge=True)
            print(f"DHT22 hourly logged {field_key} | Temp:{temp_c}C Hum:{hum}%")
        except Exception as e:
            print(f"Firestore DHT hourly write error: {e}")


_npk_hourly_lock = threading.Lock()


def _npk_hourly_logger():
    while True:
        now = datetime.now(MANILA_TZ)
        next_run = (now.replace(minute=0, second=0, microsecond=0) + timedelta(hours=1))
        sleep_sec = (next_run - now).total_seconds()
        if sleep_sec > 0:
            time.sleep(sleep_sec)

        if db is None:
            print("Firestore not initialized; skipping NPK hourly log")
            time.sleep(60)
            continue

        if not _npk_hourly_lock.acquire(blocking=False):
            print("NPK hourly logger busy; skipping this cycle")
            continue

        try:
            ts = datetime.now(MANILA_TZ).replace(second=0, microsecond=0)
            date_s = ts.strftime("%Y-%m-%d")
            time_s = ts.strftime("%H:%M")

            batch = db.batch()
            for doc_id in range(1, 11):
                fert_key = f"F{doc_id}"
                reading = latest.get(fert_key) or {}
                try:
                    N = float(reading.get("N", 0))
                    P = float(reading.get("P", 0))
                    K = float(reading.get("K", 0))
                except Exception:
                    N, P, K = 0.0, 0.0, 0.0

                field_key = uuid.uuid4().hex
                payload = {
                    field_key: {
                        "N": N,
                        "P": P,
                        "K": K,
                        "time": time_s,
                        "date": date_s,
                        "recordedAt": firestore.SERVER_TIMESTAMP,
                        "device": RASPI_ID,
                    }
                }

                doc_ref = db.collection(NPK_COLLECTION).document(str(doc_id))
                batch.set(doc_ref, payload, merge=True)

            batch.commit()
            print(f"NPK hourly logged for docs 1-10 at {date_s} {time_s}")
        except Exception as e:
            print(f"Firestore NPK hourly write error: {e}")
        finally:
            _npk_hourly_lock.release()


def _fert_event_duration_sec(event: dict) -> float:
    if not isinstance(event, dict):
        return FERTILIZE_DEFAULT_DURATION_SEC
    for k in ("durationSec", "durationSeconds", "seconds", "secs", "duration"):
        if k in event:
            try:
                v = float(event.get(k))
                return v if v > 0 else FERTILIZE_DEFAULT_DURATION_SEC
            except Exception:
                return FERTILIZE_DEFAULT_DURATION_SEC
    return FERTILIZE_DEFAULT_DURATION_SEC


def _fert_event_should_process(event: dict) -> bool:
    if not isinstance(event, dict):
        return False
    if event.get("processed") is True:
        return False
    action = event.get("action")
    if action is None:
        return True
    return action == "fertilize"


def _mark_fert_event_processed(doc_id: str, event_id: str, *, mode: str, field_name: str, flat_key: str | None = None):
    doc_ref = db.collection(AUTOMATED_PLANTS_COLLECTION).document(str(doc_id))

    if mode == "map":
        doc_ref.update({
            f"{field_name}.{event_id}.processed": True,
            f"{field_name}.{event_id}.processedAt": firestore.SERVER_TIMESTAMP,
            f"{field_name}.{event_id}.processedBy": RASPI_ID,
        })
        return

    if mode == "flat" and flat_key:
        doc_ref.update({
            f"{flat_key}.processed": True,
            f"{flat_key}.processedAt": firestore.SERVER_TIMESTAMP,
            f"{flat_key}.processedBy": RASPI_ID,
        })
        return

    raise ValueError("Unsupported fertilize event update mode")


def _extract_fert_events(data: dict):
    if not isinstance(data, dict):
        return (None, None, {})

    events = {}
    for prefix in (f"{FERTILIZE_EVENTS_FIELD}.", f"{FERTILIZE_EVENTS_FIELD_ALT}."):
        for k, v in data.items():
            if isinstance(k, str) and k.startswith(prefix) and isinstance(v, dict):
                event_id = k[len(prefix):]
                if event_id:
                    events[event_id] = (k, v)
        if events:
            return ("flat", prefix[:-1], events)

    for field_name in (FERTILIZE_EVENTS_FIELD, FERTILIZE_EVENTS_FIELD_ALT):
        maybe_map = data.get(field_name)
        if isinstance(maybe_map, dict) and maybe_map:
            return ("map", field_name, maybe_map)

    return (None, None, {})


def _process_fert_event(doc_id: str, event_id: str, event: dict):
    try:
        if db is None:
            print("Firestore not initialized; cannot process fertilize events")
            return

        if not _fert_event_should_process(event):
            print(f"Ignored fertilize event {doc_id}.{event_id}")
            return

        secs = _fert_event_duration_sec(event)
        print(f"[FERT] Processing event doc={doc_id} id={event_id} secs={secs}")
        _fertilize_on_for_seconds(doc_id, secs)
        if isinstance(event, dict) and "__flatKey" in event:
            _mark_fert_event_processed(
                doc_id,
                event_id,
                mode="flat",
                field_name=str(event.get("__fieldName") or FERTILIZE_EVENTS_FIELD_ALT),
                flat_key=event.get("__flatKey"),
            )
        else:
            _mark_fert_event_processed(
                doc_id,
                event_id,
                mode="map",
                field_name=str(event.get("__fieldName") or FERTILIZE_EVENTS_FIELD_ALT),
            )
        print(f"[FERT] Marked processed {doc_id}.{event_id}")
    except Exception as e:
        print(f"[FERT] Error processing {doc_id}.{event_id}: {e}")
    finally:
        with _fert_lock:
            _fert_doc_inflight_event_keys[str(doc_id)].discard(event_id)


def _on_fert_doc_snapshot(doc_id: str):
    def _handler(doc_snapshots, changes, read_time):
        if not doc_snapshots:
            return
        snap = doc_snapshots[0]
        data = snap.to_dict() or {}
        print(f"[FERT] Snapshot received {AUTOMATED_PLANTS_COLLECTION}/{doc_id}")
        print(f"[FERT] Document data keys: {list(data.keys())}")
        mode, field_name, events_obj = _extract_fert_events(data)
        if mode is None:
            print(f"[FERT] No {FERTILIZE_EVENTS_FIELD}/{FERTILIZE_EVENTS_FIELD_ALT} events found")
            current_keys = set()
            events_map = {}
        elif mode == "map":
            events_map = events_obj
            current_keys = set(events_map.keys())
        else:
            events_map = events_obj
            current_keys = set(events_map.keys())

        with _fert_lock:
            known = _fert_doc_known_event_keys[str(doc_id)]
            inflight = _fert_doc_inflight_event_keys[str(doc_id)]
            new_keys = current_keys - known
            known.update(current_keys)
            first_snapshot = not _fert_doc_initialized[str(doc_id)]
            if first_snapshot:
                _fert_doc_initialized[str(doc_id)] = True

        print(f"[FERT] Event keys now: {sorted(current_keys)}")
        print(f"[FERT] New keys detected: {sorted(new_keys)}")

        if first_snapshot:
            print(f"[FERT] Initial snapshot for {AUTOMATED_PLANTS_COLLECTION}/{doc_id} - will not trigger existing events")
            return

        for event_id in sorted(new_keys):
            if mode == "flat":
                flat_key, raw_event = events_map.get(event_id, (None, None))
                event = dict(raw_event) if isinstance(raw_event, dict) else raw_event
                if isinstance(event, dict) and flat_key:
                    event["__flatKey"] = flat_key
                    event["__fieldName"] = field_name
            else:
                event = events_map.get(event_id)
                if isinstance(event, dict):
                    event["__fieldName"] = field_name

            if not _fert_event_should_process(event):
                print(f"[FERT] Skipping event {doc_id}.{event_id}: already processed or invalid")
                continue
            with _fert_lock:
                if event_id in inflight:
                    print(f"[FERT] Skipping event {doc_id}.{event_id}: already inflight")
                    continue
                inflight.add(event_id)
            threading.Thread(target=_process_fert_event, args=(str(doc_id), event_id, event), daemon=True).start()

    return _handler


def start_firestore_fertilize_listeners():
    if db is None:
        print("Firestore not initialized; fertilize listeners not started")
        return

    for doc_id in ("1", "2", "3", "4", "5"):
        try:
            doc_ref = db.collection(AUTOMATED_PLANTS_COLLECTION).document(doc_id)
            with _fert_lock:
                _fert_doc_known_event_keys[doc_id] = set()
                _fert_doc_inflight_event_keys[doc_id] = set()

            print(f"[FERT] Attaching listener to {AUTOMATED_PLANTS_COLLECTION}/{doc_id}")
            w = doc_ref.on_snapshot(_on_fert_doc_snapshot(doc_id))
            _fert_watchers.append(w)
            print(f"[FERT] Listener attached: {AUTOMATED_PLANTS_COLLECTION}/{doc_id}")

            if FERT_DEBUG:
                try:
                    snap = doc_ref.get()
                    data = snap.to_dict() or {}
                    events = data.get(FERTILIZE_EVENTS_FIELD) or {}
                    keys = list(events.keys()) if isinstance(events, dict) else []
                    print(
                        f"[FERT] DEBUG get {AUTOMATED_PLANTS_COLLECTION}/{doc_id}: "
                        f"exists={snap.exists} eventsType={type(events)} eventsCount={len(keys)}"
                    )
                except Exception as e:
                    print(f"[FERT] DEBUG get failed for {AUTOMATED_PLANTS_COLLECTION}/{doc_id}: {e}")
        except Exception as e:
            print(f"Failed to start fertilize listener for {doc_id}: {e}")


def _on_doc_snapshot(doc_name: str):
    def _handler(doc_snapshots, changes, read_time):
        if not doc_snapshots:
            return

        snap = doc_snapshots[0]
        data = snap.to_dict() or {}
        current_keys = {k for k, v in data.items() if isinstance(v, dict)}

        with _doc_lock:
            known = _doc_known_keys[doc_name]
            inflight = _doc_inflight_keys[doc_name]
            new_keys = current_keys - known
            known.update(current_keys)

        candidate_keys = [k for k in (sorted(new_keys) if new_keys else [])]
        if not candidate_keys:
            return

        for field_key in candidate_keys:
            with _doc_lock:
                if field_key in inflight:
                    continue
                inflight.add(field_key)
            field_value = data.get(field_key)

            def _runner():
                try:
                    if doc_name == "manual_watering":
                        if not _is_processed(field_value):
                            _process_manual_field(field_key, field_value)
                    elif doc_name == "scheduled_watering":
                        if not _is_processed(field_value):
                            _queue_scheduled_field(field_key, field_value)
                    elif doc_name == "automatic_watering":
                        if not _is_processed(field_value):
                            _process_automatic_field(field_key, field_value)
                finally:
                    with _doc_lock:
                        _doc_inflight_keys[doc_name].discard(field_key)

            threading.Thread(target=_runner, daemon=True).start()

    return _handler


def start_firestore_watering_listeners():
    if db is None:
        print("Firestore not initialized; listeners not started")
        return

    for doc_name in ("manual_watering", "scheduled_watering", "automatic_watering"):
        try:
            doc_ref = db.collection("water_management").document(doc_name)
            first = doc_ref.get().to_dict() or {}
            pending_unprocessed = [
                k for k, v in first.items()
                if isinstance(v, dict) and (v.get("processed") is not True)
            ]
            if doc_name == "scheduled_watering":
                now_dt = datetime.now(MANILA_TZ)
                keep = []
                for field_key in pending_unprocessed:
                    fv = first.get(field_key)
                    run_dt = _parse_schedule_datetime(fv)
                    if run_dt is not None and run_dt > now_dt:
                        keep.append(field_key)
                pending_unprocessed = keep
            else:
                pending_unprocessed = []
            with _doc_lock:
                _doc_known_keys[doc_name] = {k for k, v in first.items() if isinstance(v, dict)}
                _doc_inflight_keys[doc_name] = set()
            w = doc_ref.on_snapshot(_on_doc_snapshot(doc_name))
            _watchers.append(w)
            print(f"Listener started: water_management/{doc_name}")

            for field_key in sorted(pending_unprocessed):
                field_value = first.get(field_key)
                with _doc_lock:
                    if field_key in _doc_inflight_keys[doc_name]:
                        continue
                    _doc_inflight_keys[doc_name].add(field_key)

                def _initial_runner():
                    try:
                        if doc_name == "manual_watering":
                            _process_manual_field(field_key, field_value)
                        elif doc_name == "scheduled_watering":
                            _queue_scheduled_field(field_key, field_value)
                        elif doc_name == "automatic_watering":
                            _process_automatic_field(field_key, field_value)
                    finally:
                        with _doc_lock:
                            _doc_inflight_keys[doc_name].discard(field_key)

                threading.Thread(target=_initial_runner, daemon=True).start()
        except Exception as e:
            print(f"Failed to start listener for {doc_name}: {e}")

def save_water_schedule():
    with open(WATER_SCHEDULE_FILE, "w") as f:
        json.dump(WATER["schedule"], f)

# FERTILIZING SCHEDULE (separate schedule for each fertilizer - F1 to F10)
FERTILIZER_SCHEDULE = {
    "F1": [],
    "F2": [],
    "F3": [],
    "F4": [],
    "F5": [],
    "F6": [],
    "F7": [],
    "F8": [],
    "F9": [],
    "F10": []
}

FERTILIZER_SCHEDULE_FILE = "fertilizer_schedule.json"
try:
    with open(FERTILIZER_SCHEDULE_FILE, "r") as f:
        data = json.load(f)
        for fert_name in FERTILIZER_SCHEDULE:
            if fert_name in data:
                FERTILIZER_SCHEDULE[fert_name] = [str(item) for item in data[fert_name] if isinstance(item, str)]
except (FileNotFoundError, json.JSONDecodeError):
    with open(FERTILIZER_SCHEDULE_FILE, "w") as f:
        json.dump(FERTILIZER_SCHEDULE, f)

def save_fertilizer_schedule():
    with open(FERTILIZER_SCHEDULE_FILE, "w") as f:
        json.dump(FERTILIZER_SCHEDULE, f)

# -----------------------------
# CREATE CSV
# -----------------------------
try:
    with open(CSV_FILE, "x", newline="") as f:
        writer = csv.writer(f)
        header = ["Timestamp"]
        for name in FERTILIZERS:
            header += [f"{name}_N", f"{name}_P", f"{name}_K"]
        writer.writerow(header)
except FileExistsError:
    pass

# -----------------------------
# FLASK DASHBOARD
# -----------------------------
app = Flask(__name__)
HTML = """
<!doctype html>
<html>
<head>
<title>Fertilizers & Water Dashboard</title>
<script>
async function updateDashboard() {
    const response = await fetch("/data");
    const data = await response.json();

    for (const name in data.latest) {
        document.getElementById(name).innerText = `N:${data.latest[name].N} P:${data.latest[name].P} K:${data.latest[name].K}`;
    }

    for (const name in data.cooldown) {
        const statusElem = document.getElementById(name+"_status");
        const info = data.cooldown[name];
        if(info.status==="WATERING"){
            statusElem.innerText="WATERING";
            statusElem.style.color="red";
        } else if(info.status==="COOLDOWN"){
            statusElem.innerText=`COOLDOWN (${info.remaining} min)`;
            statusElem.style.color="orange";
        } else {
            statusElem.innerText="IDLE";
            statusElem.style.color="green";
        }
    }

    document.getElementById("water_status").innerText = data.WATER_active?"WATERING":"IDLE";
    document.getElementById("water_status").style.color = data.WATER_active?"red":"green";

    document.getElementById("temp").innerText = data.TEMP+" °C";
    document.getElementById("hum").innerText = data.HUM+" %";
}
setInterval(updateDashboard, 5000);
window.onload = updateDashboard;
</script>
</head>
<body>
<h1>Fertilizers & Water Dashboard</h1>

<h2>Fertilizers</h2>
{% for name, data in latest.items() %}
<div style="border:1px solid black; padding:10px; margin:10px;">
<b>{{ name }}</b><br>
<span id="{{ name }}">N: {{ data.N }} P: {{ data.P }} K: {{ data.K }}</span><br>
Status: <span id="{{ name }}_status" style="color:green">IDLE</span>
<form method="POST" action="/manual_fertilizer">
<input type="hidden" name="name" value="{{ name }}">
<button>MANUAL ON</button>
</form>
</div>
{% endfor %}

<h2>Water System</h2>
<div style="border:1px solid black; padding:10px; margin:10px;">
Status: <span id="water_status" style="color:{{ 'red' if WATER.active else 'green' }}">
{% if WATER.active %}WATERING{% else %}IDLE{% endif %}
</span>
<form method="POST" action="/manual_water" style="margin-top:10px;">
<button name="cmd" value="on">MANUAL ON</button>
<button name="cmd" value="off">MANUAL OFF</button>
</form>

<h3>Schedule Management</h3>
<ul id="schedule_list">
{% for start in WATER.schedule %}
<li>{{ start }}
<form method="POST" action="/remove_schedule" style="display:inline;">
<input type="hidden" name="start" value="{{ start }}">
<button>Remove</button>
</form>
</li>
{% endfor %}
</ul>

<form method="POST" action="/add_schedule" style="margin-top:10px;">
Add Start Time: <input type="time" name="start" required>
<button>Add Schedule</button>
</form>
</div>

<h2>Environment</h2>
Temperature: <span id="temp">{{ TEMP }}</span> °C<br>
Humidity: <span id="hum">{{ HUM }}</span> %
</body>
</html>
"""

# -----------------------------
# FLASK ROUTES
# -----------------------------
@app.route("/", methods=["GET"])
def index():
    return render_template_string(HTML,
                                  TEMP=latest_dht["temp"],
                                  HUM=latest_dht["hum"],
                                  latest=latest,
                                  WATER=WATER)

@app.route("/data")
def data():
    now = time.time()
    cooldown_status={}
    for name in FERTILIZERS:
        if watering[name]:
            status="WATERING"
            remaining=0
        else:
            elapsed = now - cooldown[name]
            if elapsed < COOLDOWN_HOURS*3600:
                status="COOLDOWN"
                remaining=int((COOLDOWN_HOURS*3600 - elapsed)//60)
            else:
                status="IDLE"
                remaining=0
        cooldown_status[name]={"status":status,"remaining":remaining}

    return jsonify({
        "latest": latest,
        "cooldown": cooldown_status,
        "WATER_active": WATER["active"],
        "TEMP": latest_dht["temp"],
        "HUM": latest_dht["hum"],
        "water_schedule": WATER["schedule"],
        "fertilizer_schedule": FERTILIZER_SCHEDULE,
        "fertilizer_thresholds": {name: {"N": cfg["N"], "P": cfg["P"], "K": cfg["K"]} for name, cfg in FERTILIZERS.items()}
    })

@app.route("/manual_fertilizer", methods=["POST"])
def manual_fertilizer():
    name = request.form["name"]
    pin = FERTILIZERS[name]["relay"]
    secs = float(MANUAL_FERTILIZER_DURATION_SEC)
    if secs <= 0:
        secs = 0.1
    GPIO.setup(pin, GPIO.OUT)
    GPIO.output(pin, GPIO.HIGH)
    start_ts = time.time()
    print(f"{name} MANUAL RELAY ON pin=GPIO{pin} at={start_ts}")
    try:
        GPIO.output(pin, GPIO.LOW)
        time.sleep(secs)
    finally:
        GPIO.output(pin, GPIO.HIGH)
        end_ts = time.time()
        print(f"{name} MANUAL RELAY OFF pin=GPIO{pin} at={end_ts} elapsed={end_ts - start_ts:.3f}s")
    watering[name]=False
    cooldown[name]=time.time()
    print(f"{name} MANUAL FERTILIZER ON")
    return redirect("/")

@app.route("/manual_water", methods=["POST"])
def manual_water():
    cmd=request.form["cmd"]
    if cmd=="on" and not WATER["active"]:
        threading.Thread(target=water_auto, daemon=True).start()
    elif cmd=="off":
        GPIO.output(WATER["relay"], GPIO.HIGH)
        WATER["active"]=False
        print("WATER MANUAL OFF")
    return redirect("/")

@app.route("/add_schedule", methods=["POST"])
def add_schedule():
    start=str(request.form["start"])
    if start not in WATER["schedule"]:
        WATER["schedule"].append(start)
        WATER["schedule"].sort()
        save_water_schedule()
        print(f"Added WATER schedule: {start}")
    return redirect("/")

@app.route("/remove_schedule", methods=["POST"])
def remove_schedule():
    start=str(request.form["start"])
    if start in WATER["schedule"]:
        WATER["schedule"].remove(start)
        save_water_schedule()
        print(f"Removed WATER schedule: {start}")
    return redirect("/")

# =====================================================================
# FERTILIZER SCHEDULE API (separate schedules for F1, F2, F3)
# =====================================================================
@app.route("/add_fertilizer_schedule", methods=["POST"])
def add_fertilizer_schedule():
    try:
        data = request.get_json()
        fertilizer = data.get("fertilizer", "").upper()
        schedule_time = str(data.get("time", ""))
        
        if fertilizer in FERTILIZER_SCHEDULE:
            if schedule_time not in FERTILIZER_SCHEDULE[fertilizer]:
                FERTILIZER_SCHEDULE[fertilizer].append(schedule_time)
                FERTILIZER_SCHEDULE[fertilizer].sort()
                save_fertilizer_schedule()
                print(f"Added {fertilizer} fertilizer schedule: {schedule_time}")
                return jsonify({"status": "ok", "message": f"Schedule added for {fertilizer}"})
        return jsonify({"status": "error", "message": "Invalid fertilizer"})
    except Exception as e:
        return jsonify({"status": "error", "message": str(e)})

@app.route("/remove_fertilizer_schedule", methods=["POST"])
def remove_fertilizer_schedule():
    try:
        data = request.get_json()
        fertilizer = data.get("fertilizer", "").upper()
        schedule_time = str(data.get("time", ""))
        
        if fertilizer in FERTILIZER_SCHEDULE:
            if schedule_time in FERTILIZER_SCHEDULE[fertilizer]:
                FERTILIZER_SCHEDULE[fertilizer].remove(schedule_time)
                save_fertilizer_schedule()
                print(f"Removed {fertilizer} fertilizer schedule: {schedule_time}")
                return jsonify({"status": "ok", "message": f"Schedule removed for {fertilizer}"})
        return jsonify({"status": "error", "message": "Invalid fertilizer or schedule"})
    except Exception as e:
        return jsonify({"status": "error", "message": str(e)})

@app.route("/get_schedules", methods=["GET"])
def get_schedules():
    return jsonify({
        "water_schedule": WATER["schedule"],
        "fertilizer_schedule": FERTILIZER_SCHEDULE,
        "fertilizer_thresholds": {name: {"N": cfg["N"], "P": cfg["P"], "K": cfg["K"]} for name, cfg in FERTILIZERS.items()}
    })

@app.route("/npk", methods=["GET"])
def get_npk():
    """Simplified NPK data endpoint for mobile app"""
    return jsonify({
        "F1": latest.get("F1", {"N": 0, "P": 0, "K": 0}),
        "F2": latest.get("F2", {"N": 0, "P": 0, "K": 0}),
        "F3": latest.get("F3", {"N": 0, "P": 0, "K": 0}),
        "F4": latest.get("F4", {"N": 0, "P": 0, "K": 0}),
        "F5": latest.get("F5", {"N": 0, "P": 0, "K": 0}),
        "F6": latest.get("F6", {"N": 0, "P": 0, "K": 0}),
        "F7": latest.get("F7", {"N": 0, "P": 0, "K": 0}),
        "F8": latest.get("F8", {"N": 0, "P": 0, "K": 0}),
        "F9": latest.get("F9", {"N": 0, "P": 0, "K": 0}),
        "F10": latest.get("F10", {"N": 0, "P": 0, "K": 0}),
    })

@app.route("/water/manual", methods=["POST"])
def water_manual_api():
    try:
        data = request.get_json()
        cmd = data.get("cmd", "").lower()
        if cmd == "on" and not WATER["active"]:
            threading.Thread(target=water_auto, daemon=True).start()
            print("WATER MANUAL ON (API)")
            return jsonify({"status": "ok", "message": "Water ON"})
        elif cmd == "off":
            GPIO.output(WATER["relay"], GPIO.HIGH)
            WATER["active"] = False
            print("WATER MANUAL OFF (API)")
            return jsonify({"status": "ok", "message": "Water OFF"})
        return jsonify({"status": "error", "message": "Invalid command"})
    except Exception as e:
        print(f"Water API Error: {e}")
        return jsonify({"status": "error", "message": str(e)})

# -----------------------------
# DHT22 READING THREAD
# -----------------------------
def read_dht():
    while True:
        if dht_available:
            try:
                temperature = dht_device.temperature
                humidity = dht_device.humidity
                if temperature is not None and humidity is not None:
                    latest_dht["temp"]=round(temperature,1)
                    latest_dht["hum"]=round(humidity,1)
                    print(f"DHT22 | Temp: {temperature}°C Hum: {humidity}%")
            except Exception as e:
                print("DHT22 Error:", e)
        time.sleep(5)

# -----------------------------
# FERTILIZER AUTO WATER WITH COOLDOWN
# -----------------------------
def auto_fertilizer(name):
    if watering[name] or (time.time() - cooldown[name]) < COOLDOWN_HOURS*3600:
        return
    watering[name]=True
    pin=FERTILIZERS[name]["relay"]
    secs=FERTILIZERS[name]["time"]
    print(f"{name} AUTO FERTILIZER ON ({secs}s)")
    try:
        secs = float(secs)
    except Exception:
        secs = 0.1
    if secs <= 0:
        secs = 0.1
    GPIO.output(pin, GPIO.LOW)
    time.sleep(secs)
    GPIO.output(pin, GPIO.HIGH)
    watering[name]=False
    cooldown[name]=time.time()
    print(f"{name} FERTILIZER DONE, cooldown started")

# -----------------------------
# WATER SYSTEM FUNCTIONS
# -----------------------------
def water_auto():
    if WATER["active"]:
        return
    WATER["active"]=True
    print(f"WATER ON ({WATER['time']}s)")
    GPIO.output(WATER["relay"], GPIO.LOW)
    time.sleep(float(WATER.get("time", 0.5) or 0.5))
    GPIO.output(WATER["relay"], GPIO.HIGH)
    WATER["active"]=False
    print("WATER OFF")

def water_scheduler():
    while True:
        now = datetime.now(MANILA_TZ)
        current_time_str = now.strftime("%H:%M")
        
        # WATERING SCHEDULE (waters all plants)
        for sched in WATER["schedule"]:
            last_run = WATER["last_schedule_run"].get(sched)
            if last_run is None or last_run.date() < now.date():
                if current_time_str == sched:
                    threading.Thread(target=water_auto, daemon=True).start()
                    WATER["last_schedule_run"][sched] = now
                    print(f"WATER schedule triggered: {sched}")
        
        # FERTILIZER SCHEDULE (separate for each F1, F2, F3)
        for fertilizer_name, schedules in FERTILIZER_SCHEDULE.items():
            for sched in schedules:
                sched_key = f"{fertilizer_name}_{sched}"
                last_run = WATER["last_schedule_run"].get(sched_key)
                if last_run is None or last_run.date() < now.date():
                    if current_time_str == sched:
                        threading.Thread(target=auto_fertilizer, args=(fertilizer_name,), daemon=True).start()
                        WATER["last_schedule_run"][sched_key] = now
                        print(f"{fertilizer_name} FERTILIZER schedule triggered: {sched}")
        
        time.sleep(1)  # check every second

# -----------------------------
# FERTILIZER SENSOR THREAD
# -----------------------------
def read_fertilizers():
    clients={}
    for name,cfg in FERTILIZERS.items():
        clients[name]=ModbusSerialClient(method="rtu", port=cfg["port"], baudrate=BAUDRATE, timeout=1)
    while True:
        timestamp=datetime.now().strftime("%Y-%m-%d %H:%M:%S")
        row=[timestamp]
        for name,cfg in FERTILIZERS.items():
            client=clients[name]
            if client.connect():
                try:
                    r=client.read_holding_registers(READ_REGISTER, REGISTER_COUNT, unit=cfg["unit"])
                    if not r.isError():
                        N,P,K=r.registers
                        latest[name]={"N":N,"P":P,"K":K}
                        row+=[N,P,K]
                        print(f"{name} | N:{N} P:{P} K:{K}")
                        if N<cfg["N"] and P<cfg["P"] and K<cfg["K"]:
                            threading.Thread(target=auto_fertilizer, args=(name,), daemon=True).start()
                    else:
                        row+=[0,0,0]
                except Exception as e:
                    print(f"{name} ERROR: {e}")
                    row+=[0,0,0]
            else:
                print(f"{name} NO CONNECTION")
                row+=[0,0,0]
        with open(CSV_FILE,"a",newline="") as f:
            csv.writer(f).writerow(row)
        time.sleep(DELAY)

# -----------------------------
# START SYSTEM THREADS
# -----------------------------
threading.Thread(target=read_fertilizers, daemon=True).start()
threading.Thread(target=read_dht, daemon=True).start()
threading.Thread(target=water_scheduler, daemon=True).start()
threading.Thread(target=_scheduled_worker, daemon=True).start()
threading.Thread(target=_dht_hourly_logger, daemon=True).start()
threading.Thread(target=_npk_hourly_logger, daemon=True).start()

def cleanup(signum=None, frame=None):
    print("Cleaning up GPIO and threads...")
    try:
        GPIO.cleanup()
    finally:
        sys.exit(0)

signal.signal(signal.SIGINT, cleanup)
signal.signal(signal.SIGTERM, cleanup)

if __name__=="__main__":
    print("✅ Fertilizers & Water System Running...")
    start_firestore_watering_listeners()
    start_firestore_fertilize_listeners()
    app.run(host="192.168.8.101", port=5003, debug=False, use_reloader=False)
