#WIP -- FUCKING PERFECT KITING
import pydirectinput
import time
import pymem
import pymem.exception
import threading
import frida
import pyautogui
import bresenham
import json
import random
import tkinter as tk
from pynput import mouse, keyboard
from tkinter import ttk
from queue import PriorityQueue
from pathlib import Path
import os, sys
from collections import deque
import math
import re


#memory addresses
walkAddress = "0xEEC88"
npcAddress = "0x1F411A"
directionalAddress = "0x6DA7A"
EXP_HOOK_ADDR = 0x577020
varOffset = 0xA0

totalExp = None
WEIGHT_WRITE_ADDRS = [0x100E0D, 0x10046C]
KILL_COUNTER_ADDRS = [0x0019B338]
KILL_FLAG_DEBOUNCE = 0.25  
     
SPAWN_UID_OFFSET = 0xA0
MOB_ID_OFFSET = 0x98     # we read short at address_x - 0x98
MOB_ID_FILTERS = {285, 302, 188, 422, 538, 286, 292, 672, 301}

# --- Configurable cleanup settings (GUI can edit these) ---
LAST_MOVED_TIMER_SECONDS = 35     # how long before unmoved NPC is stale
FLANK_RANGE = 1
INVALID_COORD_LIMIT = 100    # max valid X/Y (anything higher is junk)
POLL_INTERVAL = 0.05         # how often cleanup runs (seconds)

map_data_lock = threading.Lock()
SPEECH_ASSOC_RADIUS = 6          # tiles
SPEECH_TTL_S = 7.0               # bubble lifetime
recent_speech_log = deque(maxlen=120)
npc_last_speech = {}             # addr_hex -> {"text": str, "ts": float}
speech_quarantine_until = 0.0
TRIGGERS = [r'\bmax\b', r'\bnecklace\b', r'\b5\b']  # optional regex triggers


x_address = None
y_address = None
directional_address = None
combat_baseline_exp = None
current_target_npc = None
xstarted = 0
debug = 0
pyautogui.PAUSE = 0
last_direction = None
wandering_target = None
stuck_timer_start = None
last_position = None
pm = None  # Global pymem instance
pause_flag = False
stat_base = None  
CLICKING_ENABLED = True
resurrect_points = []
movement_allowed = threading.Event()
movement_allowed.set()
last_ks_click = 0.0 # cooldown so we don't spam kill-steal clicks
clicks_in_progress = threading.Event()
last_toss_click = 0.0
# ===================== HOME ROUTINE CONFIG =====================
HOME_POS = (3, 12)     # <<< SET THIS to your desired (X, Y) "home" tile
RUN_HOME_AFTER_KILL = True
HOME_NEAR_THRESH = 1       # distance in tiles considered "arrived
HOME_TRAVEL_TIMEOUT = 6.0  # seconds to give the walk before giving up
home_routine_running = threading.Event()
VANISH_GRACE_SEC = 0.0   # how long we wait after a target vanishes before assuming kill
RESPAWN_CHANGE_SEC = 0.4 # debounce if unique_id flips rapidly on respawn
WALKABLE_ARG = sys.argv[1] if len(sys.argv) > 1 else None
IMMUNITY_SEC = 5.0  # first N seconds to ignore death detection for a fresh target
_target_immunity_until = {}  # addr_hex -> monotonic deadline
BOSS_AGGRO_TOGGLE = True  # <<< Toggle for boss aggro detection during sitting
SIT_TIMER_SECONDS = 70   # <<< Configurable sit timer in seconds
CONFIG_FILE = "cerafrog_config.json"  # <<< Settings persistence file
KILL_QUARANTINE_SEC = 1.0        # keep a killed NPC muted for ~1s
RECENTLY_KILLED: dict[str, float] = {}  # addr_hex -> time.monotonic()
_last_kill_ts: dict[str, float] = {}
_kill_lock = threading.Lock()
KILL_DEBOUNCE_SEC = 0.25
DIRECTIONAL_LOOT = True          # pick 1 of 4, based on facing
LOOT_HOLD_SECONDS = 6.0          # how long to keep clicking that one spotp 
DIR_TO_SLOT = {
    0: 2,  # 0 = Down  -> points[2]
    1: 3,  # 1 = Left  -> points[3]
    2: 0,  # 2 = Up    -> points[0]
    3: 1,  # 3 = Right -> points[1]
}


# Global bot control
bot_running = True  # <<< Global flag to control bot threads

        # ——— all stat offsets relative to EXP base ———
STAT_OFFSETS = {
        'exp':      0x000,   # at exp_base itself
        'weight':  -0x008,   # 0x0293F404
        'level':    0x008,   # 0x0293F414
        'tnl':      0x010,   # 0x0293F41C
        'eon':      0x034,   # 0x0293F440
        'vit':      0x188,   # 0x0293F594
        'dex':      0x184,   # 0x0293F590
        'acc':      0x180,   # 0x0293F58C
        'def':      0x17C,   # 0x0293F588
        'pwr':      0x178,   # 0x0293F584
        'crit':     0x174,   # 0x0293F580
        'armor':    0x170,   # 0x0293F57C
        'eva':      0x16C,   # 0x0293F578
        'hit_rate': 0x168,   # 0x0293F574
        'max_dmg':  0x164,   # 0x0293F570
        'min_dmg':  0x160,   # 0x0293F56C
        'aura':     0x18C,   # 0x0293F598
        'max_hp':   0x358,   # 0x0293F764
        'max_mana': 0x4F0,   # 0x0293F8FC
    }

def save_settings():
    """Save current settings to config file"""
    try:
        config = {
            "BOSS_AGGRO_TOGGLE": BOSS_AGGRO_TOGGLE,
            "SIT_TIMER_SECONDS": SIT_TIMER_SECONDS,
            "LAST_MOVED_TIMER_SECONDS": LAST_MOVED_TIMER_SECONDS,
            "MOB_ID_FILTERS": list(MOB_ID_FILTERS),
            "HOME_POS": HOME_POS,
            "FLANK_RANGE": FLANK_RANGE,
            "RUN_HOME_AFTER_KILL": RUN_HOME_AFTER_KILL,
            "CLICKING_ENABLED": CLICKING_ENABLED,
        }
        with open(CONFIG_FILE, 'w') as f:
            json.dump(config, f, indent=2)
        print(f"[CONFIG] Settings saved to {CONFIG_FILE}")
    except Exception as e:
        print(f"[CONFIG] Failed to save settings: {e}")


def load_settings():
    global BOSS_AGGRO_TOGGLE, SIT_TIMER_SECONDS, LAST_MOVED_TIMER_SECONDS, MOB_ID_FILTERS, HOME_POS, FLANK_RANGE
    try:
        if os.path.exists(CONFIG_FILE):
            with open(CONFIG_FILE, 'r') as f:
                config = json.load(f)

            BOSS_AGGRO_TOGGLE = config.get("BOSS_AGGRO_TOGGLE", BOSS_AGGRO_TOGGLE)
            SIT_TIMER_SECONDS = config.get("SIT_TIMER_SECONDS", SIT_TIMER_SECONDS)
            LAST_MOVED_TIMER_SECONDS = config.get("LAST_MOVED_TIMER_SECONDS", LAST_MOVED_TIMER_SECONDS)
            MOB_ID_FILTERS = set(config.get("MOB_ID_FILTERS", list(MOB_ID_FILTERS)))
            HOME_POS = tuple(config.get("HOME_POS", list(HOME_POS)))
            RUN_HOME_AFTER_KILL = config.get("RUN_HOME_AFTER_KILL", RUN_HOME_AFTER_KILL)
            CLICKING_ENABLED = config.get("CLICKING_ENABLED", CLICKING_ENABLED)


            v = config.get("FLANK_RANGE")
            if v is not None:
                FLANK_RANGE = int(v)

            print(f"[CONFIG] Settings loaded from {CONFIG_FILE}")
        else:
            print(f"[CONFIG] No config file found, using defaults")
    except Exception as e:
        print(f"[CONFIG] Failed to load settings: {e}")

def start_bot():
    """Start all bot threads"""
    global bot_running
    bot_running = True
    print("[BOT] Bot started - all threads are now running")
    
def stop_bot():
    """Stop all bot threads"""
    global bot_running
    bot_running = False
    print("[BOT] Bot stopped - all threads will terminate on next check")
    
def is_bot_running():
    """Check if the bot is currently running"""
    return bot_running

def record_direction_points():
    """
    Prompts user to click 4 times: Up, Right, Down, Left.
    Stores them into global `resurrect_points` in that exact order.
    """
    global resurrect_points
    resurrect_points.clear()
    prompts = ["UP", "RIGHT", "DOWN", "LEFT"]
    print("[SETUP] Click the following in your game window when prompted.")
    from pynput import mouse

    captured = []

    def capture_one(label):
        print(f"   ➜ Click the {label} spot now...")
        def on_click(x, y, button, pressed):
            if pressed:
                captured.append((x, y))
                print(f"     {label} recorded at {(x, y)}")
                return False
        with mouse.Listener(on_click=on_click) as listener:
            listener.join()

    for lab in prompts:
        capture_one(lab)

    resurrect_points[:] = captured  # [Up, Right, Down, Left]
    print("[SETUP] Direction points set (Up,Right,Down,Left):", resurrect_points)


# --- HARD FREEZE HELPERS ---
def _all_stop():
    """Release any keys that could cause movement/attacking."""
    for k in ('ctrl', 'up', 'down', 'left', 'right'):
        try:
            release_key(k)
        except Exception:
            pass
    # let keyUps register
    time.sleep(0.08)

def _pause_movement():
    """Fully pause movement & attacks during pickups/home routine."""
    try:
        movement_allowed.clear()  # gate combat_thread BEFORE we click
    except Exception:
        pass
    _all_stop()
    time.sleep(0.07)              # debounce to avoid in-flight taps

def _resume_movement():
    """Allow combat thread to continue (after clicks/routines)."""
    _all_stop()                   # belt-and-suspenders
    try:
        movement_allowed.set()
    except Exception:
        pass

def _quarantine_cleanup_loop():
    """Housekeeping: forget old RECENTLY_KILLED entries."""
    import time as _t
    while True:
        now = _t.monotonic()
        for k, ts in list(RECENTLY_KILLED.items()):
            if (now - ts) > KILL_QUARANTINE_SEC:
                RECENTLY_KILLED.pop(k, None)
        _t.sleep(0.25)  # light duty


def read_stat(name):
    """
    Reads a single stat using STAT_OFFSETS and the global stat_base.
    """
    global stat_base
    if stat_base is None:
        return None
    addr = stat_base + STAT_OFFSETS[name]
    try:
        return pm.read_int(addr)
    except Exception:
        return None

def read_all_stats():
    """
    Reads all stats into a dictionary.
    """
    stats = {}
    for k in STAT_OFFSETS:
        stats[k] = read_stat(k)
    return stats

def update_stats_gui():
    """
    Updates GUI with current stats every 0.5s.
    """
    while True:
        if stat_base:
            stats = read_all_stats()
            if stats:
                # Example simple print (replace with your GUI update call)
                gui_text = (
                    f"EXP: {stats['exp']} | LVL: {stats['level']} | TNL: {stats['tnl']}\n"
                    f"HP: {stats['max_hp']} | MANA: {stats['max_mana']}\n"
                    f"DEF: {stats['def']} | PWR: {stats['pwr']} | CRIT: {stats['crit']}\n"
                )
                print(gui_text)   # replace with your GUI label update
        time.sleep(0.5)

def tap_key(key_name: str, times: int = 1, gap: float = 0.08):
    """Best-effort key tap that works with your existing press/release or keyboard lib."""
    import time, sys
    for _ in range(times):
        try:
            if 'press_key' in globals() and 'release_key' in globals():
                press_key(key_name)
                time.sleep(0.03)
                release_key(key_name)
            elif 'keyboard' in sys.modules:
                import keyboard
                keyboard.press_and_release(key_name)
            else:
                print(f"[WARN] No key sender available for {key_name}")
        except Exception as e:
            print(f"[WARN] tap_key({key_name}) failed: {e}")
        time.sleep(gap)

def _get_xy_safe():
    """Try to read player coords if your script exposes it; otherwise return (None, None)."""
    try:
        # If your code already has get_player_coords(pm): use it
        return get_player_coords(pm)
    except Exception:
        pass
    try:
        # Fallback if you keep x_address/y_address and pm around
        return (pm.read_short(x_address), pm.read_short(y_address))
    except Exception:
        return (None, None)

def walk_to_tile(tx, ty):
    walkable = load_walkable_tiles()
    data = player_data_manager.get_data()
    start = (data["x"], data["y"])
    goal  = (tx, ty)
    path = astar_pathfinding(start, goal, walkable)
    if not path or len(path) < 2:
        print(f"[HOME] No path to {goal}")
        return
    curx, cury = start
    for nx, ny in path[1:]:
        if nx > curx: press_key('right', 1, 0.05)
        elif nx < curx: press_key('left', 1, 0.05)
        elif ny > cury: press_key('down', 1, 0.05)
        elif ny < cury: press_key('up', 1, 0.05)
        curx, cury = nx, ny
        time.sleep(0.05)

def _distance_tiles(a, b):
    if a[0] is None or b[0] is None:
        return None
    dx = a[0] - b[0]
    dy = a[1] - b[1]
    return (dx*dx + dy*dy) ** 0.5

def _call_first_available(fn_names, *args):
    """Try a list of possible movement functions that may exist in your codebase."""
    for name in fn_names:
        fn = globals().get(name)
        if callable(fn):
            try:
                # Try (x, y) signature, fall back to ((x,y),) if needed
                try:
                    return fn(*args)
                except TypeError:
                    return fn(args[0])
            except Exception as e:
                print(f"[WARN] {name}{args} failed: {e}")
    raise RuntimeError("No compatible movement function found. "
                       "Implement one of: walk_to_tile / walk_to / navigate_to / move_to_tile / goto_tile")

def _go_to_home_blocking():
    """Walk to HOME_POS using whatever movement function you have, then wait until close or timeout."""
    if not isinstance(HOME_POS, tuple) or len(HOME_POS) != 2:
        print("[HOME] HOME_POS not set. Skipping travel.")
        return

    # Call whichever movement function you have
    _call_first_available(
        ['walk_to_tile', 'walk_to', 'navigate_to', 'move_to_tile', 'goto_tile'],
        HOME_POS[0], HOME_POS[1]
    )

    # Wait until arrival (if we can read coords), or until timeout
    import time
    start = time.time()
    while time.time() - start < HOME_TRAVEL_TIMEOUT:
        cur = _get_xy_safe()
        dist = _distance_tiles(cur, HOME_POS)
        if dist is not None and dist <= HOME_NEAR_THRESH:
            print(f"[HOME] Arrived at {HOME_POS} (dist≈{dist:.1f})")
            return
        time.sleep(0.2)
    print(f"[HOME] Travel timeout after {HOME_TRAVEL_TIMEOUT}s—continuing anyway.")

def _home_routine():
    """Pause combat/wandering, wait for any pickup clicks to finish,
    go home, run F5/F11 sequence, then resume."""
    if home_routine_running.is_set():
        return
    home_routine_running.set()
    print("[HOME] Starting home routine...")

    # Helper: wait until clicks are done (with a safety timeout)
    def _wait_for_clicks(label: str, timeout_s: float = 6.0):
        try:
            start = time.time()
            while clicks_in_progress.is_set():
                if timeout_s and (time.time() - start) > timeout_s:
                    print(f"[HOME] {label}: waited {timeout_s}s for clicks; continuing.")
                    break
                time.sleep(0.01)
        except NameError:
            # clicks_in_progress not defined; nothing to wait for
            pass

    try:
        # If a loot sweep is in progress, wait for it to finish
        _wait_for_clicks("pre-travel")

        # Freeze movement/attacks
        try:
            _pause_movement()
        except Exception:
            pass
        try:
            release_key('ctrl')
        except Exception:
            pass

        # Focus game window if available (best-effort)
        try:
            if game_win:
                try:
                    game_win.activate()
                    time.sleep(0.2)
                except Exception:
                    pass
        except NameError:
            pass

        # Travel to home tile (blocking)
        _go_to_home_blocking()

        # Just in case a new click sweep started during travel, wait again
        _wait_for_clicks("pre-buff")

        # F11 (sit), F5 x28, wait up to 70s (or cut short if targets found), F11 (stand)
        try:
            tap_key('f11', times=1)
        except Exception:
            pass
        try:
            tap_key('f5', times=14, gap=0.08)
        except Exception:
            pass
        
        # Wait up to SIT_TIMER_SECONDS, but check for target NPCs every second
        print(f"Buffing complete - waiting up to {SIT_TIMER_SECONDS}s for buffs to finish...")
        print(f"[HOME] Is Boss aggro: {'ENABLED' if BOSS_AGGRO_TOGGLE else 'DISABLED'}")
        if not BOSS_AGGRO_TOGGLE:
            print(f"[HOME] Is Boss aggro  DISABLED - will wait full {SIT_TIMER_SECONDS} seconds")
        for i in range(SIT_TIMER_SECONDS):
            # Check if target NPCs are nearby (only if boss aggro toggle is enabled)
            if BOSS_AGGRO_TOGGLE and map_data:
                npcs = [item for item in map_data if item.get("type") == "npc"]
                valid_npcs = [npc for npc in npcs if npc.get("unique_id") in MOB_ID_FILTERS]
                
                if valid_npcs:  # Target NPCs detected
                    remaining_time = SIT_TIMER_SECONDS - i
                    print(f"Target NPCs detected! Cutting buff short by {remaining_time} seconds")
                    break
            
            time.sleep(1)  # Check every second instead of waiting full 70s
        
        try:
            tap_key('f11', times=1)
        except Exception:
            pass

    finally:
        # Resume normal behavior
        try:
            _resume_movement()
        except Exception:
            pass
        home_routine_running.clear()
        print("[HOME] Routine complete. Resuming wandering/combat.")

try:
    IMMUNITY_SEC
except NameError:
    IMMUNITY_SEC = 5.0  # ignore death signals for N seconds after attaching a target

# map: addr_hex -> monotonic deadline when immunity ends
try:
    _target_immunity_until
except NameError:
    _target_immunity_until = {}

def _in_immunity(addr_hex: str) -> bool:
    """True if addr_hex is inside the 'first N seconds after attach' window."""
    try:
        import time as _t
        if not addr_hex:
            return False
        deadline = _target_immunity_until.get(addr_hex, 0.0)
        return _t.monotonic() < deadline
    except Exception:
        return False

def check_values():
    """
    Minimalist, v4-like monitor:
      - EXP bump => remove current target
      - OOB/invalid reads => remove
      - Not seen for a short grace => remove (vanish)
      - Stale (>25s no movement) => remove
    Depends on: pm, totalExp, manager, map_data, player_data_manager, current_target_npc
    """
    import time
    initialize_pymem()

    global combat_baseline_exp, current_target_npc

    # --- config (simple) ---
    VANISH_GRACE_SEC = 0.35   # short grace when an NPC disappears from map_data
    STALE_SEC = float(LAST_MOVED_TIMER_SECONDS)
    XMIN = 1; XMAX = 100      # v4-style bounds
    YMIN = 1; YMAX = 100
    print(f"[check] using STALE_SEC={STALE_SEC}s (GUI last-moved={LAST_MOVED_TIMER_SECONDS}s)")

    # --- init baseline EXP like v4 ---
    if combat_baseline_exp is None:
        try:
            combat_baseline_exp = pm.read_int(totalExp)
            print(f"[check] baseline EXP = {combat_baseline_exp}")
        except Exception as e:
            print(f"[check] could not init EXP baseline: {e}")
            combat_baseline_exp = 0

    # simple timers
    vanish_started = {}   # addr_hex -> t_start

    while True:
        now = time.time()

        # 1) EXP bump => target died (remove immediately)
        try:
            cur_exp = pm.read_int(totalExp)
            if cur_exp is not None and cur_exp > combat_baseline_exp:
                if current_target_npc:
                    try:
                        manager.remove_address(current_target_npc)
                        print(f"[check] EXP kill -> removed {current_target_npc}")
                    except Exception:
                        pass
                combat_baseline_exp = cur_exp
        except Exception:
            pass

        # Snapshot current visible NPC addresses (from check_player_data)
        try:
            active_addrs = {item["address_x"] for item in map_data if item.get("type") == "npc"}
        except Exception:
            active_addrs = set()

        # 2) Sweep all tracked NPCs with simple rules
        to_remove = []

        for addr_hex, data in list(manager.addresses.items()):
            # a) If not visible this tick -> start/advance vanish timer
            if addr_hex not in active_addrs:
                t0 = vanish_started.get(addr_hex)
                if t0 is None:
                    vanish_started[addr_hex] = now
                elif (now - t0) >= VANISH_GRACE_SEC:
                    to_remove.append(addr_hex)
                # skip heavy reads this tick for invisible NPCs
                continue
            else:
                # visible again -> clear vanish timer
                vanish_started.pop(addr_hex, None)

            # b) Read coords; unreadable -> remove; OOB -> remove
            ax = int(addr_hex, 16)
            ay = int(data["paired_address"], 16)
            try:
                vx = pm.read_short(ax)
                vy = pm.read_short(ay)
            except Exception:
                to_remove.append(addr_hex)
                continue

            if vx < XMIN or vx > XMAX or vy < YMIN or vy > YMAX:
                to_remove.append(addr_hex)
                continue

            # c) Stale: no movement for STALE_SEC -> remove (v4-style)
            last_x = data.get("last_x")
            last_y = data.get("last_y")
            last_m = data.get("last_moved", now)

            if (vx != last_x) or (vy != last_y):
                data["last_x"] = vx
                data["last_y"] = vy
                data["last_moved"] = now
            else:
                if (now - last_m) > STALE_SEC:
                    to_remove.append(addr_hex)

        # 3) Apply removals
        if to_remove:
            for a in set(to_remove):
                try:
                    manager.remove_address(a)
                    vanish_started.pop(a, None)
                except Exception:
                    pass

        time.sleep(0.05)  # v4 cadence

def _fire_kill_once(addr_hex: str, reason: str) -> bool:
    """
    Run kill actions only if addr_hex == current_target_npc, and at most once per debounce/quarantine window.
    """
    import time
    global current_target_npc

    if not addr_hex or addr_hex != current_target_npc:
        return False

    # hard block if we're already busy with kill/home
    try:
        if home_routine_running.is_set() or clicks_in_progress.is_set():
            return False
    except Exception:
        pass

    now = time.monotonic()

    # NEW: quarantine window to suppress duplicate kill reasons (EXP + UID/OOB/etc)
    last_k = RECENTLY_KILLED.get(addr_hex, 0.0)
    if (now - last_k) < KILL_QUARANTINE_SEC:
        # optional: print once for visibility
        # print(f"[kills] suppressed duplicate for {addr_hex} ({reason}) at {int(now)}")
        return False

    # existing micro-debounce (keeps rapid re-entrance out)
    prev = _last_kill_ts.get(addr_hex, 0.0)
    if (now - prev) < KILL_DEBOUNCE_SEC:
        return False

    with _kill_lock:
        prev = _last_kill_ts.get(addr_hex, 0.0)
        if (now - prev) < KILL_DEBOUNCE_SEC:
            return False

        # Mark both the short debounce and the quarantine *before* calling _on_kill
        _last_kill_ts[addr_hex] = now
        RECENTLY_KILLED[addr_hex] = now

        _on_kill(addr_hex, reason=reason)
        return True


def on_message_exp(message, data):
    global stat_base
    if message['type'] == 'send':
        payload = message['payload']
        base_str = payload.get('exp_address')
        if base_str:
            try:
                stat_base = int(base_str, 16)
                print(f"[frida] Player stat base captured: {hex(stat_base)}")

                # Kill trigger on EXP hook (only once, only for our current target)
                if current_target_npc:
                    print(f"[frida-exp] EXP trigger kill: {current_target_npc}")
                    _fire_kill_once(current_target_npc, reason="EXP-HOOK")
                    

            except Exception as e:
                print(f"[frida] Failed to parse stat base: {e}")

def _on_kill(addr_hex: str, reason: str):
    global current_target_npc  # must be declared at the very top

    # --- timestamp helper ---
    def _ts():
        import time
        return time.strftime("%H:%M:%S")

    print(f"[KILLS][{_ts()}] KILLED: {addr_hex if addr_hex else '0x0'} | {reason}")

    # Record kill time for duplicate/vanish heuristics (best-effort)
    try:
        import time as _t
        if addr_hex:
            RECENTLY_KILLED[addr_hex] = _t.monotonic()
    except Exception:
        pass

    # Stop movement and make sure CTRL isn't held
    try: _pause_movement()
    except Exception: pass
    try: release_key('ctrl')
    except Exception: pass

    # --- PER-KILL FAST-SKIP ---
    try:
        clicking_disabled = not globals().get("CLICKING_ENABLED", True)
        run_home = bool(globals().get("RUN_HOME_AFTER_KILL", False))
    except Exception:
        clicking_disabled, run_home = False, False

    if clicking_disabled and not run_home:
        import time as _t
        # signal busy so combat doesn’t sneak a swing
        try:
            clicks_in_progress
        except NameError:
            import threading
            clicks_in_progress = threading.Event()
        clicks_in_progress.set()
        try:
            try: release_key('ctrl')
            except Exception: pass
            try: _resume_movement()
            except Exception:
                try: movement_allowed.set()
                except Exception: pass
            _t.sleep(0.08)
        finally:
            clicks_in_progress.clear()

        # cleanup
        try:
            if 'manager' in globals() and manager and addr_hex:
                manager.remove_address(addr_hex)
        except Exception: pass

        try:
            if addr_hex and 'vanish_timer' in globals():
                globals().get('vanish_timer', {}).pop(addr_hex, None)
            current_target_npc = None
        except Exception: pass

        print(f"[KILL] FAST-SKIP (per-kill) — CLICKING_DISABLED & RUN_HOME_AFTER_KILL=False (addr={addr_hex})")
        return
    # --- end fast-skip ---

    # Try to bring game window front
    try:
        import pyautogui
        windows = pyautogui.getWindowsWithTitle("Endless")
        game_win = windows[0] if windows else None
    except Exception:
        game_win = None

    # Facing from live data
    facing = 0
    try:
        facing = int(player_data_manager.get_data().get("direction", 0))
    except Exception:
        pass

    # Saved points
    pts = list(globals().get("resurrect_points", []))

    try:
        if DIRECTIONAL_LOOT:
            _do_directional_loot(game_win, pts, facing, hold_seconds=LOOT_HOLD_SECONDS, tag="KILL")
        else:
            _do_clicks(game_win, pts, tag="KILL")
    except Exception:
        pass

    # Run home or resume movement
    try:
        run_home = RUN_HOME_AFTER_KILL if 'RUN_HOME_AFTER_KILL' in globals() else True
        if run_home:
            import threading
            threading.Thread(target=_home_routine, daemon=True).start()
        else:
            _resume_movement()
    except Exception:
        pass

    # Cleanup tracking
    try:
        if 'manager' in globals() and manager and addr_hex:
            manager.remove_address(addr_hex)
    except Exception:
        pass

    try:
        if addr_hex and 'vanish_timer' in globals():
            globals().get('vanish_timer', {}).pop(addr_hex, None)
        current_target_npc = None
    except Exception:
        pass


def _resolve_walkable_path(preferred: str | None) -> Path | None:
    """
    Return the first existing path for the walkable JSON.
    Search order:
      1) Explicit CLI arg (file or directory)
      2) Env var WALKABLE_JSON
      3) Next to this script: <script_dir>/walkable.json
      4) Current working dir: <cwd>/walkable.json
      5) Fallback name variants: walkable, walkable.json.json in both locations
    """
    candidates: list[Path] = []

    def expand(p: str | Path) -> Path:
        return Path(os.path.expandvars(os.path.expanduser(str(p)))).resolve()

    # 1) CLI arg
    if preferred:
        p = expand(preferred)
        if p.is_dir():
            candidates.append(p / "walkable.json")
        else:
            candidates.append(p)

    # 2) ENV var
    env = os.getenv("WALKABLE_JSON")
    if env:
        q = expand(env)
        candidates.append(q if q.is_file() else q / "walkable.json")

    # 3) Script dir + 4) CWD
    script_dir = Path(__file__).resolve().parent
    cwd = Path.cwd()
    for base in (script_dir, cwd):
        candidates.append(base / "walkable.json")
        # common "double extension" and "no extension" mistakes:
        candidates.append(base / "walkable.json.json")
        candidates.append(base / "walkable")

    # Return the first that exists
    for c in candidates:
        try:
            if c.is_file():
                return c
        except Exception:
            pass

    return None  # not found

def initialize_pymem():
    global pm
    if pm is None:
        pm = pymem.Pymem("Endless.exe")

def press_key(key, presses=2, delay=0.1):
    """
    Presses a key and optionally waits for a specified delay.
    """
    pydirectinput.press(key, presses)
    time.sleep(delay)

def hold_key(key):
    pydirectinput.keyDown(key)

def release_key(key):
    pydirectinput.keyUp(key)

def on_message_xy(message, data):
    global xstarted, x_address, y_address
    if message['type'] == 'send':
        addresses = message['payload']
        x_address = int(addresses['x_address'], 16)
        y_address = int(addresses['y_address'], 16)
        if debug == 1:
            print(f"X Address: {hex(x_address)}, Y Address: {hex(y_address)}")
        # Mark as completed and detach session
        xstarted = 1
        session.detach()
    else:
        print(f"Error: {message}")


def start_frida_exp():
    """
    Attach to EXP hook instruction and resolve stat_base immediately.
    """
    global stat_base, session
    import frida

    session = frida.attach("Endless.exe")
    script_code = f"""
    Interceptor.attach(ptr("0x{EXP_HOOK_ADDR:X}"), {{
        onEnter: function(args) {{
            var playerBase = this.context.ebx;
            var expAddr = playerBase.add(0x28); // EXP offset
            send({{exp_address: expAddr.toString()}});
        }}
    }});
    """
    script = session.create_script(script_code)
    script.on('message', on_message_exp)
    script.load()

    print("[frida] EXP hook installed, waiting for game to run...")
    # ❌ removed blocking while-loop


def start_frida_weight_lock(weight_write_offsets):
    """
    Hooks the instructions that write the weight value and forces the
    written register to 0 (locks weight at zero).

    Params:
        weight_write_offsets: iterable of relative offsets (RVA) from Endless.exe base
                              e.g. [0xFAF26, 0xFA5AF]
    """
    import frida, threading, time

    # Attach once for this feature (kept separate from your other sessions)
    session = frida.attach("Endless.exe")

    # Build the Frida script (module-safe, 32/64-bit friendly)
    js = f"""
    (function() {{
        var mod = null;
        try {{
            mod = Process.getModuleByName("Endless.exe");
        }} catch (e) {{
            var mods = Process.enumerateModules();
            mod = mods.length ? mods[0] : null;
        }}
        if (!mod) {{
            throw new Error("Could not resolve Endless.exe module.");
        }}
        var base = mod.base;

        // Offsets provided by Python
        var OFFS = [{", ".join("ptr(0x%X)" % off for off in weight_write_offsets)}];

        OFFS.forEach(function(rel) {{
            var addr = base.add(rel);
            try {{
                Interceptor.attach(addr, {{
                    onEnter: function (args) {{
                        // Force the destination register/value to zero.
                        // If this instruction writes from EAX/RAX (common pattern),
                        // zeroing it here will clamp the write to 0.
                        if (this.context.eax !== undefined) {{
                            this.context.eax = 0;
                        }} else if (this.context.rax !== undefined) {{
                            this.context.rax = ptr(0);
                        }}
                    }}
                }});
            }} catch (e) {{
                send({{type: "weight-lock-hook-error", address: addr.toString(), error: e.toString()}});
            }}
        }});

        send({{type: "weight-lock-ready", count: OFFS.length}});
    }})();
    """.strip()

    script = session.create_script(js)

    def _on_message(message, data):
        # Bubble up meaningful errors to your console
        if message.get("type") == "send":
            payload = message.get("payload", {})
            if payload.get("type") == "weight-lock-ready":
                print(f"[frida] Weight lock enabled on {{payload.get('count')}} addresses.")
            elif payload.get("type") == "weight-lock-hook-error":
                print(f"[frida] Hook failed @ {{payload.get('address')}}: {{payload.get('error')}}")
        elif message.get("type") == "error":
            print("[frida] Script error:", message)

    script.on("message", _on_message)
    script.load()
    print("[frida] Weight lock hooks installed (listening).")
    # Keep the session alive in this thread
    # (Your program stays alive anyway; no busy loop needed.)

def start_frida_session_xy(walk_address):
    # walk_address can be "0xEC16F" or an int-like; we pass it as a JS number safely
    global session
    session = frida.attach("Endless.exe")
    print("XY Started - Waiting for you to move to begin")

    script_code = f"""
    // safer: use Process.getModuleByName().base and guard nulls
    var mod = null;
    try {{
      mod = Process.getModuleByName("Endless.exe");
    }} catch (e) {{
      // fallback: pick main module
      var mods = Process.enumerateModules();
      mod = mods.length ? mods[0] : null;
    }}

    if (!mod) {{
      throw new Error("Could not find module base for Endless.exe");
    }}

    var base = mod.base;                      // NativePointer
    var rel  = ptr({int(walk_address, 16)});  // ensure a NativePointer from Python value
    var target = base.add(rel);               // base + offset

    Interceptor.attach(target, {{
      onEnter: function(args) {{
        // 32/64-bit friendly: pick ecx or rcx
        var reg = this.context.ecx || this.context.rcx;
        if (!reg) {{
          send({{error: "No ECX/RCX in context"}});
          return;
        }}
        var xAddress = reg.add(0x08);
        var yAddress = xAddress.add(0x04);
        send({{x_address: xAddress.toString(), y_address: yAddress.toString()}});
      }}
    }});
    """

    script = session.create_script(script_code)
    script.on('message', on_message_xy)
    script.load()

    while xstarted == 0:
        time.sleep(0.01)

    print("Session completed and detached.")


def on_message_directional(message, data):
    global directional_address, xstarted
    if message['type'] == 'send':
        payload = message['payload']
        directional_address = int(payload.get('directional_address'), 16)
        character_direction = payload.get('character_direction')
        if debug == 1:
            print(f"Character Direction Address: {directional_address}")
            print(f"Character Direction Value: {character_direction}")
        xstarted = 2
        session.detach()
    elif message['type'] == 'error':
        print(f"Error: {message['stack']}")

def start_frida_session_directional(target_address):
    global session
    session = frida.attach("Endless.exe")
    print("Directional Started - Waiting for mov [ebx+55],dl to execute")

    script_code = f"""
    var mod = null;
    try {{ mod = Process.getModuleByName("Endless.exe"); }} catch(e) {{
      var mods = Process.enumerateModules(); mod = mods.length ? mods[0] : null;
    }}
    if (!mod) throw new Error("Could not find module base for Endless.exe");

    var base = mod.base;
    var rel  = ptr({int(target_address, 16)});
    var target = base.add(rel);

    Interceptor.attach(target, {{
      onEnter: function(args) {{
        var ebx = this.context.ebx || this.context.rbx; // x86/x64 friendly
        if (!ebx) {{ send({{error: "No EBX/RBX in context"}}); return; }}
        var characterDirectionAddress = ebx.add(0x55);
        var characterDirection = characterDirectionAddress.readU8();
        send({{
          directional_address: characterDirectionAddress.toString(),
          character_direction: characterDirection.toString()
        }});
      }}
    }});
    """

    script = session.create_script(script_code)
    script.on('message', on_message_directional)
    script.load()

    while xstarted == 1:
        time.sleep(0.01)

    print("Directional Session Completed.")

def patch_adds_with_nops():
    # attach to the process
    session = frida.attach("Endless.exe")

    # inline the two absolute addresses you want to NOP
    js = """
    [0x005F2D08, 0x005F2CEE].forEach(function(addr) {
        // make the 7 bytes at addr writeable
        Memory.protect(ptr(addr), 7, 'rwx');
        // overwrite them with NOP (0x90)
        for (var i = 0; i < 7; i++) {
          Memory.writeU8(ptr(addr).add(i), 0x90);
        }
        // restore as RX
        Memory.protect(ptr(addr), 7, 'r-x');
    });
    """

    script = session.create_script(js)
    script.load()
    session.detach()

def start_frida_speech_monitor():
    """
    Hooks the game's speech writer(s) and streams text lines back to Python.
    We then associate each line with the nearest visible NPC on the current map snapshot.
    """
    import frida, time
    global current_target_npc
    
    PROCESS_NAME = "Endless.exe"
    MODULE_NAME  = "Endless.exe"
    WRITE_OFFSETS = [0x1F2549]       # keep/tune these as you discover more sites
    SPEECH_TEXTPTR_OFFSET = 0x24

    # Tunables (mirrored from your scanner)
    DEDUP_WINDOW = 4.0
    STABILIZE_MS = 900
    TICK_MS = 45
    REQUIRE_SAME_TICKS = 3
    MAX_LINES = 8
    MAX_STR_LEN = 512

    FRIDA_JS = f"""
    'use strict';
    const moduleName = "{MODULE_NAME}";
    const base = Module.findBaseAddress(moduleName);
    if (!base) throw new Error("Module not found: " + moduleName);
    const WRITE_OFFSETS = [{", ".join("0x%X" % o for o in WRITE_OFFSETS)}];
    const OFF_TXT = ptr("0x{SPEECH_TEXTPTR_OFFSET:X}");
    const MAX_LINES = {MAX_LINES};
    const MAX_STR_LEN = {MAX_STR_LEN};
    const STABILIZE_MS = {STABILIZE_MS};
    const TICK_MS = {TICK_MS};
    const REQUIRE_SAME_TICKS = {REQUIRE_SAME_TICKS};

    function notNull(p) {{ return p && !p.isNull(); }}
    function safePtr(a) {{ try {{ return Memory.readPointer(a); }} catch(_) {{ return NULL; }} }}
    function readUtf8Safe(p) {{
      if (!notNull(p)) return "";
      try {{
        let s = Memory.readUtf8String(p);
        if (!s) return "";
        if (s.length > MAX_STR_LEN) s = s.slice(0, MAX_STR_LEN);
        s = s.replace(/[\\x00-\\x08\\x0B\\x0C\\x0E-\\x1F]/g, "");
        return s.trim();
      }} catch(_) {{ return ""; }}
    }}

    function readUntilNull(arrBase) {{
      const lines = [];
      const psz = Process.pointerSize;
      for (let i = 0; i < MAX_LINES; i++) {{
        let tp;
        try {{ tp = Memory.readPointer(arrBase.add(i * psz)); }} catch(_) {{ break; }}
        if (!notNull(tp)) break;
        let s = readUtf8Safe(tp);
        if (!s) {{
          const q = safePtr(tp);
          if (notNull(q)) s = readUtf8Safe(q);
        }}
        if (s) lines.push(s);
      }}
      return lines.length ? lines.join("\\n") : null;
    }}

    function readAllLines(container) {{
      const inlineBase = container.add(OFF_TXT);
      const A = readUntilNull(inlineBase);
      const arrPtr = safePtr(inlineBase);
      const B = notNull(arrPtr) ? readUntilNull(arrPtr) : null;
      if (A && B) return (B.length > A.length) ? B : A;
      return A || B || null;
    }}

    function readSingle(container) {{
      const p = safePtr(container.add(OFF_TXT));
      let s = readUtf8Safe(p);
      if (!s) {{
        const q = safePtr(p);
        if (notNull(q)) s = readUtf8Safe(q);
      }}
      return s || null;
    }}

    function smartRead(container) {{
      const a = readAllLines(container) || "";
      const b = readSingle(container)    || "";
      return (a.length >= b.length ? a : b) || null;
    }}

    function readStable(container) {{
      return new Promise(resolve => {{
        const deadline = Date.now() + STABILIZE_MS;
        let best = "", last = "", same = 0;
        const itv = setInterval(() => {{
          const s = smartRead(container) || "";
          if (s.length > best.length) best = s;
          same = (s === last) ? (same + 1) : 0;
          last = s;
          if (Date.now() > deadline || same >= REQUIRE_SAME_TICKS) {{
            clearInterval(itv);
            resolve((best || s).trim());
          }}
        }}, TICK_MS);
      }});
    }}

    let lastPrinted = "";
    function emit(text) {{
      const t = (text || "").trim();
      if (!t || t === lastPrinted) return;
      lastPrinted = t;
      send({{ type: "speech", text: t }});
    }}

    for (const off of WRITE_OFFSETS) {{
      Interceptor.attach(base.add(off), {{
        onEnter() {{
          const container = ptr(this.context.ecx);
          if (!container.isNull()) readStable(container).then(emit);
        }}
      }});
    }}

    send({{ type: "ready" }});
    """

    # Simple deduper on the Python side too (tiny guard)
    class _Deduper:
        def __init__(self, window_s=DEDUP_WINDOW):
            self.window = window_s
            self.seen = {}
        def accept(self, text):
            now = time.time()
            last = self.seen.get(text)
            if last and (now - last) < self.window:
                return False
            self.seen[text] = now
            # prune
            for k in list(self.seen):
                if now - self.seen[k] > self.window:
                    self.seen.pop(k, None)
            return True

    deduper = _Deduper()

    def _on_message(message, data):
        if message.get("type") == "send":
            payload = message.get("payload", {})
            if payload.get("type") == "ready":
                print("[speech] frida ready (hooks installed).")
            elif payload.get("type") == "speech":
                t = (payload.get("text") or "").strip()
                if t and deduper.accept(t):
                    # minimal behaviour: print and record; DO NOT touch any targeting globals
                    ts = time.time()
                    print(f"[speech] {t}")
                    try:
                        # keep a tiny recent history for the UI/diagnostics
                        recent_speech_log.append((ts, None, t))   # addr=None (no association)
                        npc_last_speech[None] = {"text": t, "ts": ts}
                    except Exception:
                        pass

                    # trigger quarantine if any pattern matches
                    if any(re.search(pat, t, flags=re.IGNORECASE) for pat in TRIGGERS):
                        global speech_quarantine_until, current_target_npc
                        speech_quarantine_until = time.time() + 120

                        # immediate belt-and-suspenders: release CTRL and forget current target
                        try:
                            release_key('ctrl')
                        except Exception:
                            pass
                        current_target_npc = None

                        print("[bot-detect] Quarantine activated for 2 minutes")

        elif message.get("type") == "error":
            print("[speech] frida script error:", message.get("stack") or message)

    # Attach and keep the session alive in this thread
    session = frida.attach(PROCESS_NAME)
    script = session.create_script(FRIDA_JS)
    script.on("message", _on_message)
    script.load()
    print("[speech] hooks running.")
    try:
        while True:
            time.sleep(1.0)
    except Exception:
        pass

class PlayerDataManager:
    def __init__(self):
        self.data = {
            "x": 0,
            "y": 0,
            "direction": 0
        }

    def update(self, x, y, direction):
        self.data["x"] = x
        self.data["y"] = y
        self.data["direction"] = direction

    def get_data(self):
        return self.data

class AddressManager:
    def __init__(self):
        self.addresses = {}

    def add_address(self, address):
        address1 = int(address, 16)
        address2 = address1 + 2
        address1_hex = hex(address1).upper()
        address2_hex = hex(address2).upper()
        if address1_hex not in self.addresses:
            self.addresses[address1_hex] = {
                "paired_address": address2_hex,
                "last_x": None,
                "last_y": None,
                "last_moved": time.time(),
                "is_dead_counter": 0,
                "last_is_dead_value": None,
                # NEW: robustness fields
                "first_seen_ts": time.time(),
                "oob_strikes": 0,
                "last_good_xy": None,
                "last_unique_id": None,
                "got_hit": None
            }
            return True
        return False

    def remove_address(self, address):
        address1 = int(address, 16)
        address1_hex = hex(address1).upper()
        if address1_hex in self.addresses:
            del self.addresses[address1_hex]
            return True
        return False

    def list_addresses(self):
        return [{"X": x, "Y": data["paired_address"]} for x, data in self.addresses.items()]

manager = AddressManager()
player_data_manager = PlayerDataManager()
map_data = []

class PlayerDataPopup:
    def __init__(self, player_data_manager):
        self.player_data_manager = player_data_manager
        self.root = tk.Tk()
        self.root.title("Player Data")
        self.labels = {}
        self.boss_aggro_var = tk.BooleanVar(value=BOSS_AGGRO_TOGGLE)
        self.create_widgets()
        self.create_styles()
        self.update_ui()
        
        # Bind window close event to save settings
        self.root.protocol("WM_DELETE_WINDOW", self.on_closing)

    def create_widgets(self):
        self.frame = ttk.Frame(self.root, padding="10")
        self.frame.grid(row=0, column=0, sticky=(tk.W, tk.E, tk.N, tk.S))
        
        # ==================== BOSS AGGRO SECTION ====================
        boss_frame = ttk.LabelFrame(self.frame, text="Is Boss Aggro? ", padding="5")
        boss_frame.grid(row=0, column=0, columnspan=2, sticky=(tk.W, tk.E), pady=(0, 10))
        
        ttk.Label(boss_frame, text="Enable early stand-up when NPCs detected:").grid(row=0, column=0, sticky=tk.W)
        boss_aggro_checkbox = ttk.Checkbutton(boss_frame, text="Enable", variable=self.boss_aggro_var, 
                                             command=self.on_boss_aggro_toggle)
        boss_aggro_checkbox.grid(row=0, column=1, sticky=tk.W, padx=(10, 0))
        
        self.boss_aggro_status = ttk.Label(boss_frame, text="Status: ENABLED", foreground="green")
        self.boss_aggro_status.grid(row=1, column=0, columnspan=2, sticky=tk.W, pady=(5, 0))
        
        # ==================== PLAYER STATS SECTION ====================
        stats_frame = ttk.LabelFrame(self.frame, text="Player Stats", padding="5")
        stats_frame.grid(row=4, column=2, sticky=(tk.W, tk.E), padx=(20, 0), pady=(10, 0))

        self.stats_labels = {}
        row = 0
        for stat in ["exp","level","tnl","weight","vit","dex","acc","def","pwr","crit",
                     "armor","eva","hit_rate","max_dmg","min_dmg","aura","max_hp","max_mana","eon"]:
            ttk.Label(stats_frame, text=f"{stat.upper()}:").grid(row=row, column=0, sticky=tk.W)
            value_label = ttk.Label(stats_frame, text="0")
            value_label.grid(row=row, column=1, sticky=tk.E)
            self.stats_labels[stat] = value_label
            row += 1

        # ==================== BOT CONTROL SECTION ====================
        bot_control_frame = ttk.LabelFrame(self.frame, text="Bot Control", padding="5")
        bot_control_frame.grid(row=1, column=0, columnspan=2, sticky=(tk.W, tk.E), pady=(0, 10))
        
        # Start/Stop buttons
        self.start_bot_button = ttk.Button(bot_control_frame, text="Start", command=self.on_start_bot, 
                                          style="success.TButton")
        self.start_bot_button.grid(row=0, column=0, sticky=tk.W, padx=(0, 5))
        
        self.stop_bot_button = ttk.Button(bot_control_frame, text="Stop", command=self.on_stop_bot, 
                                         style="danger.TButton", state=tk.DISABLED)
        self.stop_bot_button.grid(row=0, column=1, sticky=tk.W, padx=(0, 5))
        
        # Bot status
        self.bot_status_label = ttk.Label(bot_control_frame, text="Status: STOPPED", foreground="red")
        self.bot_status_label.grid(row=1, column=0, columnspan=2, sticky=tk.W, pady=(5, 0))
        
        # --- CLICK/LOOT TOGGLE ---
        self.click_toggle_var = tk.BooleanVar(value=CLICKING_ENABLED)
        click_frame = ttk.LabelFrame(self.frame, text="Corpse/Loot Clicking", padding="5")
        click_frame.grid(row=6, column=2, columnspan=2, sticky=(tk.W, tk.E), pady=(0, 10))

        ttk.Checkbutton(
            click_frame,
            text="Enable clicking after kills",
            variable=self.click_toggle_var,
            command=self.on_click_toggle
        ).grid(row=0, column=0, sticky=tk.W)

        # ==================== SIT TIMER SECTION ====================
        timer_frame = ttk.LabelFrame(self.frame, text="Sit Timer Configuration", padding="5")
        timer_frame.grid(row=2, column=0, columnspan=2, sticky=(tk.W, tk.E), pady=(0, 10))
        
        ttk.Label(timer_frame, text="Sit (seconds)").grid(row=0, column=0, sticky=tk.W)
        self.sit_timer_var = tk.StringVar(value=str(SIT_TIMER_SECONDS))
        sit_timer_entry = ttk.Entry(timer_frame, textvariable=self.sit_timer_var, width=8)
        sit_timer_entry.grid(row=0, column=1, sticky=tk.W, padx=(10, 0))
        sit_timer_entry.bind('<FocusOut>', self.on_sit_timer_change)
        sit_timer_entry.bind('<Return>', self.on_sit_timer_change)
        
        self.sit_timer_status = ttk.Label(timer_frame, text=f"Current: {SIT_TIMER_SECONDS}s", foreground="blue")
        self.sit_timer_status.grid(row=1, column=0, columnspan=2, sticky=tk.W, pady=(5, 0))
        
        # ==================== LAST MOVED TIMER SECTION ====================
        last_moved_frame = ttk.LabelFrame(self.frame, text="Stale Npc", padding="5")
        last_moved_frame.grid(row=3, column=0, columnspan=2, sticky=(tk.W, tk.E), pady=(0, 10))
        
        ttk.Label(last_moved_frame, text="NPC cleanup timer (seconds):").grid(row=0, column=0, sticky=tk.W)
        self.last_moved_timer_var = tk.StringVar(value=str(LAST_MOVED_TIMER_SECONDS))
        last_moved_timer_entry = ttk.Entry(last_moved_frame, textvariable=self.last_moved_timer_var, width=8)
        last_moved_timer_entry.grid(row=0, column=1, sticky=tk.W, padx=(10, 0))
        last_moved_timer_entry.bind('<FocusOut>', self.on_last_moved_timer_change)
        last_moved_timer_entry.bind('<Return>', self.on_last_moved_timer_change)
        
        self.last_moved_timer_status = ttk.Label(last_moved_frame, text=f"Current: {LAST_MOVED_TIMER_SECONDS}s", foreground="blue")
        self.last_moved_timer_status.grid(row=1, column=0, columnspan=2, sticky=tk.W, pady=(5, 0))
        
        # ==================== FLANK RANGE SECTION ====================
        flank_frame = ttk.LabelFrame(self.frame, text="Range", padding="5")
        flank_frame.grid(row=5, column=2, sticky=(tk.W, tk.E), padx=(20, 0), pady=(10, 0))

        ttk.Label(flank_frame, text="Tiles (1-5):").grid(row=0, column=0, sticky=tk.W)
        self.flank_range_var = tk.StringVar(value=str(FLANK_RANGE))
        flank_entry = ttk.Entry(flank_frame, textvariable=self.flank_range_var, width=6)
        flank_entry.grid(row=0, column=1, sticky=tk.W, padx=(10, 0))
        flank_entry.bind('<FocusOut>', self.on_flank_range_change)
        flank_entry.bind('<Return>', self.on_flank_range_change)

        self.flank_range_status = ttk.Label(flank_frame, text=f"Current: {FLANK_RANGE}", foreground="blue")
        self.flank_range_status.grid(row=1, column=0, columnspan=2, sticky=tk.W, pady=(5, 0))

        # ==================== HOME LOCATION SECTION ====================
        home_frame = ttk.LabelFrame(self.frame, text="Home Coordinates", padding="5")
        home_frame.grid(row=4, column=0, columnspan=2, sticky=(tk.W, tk.E), pady=(0, 10))
        
        ttk.Label(home_frame, text="X:").grid(row=0, column=0, sticky=tk.W)
        self.home_x_var = tk.StringVar(value=str(HOME_POS[0]))
        home_x_entry = ttk.Entry(home_frame, textvariable=self.home_x_var, width=6)
        home_x_entry.grid(row=0, column=1, sticky=tk.W, padx=(5, 0))
        
        ttk.Label(home_frame, text="Y:").grid(row=0, column=2, sticky=tk.W, padx=(10, 0))
        self.home_y_var = tk.StringVar(value=str(HOME_POS[1]))
        home_y_entry = ttk.Entry(home_frame, textvariable=self.home_y_var, width=6)
        home_y_entry.grid(row=0, column=3, sticky=tk.W, padx=(5, 0))
        
        home_apply_button = ttk.Button(home_frame, text="Apply", command=self.on_home_change)
        home_apply_button.grid(row=0, column=4, sticky=tk.W, padx=(10, 0))
        
        home_set_current_button = ttk.Button(home_frame, text="Set from current", command=self.set_home_from_current)
        home_set_current_button.grid(row=0, column=5, sticky=tk.W, padx=(5, 0))
        
        self.home_status = ttk.Label(home_frame, text=f"Current: ({HOME_POS[0]}, {HOME_POS[1]})", foreground="blue")
        self.home_status.grid(row=1, column=0, columnspan=6, sticky=tk.W, pady=(5, 0))
        
        # --- HOME ROUTINE TOGGLE ---
        home_toggle_var = tk.BooleanVar(value=RUN_HOME_AFTER_KILL)
        self.home_toggle_var = home_toggle_var
        home_frame = ttk.LabelFrame(self.frame, text="Home Routine (Run After Kill)", padding="5")
        home_frame.grid(row=6, column=0, columnspan=2, sticky=(tk.W, tk.E), pady=(0, 10))

        # --- Add a dedicated right column for chat ---
        self.right_frame = ttk.Frame(self.frame, padding="4")
        # place it in column 3 (map canvas uses column 2); adjust if your grid differs
        self.right_frame.grid(row=0, column=3, rowspan=12, sticky=(tk.N, tk.S, tk.E, tk.W), padx=(8,0))

        ttk.Label(self.right_frame, text="Recent Chat").grid(row=0, column=0, sticky=tk.W)
        self.chat_list = tk.Listbox(self.right_frame, width=48, height=13)
        self.chat_list.grid(row=1, column=0, sticky=(tk.N, tk.S, tk.E, tk.W))

        self.last_speech_lbl = ttk.Label(self.right_frame, text="Last: ")
        self.last_speech_lbl.grid(row=2, column=0, sticky=tk.W, pady=(6,0))

        ttk.Checkbutton(
            home_frame,
            text="Enable (Bossing)",
            variable=home_toggle_var,
            command=self.on_home_toggle
        ).grid(row=0, column=0, sticky=tk.W)

        # ==================== NPC TARGET MANAGEMENT SECTION ====================
        npc_frame = ttk.LabelFrame(self.frame, text="NPC Target Management", padding="5")
        npc_frame.grid(row=5, column=0, columnspan=2, sticky=(tk.W, tk.E), pady=(0, 10))
        
        # Add NPC target
        ttk.Label(npc_frame, text="Add NPC ID:").grid(row=0, column=0, sticky=tk.W)
        self.add_npc_var = tk.StringVar()
        add_npc_entry = ttk.Entry(npc_frame, textvariable=self.add_npc_var, width=8)
        add_npc_entry.grid(row=0, column=1, sticky=tk.W, padx=(5, 0))
        add_npc_entry.bind('<Return>', self.add_npc_target)
        
        add_npc_button = ttk.Button(npc_frame, text="Add", command=self.add_npc_target)
        add_npc_button.grid(row=0, column=2, sticky=tk.W, padx=(5, 0))
        
        # Remove NPC target
        ttk.Label(npc_frame, text="Remove NPC ID:").grid(row=1, column=0, sticky=tk.W, pady=(5, 0))
        self.remove_npc_var = tk.StringVar()
        remove_npc_entry = ttk.Entry(npc_frame, textvariable=self.remove_npc_var, width=8)
        remove_npc_entry.grid(row=1, column=1, sticky=tk.W, padx=(5, 0), pady=(5, 0))
        remove_npc_entry.bind('<Return>', self.remove_npc_target)
        
        remove_npc_button = ttk.Button(npc_frame, text="Remove", command=self.remove_npc_target)
        remove_npc_button.grid(row=1, column=2, sticky=tk.W, padx=(5, 0), pady=(5, 0))
        
        # Current targets display
        ttk.Label(npc_frame, text="Current Targets:").grid(row=2, column=0, sticky=tk.W, pady=(10, 0))
        self.targets_display = ttk.Label(npc_frame, text="", foreground="green", font=("TkDefaultFont", 8))
        self.targets_display.grid(row=3, column=0, columnspan=3, sticky=tk.W, pady=(5, 0))
        
        # ==================== MAP CANVAS ====================
        map_frame = ttk.LabelFrame(self.frame, text="Map View", padding="5")
        map_frame.grid(row=0, column=2, rowspan=3, padx=(20, 0), sticky=(tk.W, tk.E, tk.N, tk.S))
        
        self.canvas = tk.Canvas(map_frame, width=200, height=200, bg="white")
        self.canvas.grid(row=0, column=0, sticky=(tk.W, tk.E, tk.N, tk.S))
        
        # ==================== PLAYER DATA SECTION ====================
        player_frame = ttk.LabelFrame(self.frame, text="Player Data", padding="5")
        player_frame.grid(row=3, column=2, sticky=(tk.W, tk.E), padx=(20, 0), pady=(10, 0))
        
        # Player data labels
        for idx, text in enumerate(["X", "Y", "Direction"]):
            ttk.Label(player_frame, text=f"{text}:").grid(row=idx, column=0, sticky=tk.W)
            value_label = ttk.Label(player_frame, text="0")
            value_label.grid(row=idx, column=1, sticky=tk.E, padx=(10, 0))
            self.labels[text] = value_label

    def on_home_toggle(self):
        global RUN_HOME_AFTER_KILL
        RUN_HOME_AFTER_KILL = self.home_toggle_var.get()
        print(f"[TOGGLE] RUN_HOME_AFTER_KILL = {RUN_HOME_AFTER_KILL}")

    def create_styles(self):
        style = ttk.Style(self.root)
        style.theme_use('default')
        style.configure("red.Horizontal.TProgressbar", troughcolor='white', background='red')
        style.configure("blue.Horizontal.TProgressbar", troughcolor='white', background='blue')
        
        # Custom button styles
        style.configure("success.TButton", background="green", foreground="white")
        style.configure("danger.TButton", background="red", foreground="white")

    def on_click_toggle(self):
        global CLICKING_ENABLED
        CLICKING_ENABLED = self.click_toggle_var.get()
        print(f"[TOGGLE] CLICKING_ENABLED = {CLICKING_ENABLED}")
        save_settings()

    def update_ui(self):
        data = self.player_data_manager.get_data()
        self.labels["X"].config(text=data["x"])
        self.labels["Y"].config(text=data["y"])
        self.labels["Direction"].config(text=data["direction"])
        self.flank_range_status.config(text=f"Current: {FLANK_RANGE}")
        self.click_toggle_var.set(CLICKING_ENABLED)
        
        # Update boss aggro status label
        if BOSS_AGGRO_TOGGLE:
            self.boss_aggro_status.config(text="Status: ENABLED", foreground="green")
        else:
            self.boss_aggro_status.config(text="Status: DISABLED", foreground="red")
        
        # Update sit timer status
        self.sit_timer_status.config(text=f"Current: {SIT_TIMER_SECONDS}s")
        
        # Update last moved timer status
        self.last_moved_timer_status.config(text=f"Current: {LAST_MOVED_TIMER_SECONDS}s")
        
        # Update bot status
        if bot_running:
            self.bot_status_label.config(text="Status: RUNNING", foreground="green")
            self.start_bot_button.config(state=tk.DISABLED)
            self.stop_bot_button.config(state=tk.NORMAL)
        else:
            self.bot_status_label.config(text="Status: STOPPED", foreground="red")
            self.start_bot_button.config(state=tk.NORMAL)
            self.stop_bot_button.config(state=tk.DISABLED)
        
        # Update home status
        self.home_status.config(text=f"Current: ({HOME_POS[0]}, {HOME_POS[1]})")
        
        # Update targets display
        targets_text = ", ".join(map(str, sorted(MOB_ID_FILTERS)))
        if targets_text:
            self.targets_display.config(text=targets_text)
        else:
            self.targets_display.config(text="No targets set", foreground="red")
        
        self.draw_map()
        self.root.after(100, self.update_ui)

        # --- Update chat list from recent_speech_log ---
        try:
            self.chat_list.delete(0, tk.END)
            # show last 30 entries (or fewer)
            for ts, addr, text in list(recent_speech_log)[-30:]:
                hh = time.strftime("%H:%M:%S", time.localtime(ts))
                who = (addr[-6:] if addr else "??")
                self.chat_list.insert(tk.END, f"{hh} [{who}] {text[:70]}")
            if recent_speech_log:
                ts, addr, text = recent_speech_log[-1]
                self.last_speech_lbl.config(text=f"Last: {text[:80]}")
            else:
                self.last_speech_lbl.config(text="Last: ")
        except Exception:
            pass

        # ==================== UPDATE PLAYER STATS ====================
        stats = read_all_stats()
        if stats:
            for key, val in stats.items():
                if key in self.stats_labels:
                    self.stats_labels[key].config(text=str(val if val is not None else "N/A"))

    def draw_map(self):
        # Clear previous drawings.
        self.canvas.delete("all")
        # Set canvas and grid parameters.
        canvas_size = 200
        max_x = 20
        max_y = 20
        cell_width = canvas_size / max_x
        cell_height = canvas_size / max_y
        # Draw a gray background covering the entire canvas.
        self.canvas.create_rectangle(0, 0, canvas_size, canvas_size, fill="gray", outline="")     
        # Draw vertical grid lines.
        for i in range(max_x + 1):
            x = i * cell_width
            self.canvas.create_line(x, 0, x, canvas_size, fill="black")
        # Draw horizontal grid lines.
        for j in range(max_y + 1):
            y = j * cell_height
            self.canvas.create_line(0, y, canvas_size, y, fill="black")
        # Get player data.
        data = self.player_data_manager.get_data()
        player_x = data["x"]
        player_y = data["y"]
        # Define the center of the canvas.
        center_x = canvas_size / 2
        center_y = canvas_size / 2
        player_radius = 5
        # Draw the player at the center of the canvas.
        self.canvas.create_oval(center_x - player_radius, center_y - player_radius,
                                center_x + player_radius, center_y + player_radius,
                                fill="orange", outline="black")
        # Draw NPC markers.
        for item in map_data:
            if item["type"] == "npc":
                npc_x = item["X"]
                npc_y = item["Y"]
                # Map world coordinates to canvas positions relative to the player.
                canvas_x = center_x + (npc_x - player_x) * cell_width
                canvas_y = center_y + (npc_y - player_y) * cell_height
                self.canvas.create_oval(canvas_x - 3, canvas_y - 3,
                                        canvas_x + 3, canvas_y + 3,
                                        fill="red", outline="black")
    def run(self):
        self.root.mainloop()

    def on_boss_aggro_toggle(self):
        """Handle boss aggro toggle changes"""
        global BOSS_AGGRO_TOGGLE
        BOSS_AGGRO_TOGGLE = self.boss_aggro_var.get()
        
        # Update status label
        if BOSS_AGGRO_TOGGLE:
            self.boss_aggro_status.config(text="Status: ENABLED", foreground="green")
        else:
            self.boss_aggro_status.config(text="Status: DISABLED", foreground="red")
        
        print(f"[GUI] Is Boss aggro?: {'ENABLED' if BOSS_AGGRO_TOGGLE else 'DISABLED'}")
        
        # Save settings after change
        save_settings()

    def on_flank_range_change(self, event=None):
        """Validate and apply FLANK_RANGE changes from the GUI, then persist settings."""
        global FLANK_RANGE
        try:
            val = int(self.flank_range_var.get())
            if 1 <= val <= 5:  # tweak max if you like
                FLANK_RANGE = val
                self.flank_range_status.config(text=f"Current: {FLANK_RANGE}", foreground="green")
                print(f"[GUI] Flank range set to {FLANK_RANGE}")
                save_settings()
            else:
                self.flank_range_var.set(str(FLANK_RANGE))
                self.flank_range_status.config(text=f"Must be 1–5. Kept: {FLANK_RANGE}", foreground="red")
        except ValueError:
            self.flank_range_var.set(str(FLANK_RANGE))
            self.flank_range_status.config(text=f"Must be integer. Kept: {FLANK_RANGE}", foreground="red")

    def on_start_bot(self):
        """Handle start bot button click"""
        global bot_running
        start_bot()
        self.start_bot_button.config(state=tk.DISABLED)
        self.stop_bot_button.config(state=tk.NORMAL)
        self.bot_status_label.config(text="Status: RUNNING", foreground="green")
        print("[GUI] Bot started")

    def on_stop_bot(self):
        """Handle stop bot button click"""
        global bot_running
        stop_bot()
        self.start_bot_button.config(state=tk.NORMAL)
        self.stop_bot_button.config(state=tk.DISABLED)
        self.bot_status_label.config(text="Status: STOPPED", foreground="red")
        print("[GUI] Bot stopped")

    def on_last_moved_timer_change(self, event):
        """Handle changes to the last moved timer configuration."""
        global LAST_MOVED_TIMER_SECONDS
        try:
            new_value = int(self.last_moved_timer_var.get())
            if new_value > 0 and new_value <= 300:  # Reasonable range: 1-300 seconds
                LAST_MOVED_TIMER_SECONDS = new_value
                self.last_moved_timer_status.config(text=f"Current: {LAST_MOVED_TIMER_SECONDS}s", foreground="green")
                print(f"[GUI] Last moved timer set to {LAST_MOVED_TIMER_SECONDS}s")
                # Save settings after successful change
                save_settings()
            elif new_value > 300:
                self.last_moved_timer_var.set(str(LAST_MOVED_TIMER_SECONDS))
                self.last_moved_timer_status.config(text=f"Max 300s allowed. Reset to {LAST_MOVED_TIMER_SECONDS}s", foreground="red")
                print(f"[GUI] Last moved timer too high (max 300s). Reset to {LAST_MOVED_TIMER_SECONDS}s")
            else:
                self.last_moved_timer_var.set(str(LAST_MOVED_TIMER_SECONDS))
                self.last_moved_timer_status.config(text=f"Must be positive. Reset to {LAST_MOVED_TIMER_SECONDS}s", foreground="red")
                print(f"[GUI] Last moved timer must be positive. Reset to {LAST_MOVED_TIMER_SECONDS}s")
        except ValueError:
            self.last_moved_timer_var.set(str(LAST_MOVED_TIMER_SECONDS))
            self.last_moved_timer_status.config(text=f"Must be integer. Reset to {LAST_MOVED_TIMER_SECONDS}s", foreground="red")
            print(f"[GUI] Last moved timer must be an integer. Reset to {LAST_MOVED_TIMER_SECONDS}s")

    def on_sit_timer_change(self, event):
        """Handle changes to the sit timer configuration."""
        global SIT_TIMER_SECONDS
        try:
            new_value = int(self.sit_timer_var.get())
            if new_value > 0 and new_value <= 300:  # Reasonable range: 1-300 seconds
                SIT_TIMER_SECONDS = new_value
                self.sit_timer_status.config(text=f"Current: {SIT_TIMER_SECONDS}s", foreground="green")
                print(f"[GUI] Sit timer set to {SIT_TIMER_SECONDS}s")
                # Save settings after successful change
                save_settings()
            elif new_value > 300:
                self.sit_timer_var.set(str(SIT_TIMER_SECONDS))
                self.sit_timer_status.config(text=f"Max 300s allowed. Reset to {SIT_TIMER_SECONDS}s", foreground="red")
                print(f"[GUI] Sit timer too high (max 300s). Reset to {SIT_TIMER_SECONDS}s")
            else:
                self.sit_timer_var.set(str(SIT_TIMER_SECONDS))
                self.sit_timer_status.config(text=f"Must be positive. Reset to {SIT_TIMER_SECONDS}s", foreground="red")
                print(f"[GUI] Sit timer must be positive. Reset to {SIT_TIMER_SECONDS}s")
        except ValueError:
            self.sit_timer_var.set(str(SIT_TIMER_SECONDS))
            self.sit_timer_status.config(text=f"Must be integer. Reset to {SIT_TIMER_SECONDS}s", foreground="red")
            print(f"[GUI] Sit timer must be an integer. Reset to {SIT_TIMER_SECONDS}s")

    def add_npc_target(self, event=None):
        """Adds a new NPC ID to the target list."""
        npc_id = self.add_npc_var.get().strip()
        if npc_id:
            try:
                npc_id_int = int(npc_id)
                if npc_id_int not in MOB_ID_FILTERS:
                    MOB_ID_FILTERS.add(npc_id_int)
                    # immediate UI feedback (update_ui also refreshes it)
                    targets_text = ", ".join(map(str, sorted(MOB_ID_FILTERS)))
                    self.targets_display.config(text=targets_text, foreground="green")
                    print(f"[GUI] Added NPC ID {npc_id_int} to targets.")
                    save_settings()
                else:
                    print(f"[GUI] NPC ID {npc_id_int} is already in the target list.")
            except ValueError:
                print(f"[GUI] Invalid NPC ID format: {npc_id}")
        self.add_npc_var.set("")

    def remove_npc_target(self, event=None):
        """Removes an NPC ID from the target list."""
        npc_id = self.remove_npc_var.get().strip()
        if npc_id:
            try:
                npc_id_int = int(npc_id)
                if npc_id_int in MOB_ID_FILTERS:
                    MOB_ID_FILTERS.remove(npc_id_int)
                    targets_text = ", ".join(map(str, sorted(MOB_ID_FILTERS)))
                    if targets_text:
                        self.targets_display.config(text=targets_text, foreground="green")
                    else:
                        self.targets_display.config(text="No targets set", foreground="red")
                    print(f"[GUI] Removed NPC ID {npc_id_int} from targets.")
                    save_settings()
                else:
                    print(f"[GUI] NPC ID {npc_id_int} not found in the target list.")
            except ValueError:
                print(f"[GUI] Invalid NPC ID format: {npc_id}")
        self.remove_npc_var.set("")

    def on_closing(self):
        """Saves settings and exits the GUI."""
        save_settings()
        self.root.destroy()

    def on_home_change(self, event=None):
        """Validate and apply HOME_POS changes from the GUI, then persist settings."""
        global HOME_POS
        x_str = self.home_x_var.get().strip()
        y_str = self.home_y_var.get().strip()
        try:
            new_x = int(x_str)
            new_y = int(y_str)
            HOME_POS = (new_x, new_y)
            self.home_status.config(text=f"Current: ({HOME_POS[0]}, {HOME_POS[1]})", foreground="green")
            print(f"[GUI] Home location set to {HOME_POS}")
            save_settings()
        except ValueError:
            # Revert fields to current HOME_POS
            self.home_x_var.set(str(HOME_POS[0]))
            self.home_y_var.set(str(HOME_POS[1]))
            self.home_status.config(text=f"Invalid input. Current: ({HOME_POS[0]}, {HOME_POS[1]})", foreground="red")
            print("[GUI] Invalid home location; must be integers.")

    def set_home_from_current(self):
        """Set HOME_POS from the current player position via player_data_manager."""
        global HOME_POS
        try:
            data = self.player_data_manager.get_data()
            new_x = int(data.get("x", HOME_POS[0]))
            new_y = int(data.get("y", HOME_POS[1]))
            HOME_POS = (new_x, new_y)
            # Reflect in fields and status
            self.home_x_var.set(str(new_x))
            self.home_y_var.set(str(new_y))
            self.home_status.config(text=f"Current: ({HOME_POS[0]}, {HOME_POS[1]})", foreground="green")
            print(f"[GUI] Home location set from current position: {HOME_POS}")
            save_settings()
        except Exception as e:
            self.home_status.config(text=f"Failed to set from current pos. Current: ({HOME_POS[0]}, {HOME_POS[1]})", foreground="red")
            print(f"[GUI] Failed to set home from current pos: {e}")

    

def check_player_data(x_address, y_address, directional_address):
    """
    Builds the per-tick snapshot for player + NPCs.

    Priority:
      1) NOT IN LIVE  -> instant removal (authoritative)
      2) EXP (handled elsewhere)
      3) COORDS       -> publish only for live, in-bounds entities

    Never ghost-publishes. If an NPC isn't live this tick, it is removed and not appended.

    Expects globals:
      pm, manager, player_data_manager, map_data, bot_running,
      initialize_pymem, INVALID_COORD_LIMIT, MOB_ID_OFFSET, SPAWN_UID_OFFSET,
      RESPAWN_CHANGE_SEC, LAST_MOVED_TIMER_SECONDS
    Side-channel:
      RECENT_REMOVALS[addr_hex] = (reason:str, ts:float)
    """
    import time

    FUNC = "check_player_data"
    COORD_FORGIVE_FRAMES = 0  # set 0 to disable coordinate forgiveness
    OOB_STRIKES_DEFAULT = 0   # persistent OOB without a last_good_xy -> toss
    OOB_STRIKES_TARGET = 0    # stricter for current target

    # ---- side-channel for diagnostics (read by monitor) ----
    if "RECENT_REMOVALS" not in globals():
        globals()["RECENT_REMOVALS"] = {}
    RECENT_REMOVALS = globals()["RECENT_REMOVALS"]

    def _log(msg):
        print(f"[{FUNC}][{time.strftime('%H:%M:%S')}] {msg}")

    def _coords_oob(xv: int, yv: int) -> bool:
        return (
            xv is None or yv is None or
            xv <= 0 or yv <= 0 or
            xv > INVALID_COORD_LIMIT or yv > INVALID_COORD_LIMIT
        )

    def _ids_look_valid(uid: int, suid: int) -> bool:
        # Adjust sentinels if your game differs.
        return not (uid in (0, -1, 0xFFFF) or suid in (0, -1, 0xFFFF))

    def _instant_not_in_live_remove(addr_hex: str, now: float, reason: str = "not in live"):
        RECENT_REMOVALS[addr_hex] = (reason, now)
        print(f"[REMOVE] {addr_hex} -> {reason} at {int(now)}")

        try:
            if addr_hex == globals().get("current_target_npc"):
                # skip if we just killed this addr (EXP hook or otherwise)
                last_k = RECENTLY_KILLED.get(addr_hex, 0.0)
                if (time.monotonic() - last_k) >= KILL_QUARANTINE_SEC and not _in_immunity(addr_hex):
                    _fire_kill_once(addr_hex, reason=reason.upper())
                else:
                    print(f"[REMOVE] duplicate kill suppressed for {addr_hex} ({reason})")
        except Exception:
            pass

        try:
            manager.remove_address(addr_hex)
        except Exception as e:
            _log(f"REMOVE_ERR({reason}): {addr_hex} | {e}")


    # ---------- Authoritative pre-pass ----------
    # Return a dict of addr_hex -> (x, y, uid, suid)
    def _build_live_info():
        live_info = {}
        for addr_hex, meta in list(manager.addresses.items()):
            try:
                ax = int(addr_hex, 16)
                ay = int(meta["paired_address"], 16)

                x = pm.read_short(ax)
                y = pm.read_short(ay)
                uid  = pm.read_short(ax - MOB_ID_OFFSET)
                suid = pm.read_short(ax - SPAWN_UID_OFFSET)

                if not _ids_look_valid(uid, suid):
                    continue
                if _coords_oob(x, y):
                    continue

                live_info[addr_hex] = (x, y, uid, suid)
            except Exception:
                # any read failure -> not live in this pre-pass
                continue
        return live_info

    global pm
    initialize_pymem()

    try:
        while True:
            if not bot_running:
                time.sleep(0.1)
                continue

            try:
                # --- player read ---
                px = pm.read_short(x_address)
                py = pm.read_short(y_address)
                direction = pm.read_bytes(directional_address, 1)[0]
                player_data_manager.update(px, py, direction)

                # --- authoritative live snapshot (pre-pass) ---
                live_info = _build_live_info()
                live_addrs = set(live_info.keys())

                # Build a fresh frame starting with player
                next_frame = [{
                    "type": "player",
                    "X": px,
                    "Y": py,
                    "direction": direction,
                }]

                now = time.time()

                # --- authoritative NOT-IN-LIVE cull first ---
                for addr_hex in list(manager.addresses.keys()):
                    if addr_hex not in live_addrs:
                        _instant_not_in_live_remove(addr_hex, now, reason="not in live")
                # After this, only iterate addresses that are confirmed live:
                for addr_hex in list(live_addrs):
                    meta = manager.addresses.get(addr_hex)
                    if meta is None:
                        # could have been removed above
                        continue

                    # We already have a good read from the pre-pass
                    x, y, uid, suid = live_info[addr_hex]

                    # UNIQUE-ID / SPAWN-UID FLIP (respawn => old mob died)
                    last_uid  = meta.get("last_unique_id")
                    last_suid = meta.get("last_spawn_uid")

                    if last_uid is None and last_suid is None:
                        meta["last_unique_id"] = uid
                        meta["last_spawn_uid"] = suid
                    elif uid != last_uid or suid != last_suid:
                        _instant_not_in_live_remove(addr_hex, now, reason=f"uid flip {last_uid}->{uid} | suid {last_suid}->{suid}")
                        continue
                    else:
                        meta["last_unique_id"] = uid
                        meta["last_spawn_uid"] = suid


                    # Housekeeping fields (for optional OOB forgiveness)
                    meta.setdefault("first_seen_ts", now)
                    meta.setdefault("oob_strikes", 0)
                    meta.setdefault("last_good_xy", None)
                    meta.setdefault("forgive_left", COORD_FORGIVE_FRAMES)

                    # Optional forgiveness logic (kept but defaulted to off)
                    bad = _coords_oob(x, y)
                    use_x, use_y = x, y
                    fresh_spawn = (now - meta["first_seen_ts"]) < RESPAWN_CHANGE_SEC
                    target = globals().get("current_target_npc")
                    bad_needed = OOB_STRIKES_TARGET if addr_hex == target else OOB_STRIKES_DEFAULT

                    if bad:
                        if meta["last_good_xy"] is not None and meta["forgive_left"] > 0:
                            use_x, use_y = meta["last_good_xy"]
                            meta["forgive_left"] -= 1
                        else:
                            if fresh_spawn:
                                meta["oob_strikes"] = 0
                                if meta["last_good_xy"] is None:
                                    # skip publishing this frame for a fresh spawn with no safe coords
                                    continue
                            else:
                                meta["oob_strikes"] += 1

                            if meta["oob_strikes"] >= bad_needed and meta["last_good_xy"] is None:
                                _instant_not_in_live_remove(
                                    addr_hex, now,
                                    reason=f"OOB X={x} Y={y} (limit={INVALID_COORD_LIMIT})"
                                )
                                continue
                    else:
                        # Good coords: reset OOB state and cache
                        meta["oob_strikes"] = 0
                        meta["last_good_xy"] = (x, y)
                        meta["forgive_left"] = COORD_FORGIVE_FRAMES
                        use_x, use_y = x, y

                    # Movement freshness (for stale cleanup elsewhere)
                    lx, ly = meta.get("last_x"), meta.get("last_y")
                    if (lx != use_x) or (ly != use_y):
                        meta["last_x"] = use_x
                        meta["last_y"] = use_y
                        meta["last_moved"] = now
                    else:
                        # Ensure last_moved exists for stale sweeps
                        meta.setdefault("last_moved", now)

                    # Append (never ghost-publish)
                    next_frame.append({
                        "type": "npc",
                        "X": use_x,
                        "Y": use_y,
                        "unique_id": uid,
                        "spawn_uid": suid,
                        "address_x": addr_hex,
                        "address_y": meta["paired_address"],
                    })

                # publish atomically
                map_data[:] = next_frame

            except Exception as e:
                _log(f"tick error: {e}")

            time.sleep(0.1)

    except Exception as e:
        _log(f"failed to initialize: {e}")


def on_message(message, data):
    if message['type'] == 'send':
        payload = message['payload']
        action = payload.get('action')
        address = payload.get('address')
        if action == 'add' and address is not None:
            manager.add_address(address)

def start_frida(npc_address):
    print("Npc Started")
    frida_script = f"""
Interceptor.attach(Module.findBaseAddress("Endless.exe").add({npc_address}), {{
    onEnter: function(args) {{
        var eax = this.context.eax.toInt32();
        var offset = {varOffset};
        var address = eax + offset;
        var addressHex = '0x' + address.toString(16).toUpperCase();
        send({{action: 'add', address: addressHex}});
    }}
}});
"""
    session = frida.attach("Endless.exe")
    script = session.create_script(frida_script)
    script.on('message', on_message)
    script.load()

def _pick_point_from_direction(points, facing: int):
    """
    Returns exactly one (x,y) from the 4 saved points based on facing.
    Expected order of `points`: [Up, Right, Down, Left].
    """
    pts = list(points)[:4]
    if len(pts) < 4:
        print("[LOOT] Need 4 resurrect points (Up,Right,Down,Left).")
        return None
    slot = DIR_TO_SLOT.get(int(facing), 0)
    return pts[slot]

def _do_clicks(game_win, points, tag="CLICK"):
    """
    Bring the game window to front, then perform exactly 4 corpse/loot clicks.
    - Always sets clicks_in_progress during the handoff (even if disabled) so
      combat/movement threads stand down just like when clicking is enabled.
    - Best-effort pause/resume movement and release CTRL before clicking.
    - Normalizes to the first four saved points.
    """
    # --- lazy imports so this stays self-contained ---
    try:
        import time
        import pydirectinput
    except Exception:
        # If running headless tests, silently continue
        pass

    # --- globals / shared flags ---
    global clicks_in_progress
    try:
        clicks_in_progress  # threading.Event set elsewhere
    except NameError:
        # Fallback so we're safe if the flag wasn't defined yet.
        import threading
        clicks_in_progress = threading.Event()

    # Normalize points: require 4, ignore extras
    pts = list(points)[:4]
    if len(pts) < 4:
        print(f"[WARN] only {len(pts)} saved points — skipping {tag} clicks")
        return

    # Enter busy section so other routines wait on us
    clicks_in_progress.set()
    try:
        # Best-effort: pause movement and ensure no attack is held
        try:
            _pause_movement()
        except Exception:
            try:
                movement_allowed.clear()
            except Exception:
                pass
        try:
            release_key('ctrl')
        except Exception:
            pass

        # Focus game window so clicks land
        if game_win:
            try:
                game_win.activate()
                time.sleep(0.20)
            except Exception:
                pass

        # --- disabled path still yields briefly so other threads see the busy state ---
        if not globals().get("CLICKING_ENABLED", True):
            print(f"[{tag}] CLICKING_DISABLED — skipping")
            # Small yield to mirror the enabled-path handoff timing
            try:
                time.sleep(0.08)
            except Exception:
                pass
            return

        # --- enabled path: perform four click locations ---
        total = len(pts)  # should be 4
        for idx, (x, y) in enumerate(pts, start=1):
            print(f"[{tag}] clicking point {idx}/{total} at ({x},{y})")
            try:
                # Triple-click with small spacing to ensure pickup
                pydirectinput.click(x=x, y=y)
                time.sleep(0.15)
                pydirectinput.click(x=x, y=y)
                time.sleep(0.15)
                pydirectinput.click(x=x, y=y)
            except Exception as e:
                print(f"[{tag}] click {idx} failed: {e}")
            # Small move-between-points delay
            time.sleep(0.30)

        # Final settle so last click registers
        time.sleep(0.15)

    finally:
        # Best-effort resume movement
        try:
            _resume_movement()
        except Exception:
            try:
                movement_allowed.set()
            except Exception:
                pass
        # Always clear busy flag
        clicks_in_progress.clear()


def _do_directional_loot(game_win, points, facing, hold_seconds=6.0, tag="D-LOOT"):
    """
    Focus the game, pause movement, then repeatedly click ONLY the selected point
    for `hold_seconds`. Always asserts clicks_in_progress (even if disabled) so
    other threads stand down consistently with enabled behavior.
    """
    # --- lazy imports to keep this self-contained ---
    try:
        import time as _t
        import pydirectinput
    except Exception:
        # Headless/test mode safety
        pass

    # --- shared flags ---
    global clicks_in_progress
    try:
        clicks_in_progress  # threading.Event defined elsewhere
    except NameError:
        import threading
        clicks_in_progress = threading.Event()

    # Choose the target point based on facing (N/E/S/W etc.)
    target = _pick_point_from_direction(points, facing)
    if not target:
        return

    # Enter busy section so combat/home/movement wait
    clicks_in_progress.set()
    try:
        # Best-effort pause movement & release attack key
        try:
            _pause_movement()
        except Exception:
            try:
                movement_allowed.clear()
            except Exception:
                pass
        try:
            release_key('ctrl')
        except Exception:
            pass

        # Ensure game window has focus so clicks land
        if game_win:
            try:
                game_win.activate()
                _t.sleep(0.20)
            except Exception:
                pass

        # --- disabled path: keep timing/side-effects, skip actual clicks ---
        if not globals().get("CLICKING_ENABLED", True):
            print(f"[{tag}] CLICKING_DISABLED — skipping")
            # Small yield so other threads observe busy state like normal
            try:
                _t.sleep(0.08)
            except Exception:
                pass
            return

        # --- enabled path: repeatedly click the directional target ---
        x, y = target
        t0 = _t.monotonic()
        print(f"[{tag}] facing={facing} -> clicking ({x},{y}) for {hold_seconds:.1f}s")
        while (_t.monotonic() - t0) < float(hold_seconds):
            try:
                pydirectinput.click(x=x, y=y)
            except Exception as e:
                print(f"[{tag}] click err: {e}")
            _t.sleep(0.12)  # cadence between clicks (tune if needed)

        # Tiny settle so last click registers
        _t.sleep(0.05)

    finally:
        # Resume movement (best-effort)
        try:
            _resume_movement()
        except Exception:
            try:
                movement_allowed.set()
            except Exception:
                pass
        # Always clear busy flag
        clicks_in_progress.clear()

def load_walkable_tiles(file_path: str | None = None):
    """
    Loads walkable tiles from JSON, robust across platforms and launch methods.
    - Accepts optional file_path (absolute or relative).
    - If relative, or not given, we resolve via _resolve_walkable_path.
    - Falls back to a 101x101 grid if not found or invalid.
    """
    # If caller passed a path, prefer it; otherwise use CLI/env/script-dir/CWD search
    path: Path | None
    if file_path:
        p = Path(os.path.expandvars(os.path.expanduser(file_path)))
        path = p if p.is_absolute() else (Path(__file__).resolve().parent / p)
        path = path.resolve()
    else:
        path = _resolve_walkable_path(WALKABLE_ARG)

    # Try to load
    try:
        if path is None:
            raise FileNotFoundError("walkable.json not found by resolver")

        with path.open("r", encoding="utf-8") as f:
            data = json.load(f)

        tiles = data.get("safe_tiles") or []
        if tiles:
            print(f"[WALKABLE] Loaded {len(tiles)} tiles from {path}")
            return {(int(t["X"]), int(t["Y"])) for t in tiles}

        print(f"[WALKABLE] No tiles in {path}; using default grid.")
    except Exception as e:
        msg = f"{e.__class__.__name__}: {e}"
        print(f"[WALKABLE] Error loading tiles ({msg}). Using default grid.")

    # Fallback: 0..100 inclusive
    return {(x, y) for x in range(101) for y in range(101)}

def heuristic(a, b):
    return abs(a[0] - b[0]) + abs(a[1] - b[1])

def astar_pathfinding(start, goal, walkable_tiles):
    open_set = PriorityQueue()
    open_set.put((0, start))
    came_from = {}
    g_score = {start: 0}
    f_score = {start: heuristic(start, goal)}
    while not open_set.empty():
        _, current = open_set.get()
        if current == goal:
            path = []
            while current in came_from:
                path.append(current)
                current = came_from[current]
            path.append(start)
            path.reverse()
            return path
        for dx, dy in [(0, 1), (1, 0), (0, -1), (-1, 0)]:
            neighbor = (current[0] + dx, current[1] + dy)
            if neighbor in walkable_tiles:
                tentative_g_score = g_score[current] + 1
                if neighbor not in g_score or tentative_g_score < g_score[neighbor]:
                    came_from[neighbor] = current
                    g_score[neighbor] = tentative_g_score
                    f_score[neighbor] = tentative_g_score + heuristic(neighbor, goal)
                    open_set.put((f_score[neighbor], neighbor))
    return None

def find_closest_npc(player_x, player_y, npcs):
    closest_npc = None
    min_distance = float('inf')
    for npc in npcs:
        distance = abs(player_x - npc['X']) + abs(player_y - npc['Y'])
        if distance < min_distance:
            min_distance = distance
            closest_npc = npc
    return closest_npc



def key_listener():
    global pause_flag
    import keyboard
    while True:
        # Check if bot should be running
        if not bot_running:
            time.sleep(0.1)
            continue
            
        if keyboard.is_pressed(','):
            pause_flag = True
            print("Pausing for 1 minute...")
            time.sleep(60)
            pause_flag = False
            print("Resuming combat...")
        time.sleep(0.1)

last_combat_time = time.time()
sitting = False

def combat_thread():
    """
    EXP-less combat loop:
      - Picks the closest valid NPC (filtered by MOB_ID_FILTERS and walkable tiles).
      - If adjacent with clear LOS -> face + hold CTRL to attack.
      - Otherwise path toward an adjacent flank tile next to the NPC.
      - If target disappears, immediately yield so loot/home can run (no stepping first).
      - Smart wandering when no valid NPCs are present.
    """
    import time, random
    from collections import deque
    global last_combat_time, sitting, pause_flag, current_target_npc, movement_allowed, _target_immunity_until, IMMUNITY_SEC, speech_quarantine_until

    # Ensure globals exist
    try:
        _ = _target_immunity_until
    except NameError:
        _target_immunity_until = {}
    try:
        _ = IMMUNITY_SEC
    except NameError:
        IMMUNITY_SEC = 5.0

    # Walkable ground: load from your map or fall back to a simple grid
    base_walkable = set(load_walkable_tiles() or [])
    if not base_walkable:
        base_walkable = {(x, y) for x in range(101) for y in range(101)}
    
    last_direction = None
    wandering_target = None
    stuck_timer_start = None
    last_position = None
    ctrl_pressed = False
    blocked_tiles = {}         # (x, y) -> expiry_time
    movement_start_time = None
    target_tile = None

    # helper: safe flag getter
    def _flag_is_set(name):
        ev = globals().get(name)
        try:
            return bool(ev and ev.is_set())
        except Exception:
            return False

    while True:
        # Check if bot should be running
        if not bot_running:
            if ctrl_pressed:
                release_key('ctrl')
                ctrl_pressed = False
            time.sleep(0.1)
            continue
            
        # If a click sweep or home routine is running, DO NOT MOVE.
        if _flag_is_set('clicks_in_progress') or _flag_is_set('home_routine_running'):
            if ctrl_pressed:
                release_key('ctrl')
                ctrl_pressed = False
            movement_start_time = None
            target_tile = None
            last_direction = None
            time.sleep(0.02)
            continue

        # Respect global movement pause (e.g., during loot/home)
        if not movement_allowed.is_set():
            if ctrl_pressed:
                release_key('ctrl')
                ctrl_pressed = False
            time.sleep(0.05)
            continue

        now = time.time()

        # Expire temporary blocked tiles
        blocked_tiles = {tile: t for tile, t in blocked_tiles.items() if t > now}
        adjusted_walkable = base_walkable.difference(blocked_tiles.keys())

        # Need live map_data
        if not map_data:
            if ctrl_pressed:
                release_key('ctrl')
                ctrl_pressed = False
            time.sleep(0.05)
            continue

        # Extract player
        try:
            player = next(item for item in map_data if item.get("type") == "player")
        except StopIteration:
            if ctrl_pressed:
                release_key('ctrl')
                ctrl_pressed = False
            time.sleep(0.05)
            continue

        # Filter NPCs: type npc AND matches MOB_ID_FILTERS (if set)
        npcs = [n for n in map_data
                if n.get("type") == "npc" and (not MOB_ID_FILTERS or n.get("unique_id") in MOB_ID_FILTERS)]

        # --- Quarantine gate: for 2 minutes we do not attack; we only wander and avoid NPCs ---
        quarantined = (time.time() < speech_quarantine_until)

        if quarantined:
            # During quarantine we force wander: treat as if there are no valid NPCs
            valid_npcs = []
        else:
            # Normal path: only NPCs standing on walkable tiles
            valid_npcs = [npc for npc in npcs if (npc['X'], npc['Y']) in adjusted_walkable]

        # Reached previously set step tile?
        if target_tile and (player['X'], player['Y']) == target_tile:
            movement_start_time = None
            target_tile = None

        # If the current target is no longer present, treat as a kill and drop it immediately.
        if current_target_npc:
            present_addrs = {n.get("address_x") for n in npcs}
            if current_target_npc not in present_addrs:
                if ctrl_pressed:
                    release_key('ctrl')
                    ctrl_pressed = False
                movement_start_time = None
                target_tile = None
                last_direction = None

                _fire_kill_once(current_target_npc, reason="VANISH")  # <- add
                current_target_npc = None                              # <- add

                time.sleep(0.05)
                continue


        # ---- No valid NPCs → wander ----
        if not valid_npcs:
            current_target_npc = None  # clear any stale choice

            if ctrl_pressed:
                release_key('ctrl')
                ctrl_pressed = False

            # Build an avoidance set during quarantine: NPC tiles + 4-neighbors
            if quarantined:
                danger = {(n['X'], n['Y']) for n in npcs}
                danger |= {(x+1, y) for (x, y) in danger}
                danger |= {(x-1, y) for (x, y) in danger}
                danger |= {(x, y+1) for (x, y) in danger}
                danger |= {(x, y-1) for (x, y) in danger}
                tiles_for_wander = adjusted_walkable.difference(danger) or adjusted_walkable
            else:
                tiles_for_wander = adjusted_walkable

            cur_pos = (player['X'], player['Y'])
            if last_position and cur_pos == last_position:
                if not stuck_timer_start:
                    stuck_timer_start = now
                elif now - stuck_timer_start > 0.5:
                    wandering_target = random.choice(list(tiles_for_wander))
                    stuck_timer_start = None
            else:
                stuck_timer_start = None
                last_position = cur_pos

            if not wandering_target or cur_pos == wandering_target:
                wandering_target = random.choice(list(tiles_for_wander))

            path_to_wander = astar_pathfinding(cur_pos, wandering_target, adjusted_walkable)
            if path_to_wander and len(path_to_wander) > 1:
                step_x, step_y = path_to_wander[1]

                move_dir = None
                if player['X'] < step_x:
                    move_dir = 'right'
                elif player['X'] > step_x:
                    move_dir = 'left'
                if player['Y'] < step_y:
                    move_dir = 'down'
                elif player['Y'] > step_y:
                    move_dir = 'up'

                if move_dir:
                    if move_dir != last_direction:
                        press_key(move_dir, 2, 0.05)
                    else:
                        press_key(move_dir, 1, 0.05)
                    last_direction = move_dir

            time.sleep(0.02)
            continue  # end wander tick

        # ---- We have NPCs and we're not sitting ----
        if not sitting:
            npc_positions = {(n['X'], n['Y']) for n in valid_npcs}
            # Avoid stepping onto NPC tiles to keep LOS clearer
            extended_walkable = adjusted_walkable.difference(npc_positions)

            # Pick closest target
            closest = find_closest_npc(player['X'], player['Y'], valid_npcs)
            new_target = closest.get("address_x")

            # --- Arm 5s immunity ONLY when target CHANGES (per-attach window; won't slide every tick) ---
            if new_target != current_target_npc:
                if new_target:
                    _target_immunity_until[new_target] = time.monotonic() + IMMUNITY_SEC
                current_target_npc = new_target

            # If for some reason we have no target, skip the rest of this tick
            if not current_target_npc:
                if ctrl_pressed:
                    release_key('ctrl'); ctrl_pressed = False
                time.sleep(0.02)
                continue

            npc_x, npc_y = closest['X'], closest['Y']
            ply_x, ply_y = player['X'], player['Y']

            dx = abs(ply_x - npc_x)
            dy = abs(ply_y - npc_y)

            # Helper (put this near your other helpers):
            def get_flank_candidates(npc_x, npc_y, r):
                # four tiles exactly r away on same row/col
                return [
                    (npc_x - r, npc_y), (npc_x + r, npc_y),
                    (npc_x, npc_y - r), (npc_x, npc_y + r),
                ]

            # In your combat loop (assuming dx, dy are absolute diffs, and you have ply_x/ply_y):
            if ((dx == FLANK_RANGE and ply_y == npc_y) or
                (dy == FLANK_RANGE and ply_x == npc_x)):
                los = list(bresenham.bresenham(ply_x, ply_y, npc_x, npc_y))
                if all((x, y) in adjusted_walkable for x, y in los):
                    # Face the target (0:S,1:W,2:N,3:E mapping assumed elsewhere)
                    target_dir_idx = None
                    if npc_x > ply_x:
                        target_dir_idx = 3  # East
                    elif npc_x < ply_x:
                        target_dir_idx = 1  # West
                    elif npc_y > ply_y:
                        target_dir_idx = 0  # South
                    elif npc_y < ply_y:
                        target_dir_idx = 2  # North

                    player_dir = player.get('direction')
                    if target_dir_idx is not None and player_dir != target_dir_idx:
                        time.sleep(0.2)
                        press_key(['down', 'left', 'up', 'right'][target_dir_idx], 1, 0.05)

                    if not ctrl_pressed:
                        hold_key('ctrl')
                        ctrl_pressed = True

                    last_combat_time = now
                    time.sleep(0.02)
                    continue  # keep attacking this tick

            # ---- Not at desired flank distance → step toward a flank tile at FLANK_RANGE ----
            if ctrl_pressed:
                release_key('ctrl')
                ctrl_pressed = False

            flank_candidates = get_flank_candidates(npc_x, npc_y, FLANK_RANGE)


            flank_valid = [pos for pos in flank_candidates if pos in extended_walkable]

            def try_paths(candidates):
                paths = []
                for tgt in candidates:
                    p = astar_pathfinding((ply_x, ply_y), tgt, adjusted_walkable)
                    if p:
                        paths.append((p, tgt))
                if not paths:
                    return None
                return min(paths, key=lambda x: len(x[0]))

            best = try_paths(flank_valid) or try_paths([p for p in flank_candidates if p in adjusted_walkable])

            if best:
                best_path, best_target = best
                step_x, step_y = best_path[1]

                if (step_x, step_y) != target_tile:
                    movement_start_time = now
                    target_tile = (step_x, step_y)

                move_dir = None
                if ply_x < step_x:
                    move_dir = 'right'
                elif ply_x > step_x:
                    move_dir = 'left'
                if ply_y < step_y:
                    move_dir = 'down'
                elif ply_y > step_y:
                    move_dir = 'up'

                if move_dir:
                    if move_dir != last_direction:
                        press_key(move_dir, 2, 0.05)
                    else:
                        press_key(move_dir, 1, 0.05)
                    last_direction = move_dir

                # If we tried to move for >2s and didn't reach that tile, mark it blocked for 3s
                if movement_start_time and (now - movement_start_time) > 2.0:
                    if (player['X'], player['Y']) != (step_x, step_y):
                        blocked_tiles[(step_x, step_y)] = now + 3.0
                    movement_start_time = None

                time.sleep(0.02)
                continue

        # Safety: if we fall through, release attack this tick
        if ctrl_pressed:
            release_key('ctrl')
            ctrl_pressed = False

        time.sleep(0.02)


def main():
    global bot_running, totalExp, combat_baseline_exp
    load_settings()
    bot_running = False
    totalExp = None
    combat_baseline_exp = 0
    record_direction_points()
    walk_address = walkAddress
    npc_address = npcAddress
    directional_offset = directionalAddress

    print("Using hardcoded offsets:")
    print(f"Walk Address: {walk_address}")
    print(f"NPC Address: {npc_address}")
    print(f"Directional Address: {directional_offset}")

    # Patch & mem
    patch_adds_with_nops()
    initialize_pymem()

    # Hooks: keep EXP hook for stats GUI; kill logic does NOT rely on EXP
    start_frida_exp()
    start_frida_session_xy(walkAddress)
    start_frida_session_directional(directionalAddress)
    threading.Thread(target=start_frida, args=(npc_address,), daemon=True).start()
    threading.Thread(target=start_frida_weight_lock, args=(WEIGHT_WRITE_ADDRS,), daemon=True).start()

    # Monitors/loops
    threading.Thread(target=check_values, daemon=True).start()
    threading.Thread(target=check_player_data, args=(x_address, y_address, directional_address), daemon=True).start()
    threading.Thread(target=combat_thread, daemon=True).start()
    threading.Thread(target=key_listener, daemon=True).start()
    threading.Thread(target=_quarantine_cleanup_loop, daemon=True).start()
    threading.Thread(target=start_frida_speech_monitor, daemon=True).start()
    # GUI (blocks)
    PlayerDataPopup(player_data_manager).run()

if __name__ == "__main__":
    main()
