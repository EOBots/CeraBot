import ctypes
import psutil
import tkinter as tk
from tkinter import ttk, filedialog, messagebox, simpledialog
import time
import win32api
import win32con
import json
import threading
import random
import os

# === CONFIG ===
PROCESS_NAME = "Endless.exe"
WALKABLE_FILE = "harvestwalkable.json"

# Memory scan range
SCAN_START_ADDR = 0x00400000
SCAN_END_ADDR = 0x07FFFFFF

DIRECTION_KEYS = {
    "up": win32con.VK_NUMPAD8,
    "down": win32con.VK_NUMPAD2,
    "left": win32con.VK_NUMPAD4,
    "right": win32con.VK_NUMPAD6
}

# === GLOBALS ===
ADDRESS_X = None
ADDRESS_Y = None
SAFE_TILES = set()
HARVEST_NODES = []
recording_flag = False
recorded_safe_tiles = set()
recorded_nodes = []
last_direction = None
pid = None
current_points = []
sequences = []
walking_flag = False
walking_thread = None
scan_candidates = []

# === MEMORY STRUCTURES ===
class MEMORY_BASIC_INFORMATION(ctypes.Structure):
    _fields_ = [
        ("BaseAddress", ctypes.c_void_p),
        ("AllocationBase", ctypes.c_void_p),
        ("AllocationProtect", ctypes.c_ulong),
        ("RegionSize", ctypes.c_size_t),
        ("State", ctypes.c_ulong),
        ("Protect", ctypes.c_ulong),
        ("Type", ctypes.c_ulong)
    ]

# === LOAD WALKABLE JSON IF EXISTS ===
if os.path.exists(WALKABLE_FILE):
    try:
        with open(WALKABLE_FILE, "r") as f:
            data = json.load(f)
            SAFE_TILES = {(tile["X"], tile["Y"]) for tile in data.get("safe_tiles", [])}
            HARVEST_NODES = [(n["x"], n["y"], n["type"]) for n in data.get("harvest_nodes", [])]
        print(f"[INFO] Loaded {len(SAFE_TILES)} safe tiles and {len(HARVEST_NODES)} harvest nodes.")
    except Exception as e:
        print(f"[ERROR] Failed to load walkable file: {e}")
else:
    print("[INFO] No walkable file found — start recording to create one.")

def is_safe(x, y):
    """Check if coordinates are in the safe tiles set."""
    return (x, y) in SAFE_TILES

# === MEMORY + PROCESS ===
def get_pid_by_name(process_name):
    """Find process ID by name."""
    try:
        for proc in psutil.process_iter(['pid', 'name']):
            if proc.info['name'] == process_name:
                return proc.info['pid']
    except (psutil.NoSuchProcess, psutil.AccessDenied):
        pass
    return None

def open_process(pid):
    """Open process with read permissions."""
    PROCESS_VM_READ = 0x0010
    PROCESS_QUERY_INFORMATION = 0x0400
    return ctypes.windll.kernel32.OpenProcess(PROCESS_VM_READ | PROCESS_QUERY_INFORMATION, False, pid)

def read_memory(pid, address):
    """Read memory as integer (for original implementation)."""
    process = open_process(pid)
    if not process:
        raise ctypes.WinError(ctypes.get_last_error())
    
    try:
        data = ctypes.c_long()
        bytesRead = ctypes.c_ulong()
        success = ctypes.windll.kernel32.ReadProcessMemory(
            process, address, ctypes.byref(data), 
            ctypes.sizeof(data), ctypes.byref(bytesRead)
        )
        if not success:
            raise ctypes.WinError(ctypes.get_last_error())
        return data.value
    finally:
        ctypes.windll.kernel32.CloseHandle(process)

def read_memory_float(pid, address):
    """Read memory as float (for scanner)."""
    process = open_process(pid)
    if not process:
        raise Exception("Unable to open process")
    
    try:
        data = ctypes.c_float()
        bytesRead = ctypes.c_ulong()
        success = ctypes.windll.kernel32.ReadProcessMemory(
            process, ctypes.c_void_p(address),
            ctypes.byref(data), ctypes.sizeof(data),
            ctypes.byref(bytesRead)
        )
        if not success:
            raise ctypes.WinError()
        return data.value
    finally:
        ctypes.windll.kernel32.CloseHandle(process)

# === MEMORY SCANNER ===
def initial_scan_for_value(pid, value, start_addr, end_addr, progress_callback=None):
    """Performs an initial scan for a specific float value in process memory."""
    candidates = []
    process = open_process(pid)
    if not process:
        raise Exception("Could not open process")

    try:
        addr = start_addr
        regions_scanned = 0
        
        while addr < end_addr:
            mbi = MEMORY_BASIC_INFORMATION()
            if ctypes.windll.kernel32.VirtualQueryEx(process, ctypes.c_void_p(addr),
                                                   ctypes.byref(mbi), ctypes.sizeof(mbi)) == 0:
                break
                
            if progress_callback and regions_scanned % 100 == 0:
                progress = ((addr - start_addr) / (end_addr - start_addr)) * 100
                progress_callback(f"Scanning... {progress:.1f}% ({len(candidates)} found)")
                
            regions_scanned += 1
                
            # Check if region is committed and readable
            if (mbi.State == 0x1000 and  # MEM_COMMIT
                mbi.Protect & 0xFF and   # Any read access
                not mbi.Protect & 0x100):  # Not PAGE_GUARD
                
                region_size = min(mbi.RegionSize, 4*1024*1024)
                buffer_size = 4096
                
                for offset in range(0, region_size, buffer_size):
                    current_addr = mbi.BaseAddress + offset
                    current_size = min(buffer_size, region_size - offset)
                    
                    if current_size < 4:
                        continue
                        
                    buffer = (ctypes.c_byte * current_size)()
                    bytes_read = ctypes.c_size_t(0)
                    
                    if ctypes.windll.kernel32.ReadProcessMemory(
                            process, 
                            ctypes.c_void_p(current_addr), 
                            ctypes.byref(buffer), 
                            current_size,
                            ctypes.byref(bytes_read)):
                            
                        for i in range(0, bytes_read.value - 3, 4):
                            addr_to_check = current_addr + i
                            try:
                                val = ctypes.cast(ctypes.byref(buffer, i), 
                                                 ctypes.POINTER(ctypes.c_float))[0]
                                
                                if abs(val - value) < 0.01:
                                    candidates.append(addr_to_check)
                                        
                            except Exception:
                                continue
                                
            addr = mbi.BaseAddress + mbi.RegionSize
            
        return candidates
    finally:
        ctypes.windll.kernel32.CloseHandle(process)

def rescan_matches(pid, candidates, expected_value, progress_callback=None):
    """Re-scans addresses to check which match the expected value."""
    matches = []
    process = open_process(pid)
    
    if not process:
        raise Exception("Could not open process")
        
    try:
        total = len(candidates)
        for idx, addr in enumerate(candidates):
            if progress_callback and idx % 100 == 0:
                progress = (idx / total) * 100
                progress_callback(f"Rescanning... {progress:.1f}% ({len(matches)} matches)")
                
            try:
                buffer = ctypes.c_float()
                bytes_read = ctypes.c_size_t(0)
                
                if ctypes.windll.kernel32.ReadProcessMemory(
                        process, 
                        ctypes.c_void_p(addr), 
                        ctypes.byref(buffer), 
                        ctypes.sizeof(buffer),
                        ctypes.byref(bytes_read)):
                    
                    if abs(buffer.value - expected_value) < 0.01:
                        matches.append(addr)
            except Exception:
                continue
                
        return matches
    finally:
        ctypes.windll.kernel32.CloseHandle(process)

# === INPUT HELPERS ===
def send_key(key):
    """Send a directional key press and remember which direction was used."""
    global last_direction
    for name, code in DIRECTION_KEYS.items():
        if code == key:
            last_direction = name
            break
    win32api.keybd_event(key, 0, 0, 0)
    time.sleep(0.25)
    win32api.keybd_event(key, 0, win32con.KEYEVENTF_KEYUP, 0)
    time.sleep(0.1)

def hold_ctrl():
    """Hold CTRL key for 7 seconds (harvest action)."""
    win32api.keybd_event(win32con.VK_CONTROL, 0, 0, 0)
    time.sleep(7)
    win32api.keybd_event(win32con.VK_CONTROL, 0, win32con.KEYEVENTF_KEYUP, 0)

# === MOVEMENT LOGIC ===
def move_to_target(current_x, current_y, target_x, target_y):
    """Move character toward target coordinates using safe tiles."""
    directions = []
    if current_x < target_x and is_safe(current_x + 1, current_y):
        directions.append("right")
    elif current_x > target_x and is_safe(current_x - 1, current_y):
        directions.append("left")
    if current_y < target_y and is_safe(current_x, current_y + 1):
        directions.append("down")
    elif current_y > target_y and is_safe(current_x, current_y - 1):
        directions.append("up")

    if directions:
        send_key(DIRECTION_KEYS[random.choice(directions)])
    else:
        alt = []
        if is_safe(current_x + 1, current_y): alt.append("right")
        if is_safe(current_x - 1, current_y): alt.append("left")
        if is_safe(current_x, current_y + 1): alt.append("down")
        if is_safe(current_x, current_y - 1): alt.append("up")
        if alt:
            send_key(DIRECTION_KEYS[random.choice(alt)])

def face_harvest_node(current_x, current_y):
    """Face toward an adjacent harvest node if one exists."""
    for nx, ny, _ in HARVEST_NODES:
        if abs(current_x - nx) + abs(current_y - ny) == 1:
            if ny < current_y: send_key(DIRECTION_KEYS["up"])
            elif ny > current_y: send_key(DIRECTION_KEYS["down"])
            elif nx < current_x: send_key(DIRECTION_KEYS["left"])
            elif nx > current_x: send_key(DIRECTION_KEYS["right"])
            return True
    return False

def reroute_around_block(current_x, current_y):
    """Attempt to move around obstacles when stuck."""
    print("[!] Rerouting around block...")
    options = [
        (current_x + 1, current_y, "right"),
        (current_x - 1, current_y, "left"),
        (current_x, current_y + 1, "down"),
        (current_x, current_y - 1, "up")
    ]
    random.shuffle(options)
    for nx, ny, d in options:
        if is_safe(nx, ny):
            send_key(DIRECTION_KEYS[d])
            time.sleep(0.3)
            return

# === ADDRESS FINDER ===
def find_coordinates():
    """Start the coordinate finding wizard."""
    global scan_candidates, pid, ADDRESS_X, ADDRESS_Y
    
    if pid is None:
        messagebox.showerror("Error", f"{PROCESS_NAME} not found. Click 'Refresh Process' first.")
        return
    
    # Step 1: Get initial X coordinate
    x_value = simpledialog.askfloat("Initial Value", 
        "Enter your current X coordinate:\n(Check in-game, usually shown in UI)")
    if x_value is None:
        return
    
    def update_status(msg):
        status_var.set(msg)
        root.update()
    
    # Step 2: Initial scan
    update_status("Scanning memory... This may take 30-60 seconds...")
    try:
        scan_candidates = initial_scan_for_value(
            pid, x_value, SCAN_START_ADDR, SCAN_END_ADDR, update_status
        )
        
        if not scan_candidates:
            messagebox.showwarning("No Matches", 
                "No matches found. Make sure:\n" +
                "1. The X coordinate value is correct\n" +
                "2. The game is running\n" +
                "3. You're not in a loading screen")
            status_var.set("Scan failed - no matches found")
            return
        
        status_var.set(f"Found {len(scan_candidates)} candidates")
        
        # Step 3: Refinement loop
        refine_coordinates(update_status)
        
    except Exception as e:
        messagebox.showerror("Error", f"Scan error: {str(e)}")
        status_var.set("Scan failed")

def refine_coordinates(update_status):
    """Refine coordinate search with multiple scans."""
    global scan_candidates, ADDRESS_X, ADDRESS_Y, pid
    
    iteration = 1
    while len(scan_candidates) > 10:
        result = messagebox.askquestion("Move Character",
            f"Found {len(scan_candidates)} candidates.\n\n" +
            f"Step {iteration + 1}:\n" +
            "1. Move your character (change X position)\n" +
            "2. Note the new X coordinate\n" +
            "3. Click 'Yes' to continue\n\n" +
            "Click 'No' to select from current candidates",
            icon='question')
        
        if result == 'no':
            break
        
        new_x = simpledialog.askfloat("New Value", 
            f"Enter your new X coordinate after moving:")
        if new_x is None:
            return
        
        update_status(f"Rescanning {len(scan_candidates)} addresses...")
        scan_candidates = rescan_matches(pid, scan_candidates, new_x, update_status)
        
        if not scan_candidates:
            messagebox.showwarning("No Matches", 
                "No addresses matched. The value might have changed too much.\n" +
                "Try smaller movements or restart the scan.")
            status_var.set("Rescan failed - no matches")
            return
        
        update_status(f"Found {len(scan_candidates)} matches")
        iteration += 1
    
    # Select final address
    if scan_candidates:
        ADDRESS_X = select_address_from_candidates(scan_candidates, "X")
        
        if ADDRESS_X:
            ADDRESS_Y = ADDRESS_X + 4  # Y is typically 4 bytes after X
            
            try:
                x_val = read_memory(pid, ADDRESS_X)
                y_val = read_memory(pid, ADDRESS_Y)
                
                result_msg = (f"✓ Addresses Found!\n\n" +
                            f"X Address: 0x{ADDRESS_X:08X} (Value: {x_val})\n" +
                            f"Y Address: 0x{ADDRESS_Y:08X} (Value: {y_val})\n\n" +
                            f"These addresses have been saved and will be used automatically.")
                
                messagebox.showinfo("Success", result_msg)
                status_var.set(f"Addresses: X=0x{ADDRESS_X:08X}, Y=0x{ADDRESS_Y:08X}")
                
                # Enable main controls
                enable_main_controls()
                
            except Exception as e:
                messagebox.showerror("Verification Error", 
                    f"Found addresses but couldn't verify them: {str(e)}")

def select_address_from_candidates(candidates, coord_type):
    """Show dialog to select correct address from candidates."""
    if not candidates:
        return None
    
    if len(candidates) == 1:
        return candidates[0]
    
    # Create selection dialog
    dialog = tk.Toplevel(root)
    dialog.title(f"Select {coord_type} Coordinate Address")
    dialog.geometry("700x450")
    dialog.transient(root)
    dialog.grab_set()
    
    ttk.Label(dialog, 
             text=f"Multiple addresses found. Select the one that matches your {coord_type} coordinate:",
             wraplength=680).pack(pady=10)
    
    # Create listbox with scrollbar
    frame = ttk.Frame(dialog)
    frame.pack(fill=tk.BOTH, expand=True, padx=10, pady=10)
    
    scrollbar = ttk.Scrollbar(frame)
    scrollbar.pack(side=tk.RIGHT, fill=tk.Y)
    
    listbox = tk.Listbox(frame, yscrollcommand=scrollbar.set, 
                        font=("Courier", 10), height=15)
    listbox.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
    scrollbar.config(command=listbox.yview)
    
    # Populate with candidates
    for i, addr in enumerate(candidates):
        try:
            x_val = read_memory(pid, addr)
            y_val = read_memory(pid, addr + 4)
            listbox.insert(tk.END, 
                f"{i+1}. 0x{addr:08X} | X={x_val:>5} | Y={y_val:>5}")
        except:
            listbox.insert(tk.END, f"{i+1}. 0x{addr:08X} | Error reading")
    
    selected = [None]
    
    def on_select():
        sel = listbox.curselection()
        if sel:
            selected[0] = candidates[sel[0]]
        dialog.destroy()
    
    ttk.Button(dialog, text="Select", command=on_select).pack(pady=10)
    
    root.wait_window(dialog)
    return selected[0]

def enable_main_controls():
    """Enable main GUI controls after addresses are found."""
    for widget in control_frame.winfo_children():
        widget.config(state=tk.NORMAL)
    for widget in recorder_frame.winfo_children():
        widget.config(state=tk.NORMAL)

# === RECORDER MODE ===
def start_recording_safe():
    """Toggle safe tile recording mode."""
    global recording_flag, pid
    
    if ADDRESS_X is None or ADDRESS_Y is None:
        messagebox.showerror("Error", "Find X/Y addresses first!")
        return
    
    if pid is None:
        pid = get_pid_by_name(PROCESS_NAME)
        if pid is None:
            messagebox.showerror("Error", f"{PROCESS_NAME} not found.")
            return
    
    recording_flag = not recording_flag
    if recording_flag:
        threading.Thread(target=record_safe_tiles, daemon=True).start()
        messagebox.showinfo("Recording", "Safe-tile recording started.\nWalk your character manually.")
    else:
        messagebox.showinfo("Recording", f"Recording stopped.\n{len(recorded_safe_tiles)} tiles recorded.")

def record_safe_tiles():
    """Background thread that records safe tiles as player walks."""
    global pid
    while recording_flag:
        try:
            if pid is None:
                pid = get_pid_by_name(PROCESS_NAME)
                if pid is None:
                    time.sleep(1)
                    continue
            
            x = read_memory(pid, ADDRESS_X)
            y = read_memory(pid, ADDRESS_Y)
            recorded_safe_tiles.add((x, y))
        except Exception as e:
            print("[!] Recorder error:", e)
            pid = None
        time.sleep(0.2)

def mark_node():
    """Mark a harvest node at the tile in front of player."""
    global last_direction, pid
    
    if ADDRESS_X is None or ADDRESS_Y is None:
        messagebox.showerror("Error", "Find X/Y addresses first!")
        return
    
    try:
        if pid is None:
            pid = get_pid_by_name(PROCESS_NAME)
            if pid is None:
                messagebox.showerror("Error", f"{PROCESS_NAME} not found.")
                return
        
        x = read_memory(pid, ADDRESS_X)
        y = read_memory(pid, ADDRESS_Y)

        if last_direction == "up": 
            y -= 1
        elif last_direction == "down": 
            y += 1
        elif last_direction == "left": 
            x -= 1
        elif last_direction == "right": 
            x += 1
        else:
            messagebox.showwarning("No Direction", 
                "Move in a direction first to establish facing.\nNode will be marked at current position.")

        node_type = simpledialog.askstring("Node Type", "Enter node type (mine/tree/etc):")
        if node_type:
            recorded_nodes.append({"x": x, "y": y, "type": node_type})
            messagebox.showinfo("Node Recorded", f"Marked node at X={x}, Y={y} ({node_type})")
    except Exception as e:
        messagebox.showerror("Error", str(e))

def save_walkable_json():
    """Save recorded safe tiles and harvest nodes to JSON file."""
    if not recorded_safe_tiles and not recorded_nodes:
        messagebox.showwarning("Warning", "No data to save. Record some tiles or nodes first.")
        return
    
    data = {
        "safe_tiles": [{"X": x, "Y": y} for x, y in recorded_safe_tiles],
        "harvest_nodes": recorded_nodes
    }
    path = filedialog.asksaveasfilename(defaultextension=".json", initialfile="harvestwalkable.json")
    if path:
        try:
            with open(path, "w") as f:
                json.dump(data, f, indent=2)
            messagebox.showinfo("Saved", 
                f"Walkable JSON saved to {path}\n"
                f"Safe tiles: {len(recorded_safe_tiles)}\n"
                f"Harvest nodes: {len(recorded_nodes)}")
        except Exception as e:
            messagebox.showerror("Error", f"Failed to save: {e}")

# === GUI WALKING CONTROLS ===
def add_point():
    """Add a waypoint to the current sequence."""
    try:
        x_val = entry_x.get().strip()
        y_val = entry_y.get().strip()
        
        if x_val == "X" or y_val == "Y":
            messagebox.showerror("Invalid input", "Please enter actual coordinates.")
            return
            
        x = int(x_val)
        y = int(y_val)
        current_points.append((x, y))
        listbox_points.insert(tk.END, f"X={x}, Y={y}")
    except ValueError:
        messagebox.showerror("Invalid input", "Please enter valid integers for X and Y.")

def finish_walk():
    """Finish current sequence and set final facing direction."""
    if not current_points: 
        messagebox.showerror("Error", "No points to finish. Add some points first.")
        return
    direction = simpledialog.askstring("Input", "Enter direction (up/down/left/right):")
    if direction and direction.lower() in DIRECTION_KEYS:
        sequences.append((current_points.copy(), direction.lower()))
        current_points.clear()
        listbox_points.insert(tk.END, f"End of sequence, face {direction}")
        messagebox.showinfo("Success", f"Sequence finished with {len(sequences[-1][0])} points.")
    else:
        messagebox.showerror("Invalid", "Direction must be: up, down, left, or right")

def save_sequences():
    """Save walking sequences to JSON file."""
    if not sequences:
        messagebox.showwarning("Warning", "No sequences to save. Create some sequences first.")
        return
    
    path = filedialog.asksaveasfilename(defaultextension=".json", filetypes=[("JSON files", "*.json")])
    if path:
        try:
            with open(path, "w") as f:
                json.dump(sequences, f, indent=2)
            messagebox.showinfo("Saved", f"Sequences saved to {path}\n{len(sequences)} sequence(s) saved.")
        except Exception as e:
            messagebox.showerror("Error", f"Failed to save: {e}")

def load_sequences():
    """Load walking sequences from JSON file."""
    global sequences
    path = filedialog.askopenfilename(defaultextension=".json", filetypes=[("JSON files", "*.json")])
    if not path:
        return
    
    try:
        with open(path, "r") as f:
            data = json.load(f)
        
        sequences.clear()
        listbox_points.delete(0, tk.END)
        
        for seq, direction in data:
            sequences.append((seq, direction))
            for p in seq:
                listbox_points.insert(tk.END, f"X={p[0]}, Y={p[1]}")
            listbox_points.insert(tk.END, f"End of sequence, face {direction}")
        
        messagebox.showinfo("Loaded", f"Sequences loaded from {path}\n{len(sequences)} sequence(s) loaded.")
    except Exception as e:
        messagebox.showerror("Error", f"Failed to load: {e}")

def start_walking():
    """Start automated walking through sequences."""
    global walking_flag, walking_thread, pid
    
    if ADDRESS_X is None or ADDRESS_Y is None:
        messagebox.showerror("Error", "Find X/Y addresses first!")
        return
    
    if walking_flag:
        messagebox.showwarning("Already Running", "Walking is already in progress.")
        return
    
    if not sequences:
        messagebox.showerror("Error", "No sequences loaded. Add or load sequences first.")
        return
    
    if not SAFE_TILES:
        response = messagebox.askyesno("Warning", 
            "No safe tiles loaded. Movement may fail.\nContinue anyway?")
        if not response:
            return
    
    pid = get_pid_by_name(PROCESS_NAME)
    if pid is None:
        messagebox.showerror("Error", f"{PROCESS_NAME} not found.")
        return
    
    walking_flag = True
    walking_thread = threading.Thread(target=walking_loop, daemon=True)
    walking_thread.start()
    messagebox.showinfo("Started", "Walking sequence started.")

def stop_walking():
    """Stop automated walking."""
    global walking_flag
    if walking_flag:
        walking_flag = False
        messagebox.showinfo("Stopped", "Walking sequence stopped.")

def walking_loop():
    """Main walking automation loop."""
    global pid
    
    stuck_timer = 0
    stuck_threshold = 15
    last_position = None

    try:
        while walking_flag:
            for seq, direction in sequences:
                if not walking_flag:
                    break
                    
                for target_x, target_y in seq:
                    while walking_flag:
                        try:
                            if pid is None:
                                pid = get_pid_by_name(PROCESS_NAME)
                                if pid is None:
                                    time.sleep(1)
                                    continue
                            
                            cx = read_memory(pid, ADDRESS_X)
                            cy = read_memory(pid, ADDRESS_Y)
                            
                            root.after(0, lambda x=cx, y=cy: coord_label.config(text=f"Coordinates: X={x}, Y={y}"))

                            if (cx, cy) == (target_x, target_y):
                                if face_harvest_node(cx, cy):
                                    hold_ctrl()
                                break

                            move_to_target(cx, cy, target_x, target_y)

                            if last_position == (cx, cy):
                                stuck_timer += 1
                            else:
                                stuck_timer = 0
                            last_position = (cx, cy)

                            if stuck_timer >= stuck_threshold:
                                reroute_around_block(cx, cy)
                                stuck_timer = 0

                            time.sleep(1)
                            
                        except Exception as e:
                            print(f"[ERROR] Walking loop error: {e}")
                            pid = None
                            time.sleep(1)

                if not walking_flag:
                    break
                    
                send_key(DIRECTION_KEYS[direction])
                hold_ctrl()
                time.sleep(1)
                
    except Exception as e:
        print(f"[ERROR] Fatal walking loop error: {e}")
        root.after(0, lambda: messagebox.showerror("Error", f"Walking stopped due to error: {e}"))
    finally:
        root.after(0, lambda: coord_label.config(text="Coordinates: Stopped"))

def refresh_process():
    """Refresh process connection."""
    global pid
    pid = get_pid_by_name(PROCESS_NAME)
    if pid:
        status_var.set(f"Process found: {PROCESS_NAME} (PID: {pid})")
        messagebox.showinfo("Success", f"Connected to {PROCESS_NAME} (PID: {pid})")
    else:
        status_var.set(f"Process not found: {PROCESS_NAME}")
        messagebox.showwarning("Not Found", f"Could not find {PROCESS_NAME}.\nMake sure the game is running.")

# === GUI SETUP ===
pid = get_pid_by_name(PROCESS_NAME)
if pid:
    print(f"Connected to {PROCESS_NAME} (PID {pid})")

root = tk.Tk()
root.title("EndlessOnline Miner - SafeWalker with Auto-Address Finder")

main_frame = ttk.Frame(root, padding="10")
main_frame.grid(row=0, column=0, sticky=(tk.W, tk.E, tk.N, tk.S))

# Status section
status_frame = ttk.LabelFrame(main_frame, text="Status")
status_frame.grid(row=0, column=0, columnspan=2, pady=10, sticky=(tk.W, tk.E))
status_var = tk.StringVar(value="Ready. Click 'Find X/Y Addresses' to begin setup." if ADDRESS_X is None else f"Addresses: X=0x{ADDRESS_X:08X}, Y=0x{ADDRESS_Y:08X}")
status_label = ttk.Label(status_frame, textvariable=status_var, wraplength=450)
status_label.grid(row=0, column=0, padx=10, pady=10)

# Setup section
setup_frame = ttk.LabelFrame(main_frame, text="Setup")
setup_frame.grid(row=1, column=0, columnspan=2, pady=10, sticky=(tk.W, tk.E))
ttk.Button(setup_frame, text="Refresh Process", command=refresh_process).grid(row=0, column=0, padx=5, pady=5)
ttk.Button(setup_frame, text="Find X/Y Addresses", command=find_coordinates).grid(row=0, column=1, padx=5, pady=5)

# Current coordinates display
coord_frame = ttk.LabelFrame(main_frame, text="Current Coordinates")
coord_frame.grid(row=2, column=0, columnspan=2, pady=10, sticky=(tk.W, tk.E))
coord_label = ttk.Label(coord_frame, text="Coordinates: X=0, Y=0", font=("Helvetica", 16))
coord_label.grid(row=0, column=0, padx=10, pady=10)

# Add points section
add_frame = ttk.LabelFrame(main_frame, text="Add Points")
add_frame.grid(row=3, column=0, pady=10, sticky=(tk.W, tk.E))
entry_x = ttk.Entry(add_frame, width=10)
entry_x.grid(row=0, column=0, padx=2)
entry_x.insert(0, "X")
entry_y = ttk.Entry(add_frame, width=10)
entry_y.grid(row=0, column=1, padx=2)
entry_y.insert(0, "Y")
ttk.Button(add_frame, text="Add", command=add_point).grid(row=0, column=2, padx=2)
ttk.Button(add_frame, text="Finish", command=finish_walk).grid(row=0, column=3, padx=2)

# Sequences list
listbox_frame = ttk.LabelFrame(main_frame, text="Sequences")
listbox_frame.grid(row=4, column=0, columnspan=2, pady=10)
listbox_points = tk.Listbox(listbox_frame, height=10, width=50)
listbox_points.grid(row=0, column=0, padx=5, pady=5)

# Control buttons
control_frame = ttk.LabelFrame(main_frame, text="Controls")
control_frame.grid(row=5, column=0, columnspan=2, pady=10)
btn_save_seq = ttk.Button(control_frame, text="Save Seq", command=save_sequences)
btn_save_seq.grid(row=0, column=0, padx=5)
btn_load_seq = ttk.Button(control_frame, text="Load Seq", command=load_sequences)
btn_load_seq.grid(row=0, column=1, padx=5)
btn_start = ttk.Button(control_frame, text="Start", command=start_walking)
btn_start.grid(row=0, column=2, padx=5)
btn_stop = ttk.Button(control_frame, text="Stop", command=stop_walking)
btn_stop.grid(row=0, column=3, padx=5)

# Recorder tools
recorder_frame = ttk.LabelFrame(main_frame, text="Recorder Tools")
recorder_frame.grid(row=6, column=0, columnspan=2, pady=10, sticky=(tk.W, tk.E))
btn_record = ttk.Button(recorder_frame, text="Start/Stop Safe Recorder", command=start_recording_safe)
btn_record.grid(row=0, column=0, padx=5, pady=5)
btn_mark = ttk.Button(recorder_frame, text="Mark Node", command=mark_node)
btn_mark.grid(row=0, column=1, padx=5, pady=5)
btn_save_map = ttk.Button(recorder_frame, text="Save Walkable Map", command=save_walkable_json)
btn_save_map.grid(row=0, column=2, padx=5, pady=5)

# Disable main controls until addresses are found
if ADDRESS_X is None:
    for widget in control_frame.winfo_children():
        widget.config(state=tk.DISABLED)
    for widget in recorder_frame.winfo_children():
        widget.config(state=tk.DISABLED)

root.mainloop()