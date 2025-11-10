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

PROCESS_NAME = "Endless.exe"
ADDRESS_X = 0x04AA5738
ADDRESS_Y = 0x04AA573C

DIRECTION_KEYS = {
    "up": win32con.VK_NUMPAD8,
    "down": win32con.VK_NUMPAD2,
    "left": win32con.VK_NUMPAD4,
    "right": win32con.VK_NUMPAD6
}

class PROCESSENTRY32(ctypes.Structure):
    _fields_ = [("dwSize", ctypes.c_ulong),
                ("cntUsage", ctypes.c_ulong),
                ("th32ProcessID", ctypes.c_ulong),
                ("th32DefaultHeapID", ctypes.c_void_p),
                ("th32ModuleID", ctypes.c_ulong),
                ("cntThreads", ctypes.c_ulong),
                ("th32ParentProcessID", ctypes.c_ulong),
                ("pcPriClassBase", ctypes.c_ulong),
                ("dwFlags", ctypes.c_ulong),
                ("szExeFile", ctypes.c_char * 260)]

def get_pid_by_name(process_name):
    for proc in psutil.process_iter(['pid', 'name']):
        if proc.info['name'] == process_name:
            return proc.info['pid']
    return None

def read_memory(pid, address):
    process = ctypes.windll.kernel32.OpenProcess(0x10, False, pid)
    data = ctypes.c_long()
    bytesRead = ctypes.c_ulong()
    if not ctypes.windll.kernel32.ReadProcessMemory(process, address, ctypes.byref(data), ctypes.sizeof(data), ctypes.byref(bytesRead)):
        raise ctypes.WinError()
    ctypes.windll.kernel32.CloseHandle(process)
    return data.value

def update_coordinates():
    try:
        x = read_memory(pid, ADDRESS_X)
        y = read_memory(pid, ADDRESS_Y)
        coord_label.config(text=f"Coordinates: X={x}, Y={y}")
    except Exception as e:
        coord_label.config(text=f"Error: {e}")
    root.after(100, update_coordinates)  # Update every second

def move_to_target(current_x, current_y, target_x, target_y):
    if current_x < target_x:
        send_key(win32con.VK_NUMPAD6)  # Right arrow key on numpad
    elif current_x > target_x:
        send_key(win32con.VK_NUMPAD4)  # Left arrow key on numpad
    
    if current_y < target_y:
        send_key(win32con.VK_NUMPAD2)  # Down arrow key on numpad
    elif current_y > target_y:
        send_key(win32con.VK_NUMPAD8)  # Up arrow key on numpad

def send_key(key):
    win32api.keybd_event(key, 0, 0, 0)
    time.sleep(0.5)  # Hold the key for half a second
    win32api.keybd_event(key, 0, win32con.KEYEVENTF_KEYUP, 0)
    time.sleep(0.125)

def hold_ctrl():
    win32api.keybd_event(win32con.VK_CONTROL, 0, 0, 0)
    time.sleep(7)  # Hold CTRL for 7 seconds
    win32api.keybd_event(win32con.VK_CONTROL, 0, win32con.KEYEVENTF_KEYUP, 0)

def add_point():
    try:
        x = int(entry_x.get())
        y = int(entry_y.get())
        current_points.append((x, y))
        listbox_points.insert(tk.END, f"X={x}, Y={y}")
    except ValueError:
        messagebox.showerror("Invalid input", "Please enter valid integers for X and Y coordinates.")

def finish_walk():
    if current_points:
        direction = simpledialog.askstring("Input", "Enter direction to face at the end (up, down, left, right):")
        if direction in DIRECTION_KEYS:
            sequences.append((current_points.copy(), direction))
            current_points.clear()
            listbox_points.insert(tk.END, f"End of sequence, face {direction}")
        else:
            messagebox.showerror("Invalid input", "Please enter a valid direction (up, down, left, right).")
    else:
        messagebox.showerror("Error", "No points to finish.")

def save_sequences():
    file_path = filedialog.asksaveasfilename(defaultextension=".json", filetypes=[("JSON files", "*.json")])
    if file_path:
        with open(file_path, 'w') as file:
            json.dump(sequences, file)
        messagebox.showinfo("Success", "Sequences saved successfully.")

def load_sequences():
    file_path = filedialog.askopenfilename(defaultextension=".json", filetypes=[("JSON files", "*.json")])
    if file_path:
        with open(file_path, 'r') as file:
            loaded_sequences = json.load(file)
        sequences.clear()
        listbox_points.delete(0, tk.END)
        for sequence, direction in loaded_sequences:
            sequences.append((sequence, direction))
            for point in sequence:
                listbox_points.insert(tk.END, f"X={point[0]}, Y={point[1]}")
            listbox_points.insert(tk.END, f"End of sequence, face {direction}")
        messagebox.showinfo("Success", "Sequences loaded successfully.")

def start_walking():
    global walking_flag, walking_thread
    walking_flag = True
    walking_thread = threading.Thread(target=walking_loop)
    walking_thread.start()

def walking_loop():
    pid = get_pid_by_name(PROCESS_NAME)
    if pid is None:
        messagebox.showerror("Error", f"Process {PROCESS_NAME} not found.")
        return
    
    stuck_threshold = 2  # Time in seconds to detect if stuck
    timeout_threshold = 10  # Time in seconds to skip a coordinate if not reached
    visited_positions = set()
    
    while walking_flag:
        for sequence, direction in sequences:
            coordinate_skipped = False
            for target_x, target_y in sequence:
                stuck_start_time = None
                timeout_start_time = time.time()
                last_x, last_y = None, None
                original_direction = None

                while True:
                    if not walking_flag:
                        return
                    current_x = read_memory(pid, ADDRESS_X)
                    current_y = read_memory(pid, ADDRESS_Y)
                    
                    if current_x == target_x and current_y == target_y:
                        break

                    if time.time() - timeout_start_time > timeout_threshold and abs(current_x - target_x) <= 1 and abs(current_y - target_y) <= 1:
                        coordinate_skipped = True
                        break  # Skip to the next coordinate if timeout is reached and within 1 square

                    if last_x == current_x and last_y == current_y:
                        if stuck_start_time is None:
                            stuck_start_time = time.time()
                        elif time.time() - stuck_start_time > stuck_threshold:
                            # If stuck, hold the current direction key for 6 seconds
                            hold_current_direction_for_6_seconds(original_direction)
                            stuck_start_time = None
                            if not try_alternate_path(current_x, current_y, target_x, target_y, visited_positions):
                                send_key(DIRECTION_KEYS[direction])
                    else:
                        stuck_start_time = None
                    
                    last_x, last_y = current_x, current_y
                    original_direction = determine_direction(current_x, current_y, target_x, target_y)
                    move_to_target(current_x, current_y, target_x, target_y)
                    visited_positions.add((current_x, current_y))

            time.sleep(1)  # Wait 1 second before pressing the finish walk key
            if not coordinate_skipped:
                send_key(DIRECTION_KEYS[direction])
                hold_ctrl()  # Call hold_ctrl() here after the entire sequence is done

def determine_direction(current_x, current_y, target_x, target_y):
    if current_x < target_x:
        return "right"
    elif current_x > target_x:
        return "left"
    if current_y < target_y:
        return "down"
    elif current_y > target_y:
        return "up"
    return None

def hold_current_direction_for_6_seconds(direction):
    if direction:
        key = DIRECTION_KEYS[direction]
        win32api.keybd_event(key, 0, 0, 0)
        time.sleep(6)  # Hold the key for 6 seconds
        win32api.keybd_event(key, 0, win32con.KEYEVENTF_KEYUP, 0)

def try_alternate_path(current_x, current_y, target_x, target_y, visited_positions):
    alternate_directions = {
        "up": ["left", "right"],
        "down": ["left", "right"],
        "left": ["up", "down"],
        "right": ["up", "down"]
    }
    
    original_direction = determine_direction(current_x, current_y, target_x, target_y)
    
    if original_direction:
        alt_directions = alternate_directions[original_direction]
        random.shuffle(alt_directions)  # Randomize the directions
        for alt_direction in alt_directions:
            if try_direction_for_duration(alt_direction, current_x, current_y, 2, visited_positions):
                return True
        send_key(DIRECTION_KEYS[original_direction])
    return False

def try_direction_for_duration(direction, start_x, start_y, duration, visited_positions):
    send_key(DIRECTION_KEYS[direction])
    start_time = time.time()
    while time.time() - start_time < duration:
        current_x = read_memory(pid, ADDRESS_X)
        current_y = read_memory(pid, ADDRESS_Y)
        if (current_x, current_y) not in visited_positions:
            visited_positions.add((current_x, current_y))
            return True
    return False

def stop_walking():
    global walking_flag
    walking_flag = False
    if walking_thread and walking_thread.is_alive():
        walking_thread.join()

pid = get_pid_by_name(PROCESS_NAME)
if pid is None:
    print(f"Process {PROCESS_NAME} not found.")
    exit(1)

root = tk.Tk()
root.title("EndlessOnline Basic Bae - Fox")

main_frame = ttk.Frame(root, padding="10")
main_frame.grid(row=0, column=0, sticky=(tk.W, tk.E, tk.N, tk.S))

# Coordinate Display
coord_frame = ttk.LabelFrame(main_frame, text="Current Coordinates")
coord_frame.grid(row=0, column=0, columnspan=2, padx=10, pady=10, sticky=(tk.W, tk.E))
coord_label = ttk.Label(coord_frame, text="Coordinates: X=0, Y=0", font=("Helvetica", 16))
coord_label.grid(row=0, column=0, padx=10, pady=10)

# Add Points
add_frame = ttk.LabelFrame(main_frame, text="Add Point")
add_frame.grid(row=1, column=0, padx=10, pady=10, sticky=(tk.W, tk.E))
entry_x = ttk.Entry(add_frame, width=10)
entry_x.grid(row=0, column=0, padx=5, pady=5)
entry_x.insert(0, "X")

entry_y = ttk.Entry(add_frame, width=10)
entry_y.grid(row=0, column=1, padx=5, pady=5)
entry_y.insert(0, "Y")

button_add = ttk.Button(add_frame, text="Add Point", command=add_point)
button_add.grid(row=0, column=2, padx=5, pady=5)

button_finish = ttk.Button(add_frame, text="Finish Walk", command=finish_walk)
button_finish.grid(row=0, column=3, padx=5, pady=5)

# Points Listbox
listbox_frame = ttk.LabelFrame(main_frame, text="Points and Sequences")
listbox_frame.grid(row=2, column=0, columnspan=2, padx=10, pady=10, sticky=(tk.W, tk.E, tk.N))
listbox_points = tk.Listbox(listbox_frame, height=10, width=50)
listbox_points.grid(row=0, column=0, padx=5, pady=5)

# Control Buttons
control_frame = ttk.LabelFrame(main_frame, text="Controls")
control_frame.grid(row=3, column=0, columnspan=2, padx=10, pady=10, sticky=(tk.W, tk.E))
button_save = ttk.Button(control_frame, text="Save Sequences", command=save_sequences)
button_save.grid(row=0, column=0, padx=5, pady=5)

button_load = ttk.Button(control_frame, text="Load Sequences", command=load_sequences)
button_load.grid(row=0, column=1, padx=5, pady=5)

button_start = ttk.Button(control_frame, text="Start Walking", command=start_walking)
button_start.grid(row=0, column=2, padx=5, pady=5)

button_stop = ttk.Button(control_frame, text="Stop Walking", command=stop_walking)
button_stop.grid(row=0, column=3, padx=5, pady=5)

current_points = []
sequences = []

walking_flag = False
walking_thread = None

update_coordinates()

root.mainloop()
