"""Runs every check in its own process and stops at the first failure."""
import subprocess
import sys
import time
from pathlib import Path

STEPS = [("Section 2: closed non-backtracking walks", "walks.py"),
         ("Section 3: one open cycle", "one_cycle.py"),
         ("Sections 4 and 5: numbers and exponents", "constants.py"),
         ("Section 1: the values F(G) quoted for small graphs", "small_graphs.py")]

if __name__ == "__main__":
    for title, program in STEPS:
        start = time.time()
        print(title, flush=True)
        if subprocess.run([sys.executable, str(Path(__file__).parent / program)]).returncode != 0:
            sys.exit("CHECK FAILED: " + program)
        print("  (%.1f s)" % (time.time() - start), flush=True)
    print("ALL CHECKS PASSED")
