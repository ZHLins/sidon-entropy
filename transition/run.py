"""Replay the four certificates used in Appendix B with the Python standard library."""
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent

def run():
    if not __debug__:
        raise RuntimeError("Enable Python assertions.")
    for script in ("verify_lower", "verify_global", "check_witness", "check_bracket"):
        print("Checking", script, flush=True)
        subprocess.run([sys.executable, "-B", script+".py"], cwd=HERE, check=True)
    print("PASS: all four certificate computations completed.")

if __name__=="__main__":
    run()
