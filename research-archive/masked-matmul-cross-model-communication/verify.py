"""Run exact portable checks and compare the pinned receipt."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent

def run(name):
    command = [sys.executable, "-B", str(HERE / name)]
    return json.loads(subprocess.check_output(command, cwd=HERE, text=True))

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true", help="compare against replay.json")
    args = parser.parse_args()
    receipt = dict(query=run("verify_query.py"), entropy=run("verify_entropy.py"),
                   routing=run("verify_routing.py"))
    print(json.dumps(receipt, indent=2, sort_keys=True))
    if args.check:
        expected = json.loads((HERE / "replay.json").read_text())
        if expected != receipt:
            raise SystemExit("replay does not match pinned receipt")

if __name__ == "__main__":
    main()

