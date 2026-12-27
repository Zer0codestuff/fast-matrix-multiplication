#!/usr/bin/env bash
set -euo pipefail
python3 -I -B verify.py
python3 -I -B check_improvements.py
