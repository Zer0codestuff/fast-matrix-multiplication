#!/usr/bin/env bash
set -euo pipefail
python3 -I -B verify_nikolski.py
python3 -I -B verify_continuous.py
