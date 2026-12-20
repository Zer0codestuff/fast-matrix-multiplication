#!/bin/sh
set -eu
cd "$(dirname "$0")"
( cd block-selectors; python3 -B zero_refund.py )
( cd multislice-commutants; sh REPRODUCE.sh )
