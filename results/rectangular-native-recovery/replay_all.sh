#!/bin/sh
set -e
cd "$(dirname "$0")"
P=$PYTHON
test -n "$P" || P=python3
t=$(mktemp)
trap 'rm -f "$t"' EXIT HUP INT TERM
run() {
    "$P" -B "$1" > "$t"
    cmp "$t" "$2"
    printf 'Exact replay: %s\n' "$2"
}
run hidden_rectangular_widths_replay.py hidden-rectangular-widths-replay.log
run rectangular_spectral_replay.py rectangular-spectral-replay-v2.log
run rectangular_junction_replay.py rectangular-junction-replay.log
run rectangular_hidden_order_replay.py rectangular-hidden-order-replay.log
run field_size_threshold_replay.py field-size-threshold-replay.log
