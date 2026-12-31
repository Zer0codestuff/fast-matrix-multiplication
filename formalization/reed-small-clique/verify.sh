#!/bin/sh
set -eu
cd "$(dirname "$0")"
lake build
lake env lean Audit.lean
export_file=$(mktemp .lake/reed-export.XXXXXXXX)
trap 'rm -f "$export_file"' EXIT
lake env leanexport Reed -- Reed.chromatic Reed.asymptotic Reed.optimal \
  Reed.uniform Reed.sharp Reed.conditional Reed.reverse_bound > "$export_file"
test -s "$export_file"
lake check --from-export="$export_file" --paranoid
