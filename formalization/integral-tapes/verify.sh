#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ $# -gt 1 || ( $# -eq 1 && $1 != --replay ) ]]; then
  printf '%s\n' 'Usage: bash verify.sh [--replay]' >&2
  exit 2
fi
lake --wfail build
if ! report=$(lake env lean -DwarningAsError=true Audit.lean); then
  printf '%s\n' "$report" >&2
  exit 1
fi
printf '%s\n' "$report"
printf '%s\n' "$report" | awk '
  NR == FNR {
    if ($1 == "#print" && $2 == "axioms") {
      if ($3 in needs) exit 1
      needs[$3] = 1
      count++
    }
    next
  }
  /depends on axioms:|does not depend on any axioms/ {
    key = substr($1, 2, length($1)-2)
    if (!(key in needs)) exit 1
    delete needs[key]
    if (/does not depend on any axioms$/) next
    if (!/depends on axioms: \[[^]]+\]$/) exit 1
    sub(/^.*depends on axioms: \[/, "")
    sub(/\]$/, "")
    n = split($0, names, ", ")
    for (i = 1; i <= n; i++)
      if (names[i] != "propext" && names[i] != "Classical.choice" && names[i] != "Quot.sound") {
        bad = 1
        print "Unexpected axiom", key, names[i]
      }
  }
  END {
    for (key in needs) { print "Missing report", key; bad = 1 }
    if (!count || bad) exit 1
    print "Checked", count, "named declarations against the permitted axiom set."
  }' Audit.lean -

if [[ ${1:-} == --replay ]]; then
  targets=()
  while read -r directive kind name; do
    if [[ $directive == '#print' && $kind == axioms ]]; then
      targets+=("$name")
    fi
  done < Audit.lean
  proof=$(mktemp .lake/tapes-export.XXXXXXXX)
  trap 'rm -f -- "$proof"' EXIT
  printf 'Exporting %s audited declarations and their dependencies.\n' "${#targets[@]}"
  lake env leanexport Tapes -- "${targets[@]}" > "$proof"
  test -s "$proof"
  for checker in leanchecker leanchecker-paranoid; do
    printf 'Running %s\n' "$checker"
    lake env "$checker" --from-export "$proof"
  done
fi
