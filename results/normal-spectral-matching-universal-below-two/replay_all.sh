#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
for d in positive-disk-localization signed-angular-control; do
    echo "$d"
    bash "$d/replay.sh"
done
