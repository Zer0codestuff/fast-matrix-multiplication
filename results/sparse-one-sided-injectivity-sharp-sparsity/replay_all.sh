#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -c SHA256SUMS
bash general-overlap/replay.sh
bash iid-sparsestack/replay.sh
