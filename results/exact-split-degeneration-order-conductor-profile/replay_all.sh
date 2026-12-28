#!/bin/sh
set -eu
cd "$(dirname "$0")"
(cd characteristic-zero-order && bash replay.sh)
(cd conductor-and-finite-fields && bash replay.sh)
