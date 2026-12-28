#!/bin/sh
set -eu
cd "$(dirname "$0")"
(cd full-mixed-hessian && bash replay.sh)
(cd logarithmic-mixed-jet && bash replay.sh)
