#!/bin/sh
set -eu
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 OMP_NUM_THREADS=1
for part in blocks crossing escape boundary hybrid slices cubic nonlinear theta finite
do
    echo "Checking $part"
    python3 -B "verify_$part.py"
done
echo "All theta jet checks passed."
