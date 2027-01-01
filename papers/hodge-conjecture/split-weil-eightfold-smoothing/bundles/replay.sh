#!/bin/sh
set -eu
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
python3 -B verify_presentation.py
python3 -B verify_periods.py
python3 -B verify_gluing.py
python3 -B verify_yoneda.py
python3 -B verify_moving.py
python3 -B verify_matching.py
python3 -B verify_connected.py
python3 -B verify_curvature.py
python3 -B verify_scaled.py
python3 -B verify_strict.py
python3 -B verify_axes.py
python3 -B verify_crossed.py
python3 -B verify_pairs.py
python3 -B verify_coupling.py
python3 -B verify_overlap.py
python3 -B verify_swap_arrows.py
python3 -B verify_prym.py
python3 -B verify_e8.py
