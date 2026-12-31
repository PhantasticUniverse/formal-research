"""Reproduce every finite certificate. Run from any directory with python3 -IB."""
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parent
checks = [
    ("carrier_review/reconstruct.py", "logs/reconstruct.local"),
    ("carrier_review/maps.py", "logs/maps.local"),
    ("carrier_review/orbit.py", "logs/orbit.local"),
    ("check_maps.py", "logs/independent-maps.log"),
    ("check_lifts.py", "logs/short-lifts.log"),
    ("check_profiles.py", "logs/profile-audit.log"),
    ("check_quintic.py", "quintic-sectors.csv"),
    ("audit/geometry/verify_carrier.py", "logs/verify_carrier.log"),
    ("audit/transfer/verify_transfer.py", "logs/verify_transfer.log"),
    ("audit/transfer/verify_binomials.py", "logs/verify_binomials.log"),
    ("audit/period/check_periods.py", "logs/check_periods.log"),
    ("audit/period/check_periods.py", "audit/period/radicals.csv", "--csv"),
    ("audit/period/check_field.py", "logs/check_field.log"),
    ("explicit_aux.py", "logs/auxiliary.log"),
    ("field_check.py", "logs/field.log"),
    ("check_twist.py", "logs/twist.log"),
    ("check_twist.py", "twists.csv", "--csv"),
    ("check_index.py", "logs/index.log"),
    ("moments.py", "logs/moments.log"),
]


def main():
    for record in (root / "SHA256SUMS").read_text().splitlines():
        digest, name = record.split("  ", 1)
        if sha256((root / name).read_bytes()).hexdigest() != digest:
            raise RuntimeError(f"Hash mismatch for {name}")
    print("OK SHA256SUMS")
    for src, expected, *args in checks:
        actual = subprocess.check_output([sys.executable, "-IB", str(root / src), *args], cwd=root)
        if actual != (root / expected).read_bytes():
            raise RuntimeError(f"{src} disagrees with {expected}")
        print("OK", src, *args)
    print(len(checks), "outputs reproduced byte for byte.")


if __name__ == "__main__":
    main()
