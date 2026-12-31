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
    ("surface/period/verify.py", "logs/paired.log", "--release", "."),
    ("surface/period/verify.py", "surface/period/periods.csv", "--csv"),
    ("surface/geometry/verify_trace.py", "logs/trace.log"),
    ("surface/geometry/evaluate_trace.py", "logs/evaluate.log"),
    ("surface/sparse/check_sparse.py", "logs/sparse.log"),
    ("surface/sparse/check_valuation.py", "logs/valuation.log"),
    ("surface/lead/verify_quadratic.py", "logs/quadratic.log"),
    ("surface/lead/check_bound.py", "logs/bound.log", "341"),
    ("surface/period/check_extra.py", "logs/extra.log"),
    ("surface/lead/divisors.py", "logs/divisors.log"),
    ("surface/lead/tbi_transfer.py", "logs/tbi-transfer.log"),
    ("surface/lead/plane_maps.py", "logs/plane_maps.log"),
    ("ruled/geometry/check_alpha.py", "logs/check_alpha.log"),
    ("ruled/geometry/check_cubic.py", "logs/check_cubic.log"),
    ("ruled/lead/check_support.py", "logs/check_support.log"),
    ("ruled/lead/simultaneous.py", "logs/simultaneous.log"),
    ("ruled/lead/verify_source.py", "logs/verify_source.log"),
    ("ruled/period/check_fourier.py", "logs/check_fourier.log"),
    ("ruled/sparse/check_triples.py", "logs/check_triples.log"),
    ("join/period/check_join.py", "logs/check_join.log"),
    ("join/period/check_join.py", "join/period/gram.csv", "--csv"),
    ("join/topology/check_angles.py", "logs/check_angles.log"),
    ("join/profile/profile_witness.py", "logs/profile_witness.log"),
    ("join/profile/profile_witness.py", "join/profile/witness.csv", "--csv"),
    ("join/check_transfers.py", "logs/marked_transfers.log"),
    ("join/check_section.py", "logs/section.log"),
    ("join/check_section.py", "join/tensor.csv", "--csv"),
    ("pencil/cylinder/check_cylinder.py", "logs/check_cylinder.log"),
    ("pencil/first/check_pencils.py", "logs/check_pencils.log"),
    ("pencil/lines/check_lines.py", "logs/check_lines.log"),
    ("pencil/lines/check_monodromy.py", "logs/check_monodromy.log"),
    ("pencil/check_forms.py", "pencil/forms.csv"),
    ("mixed/check_integral.py", "logs/check_integral.log"),
    ("centres/check_curves.py", "centres/checks.txt"),
    ("centres/check_scalar.py", "centres/scalar.txt"),
    ("centres/curve_jets.py", "centres/curve_jets.txt"),
    ("centres/differential.py", "centres/differential.txt"),
    ("readout/mixed_probe.py", "readout/standalone.log"),
    ("readout/normalize.py", "readout/normalize.log"),
    ("readout/check_theta.py", "readout/theta.log"),
    ("readout/bound.py", "readout/bound.txt"),
    ("centres/points.py", "centres/points.txt"),
    ("readout/solve.py", "readout/solve.txt"),
    ("readout/phase.py", "readout/phase.txt"),
    ("centres/secants.py", "centres/secants.txt"),
    ("marked/scale.py", "marked/scale.log"),
    ("marked/audit_scale.py", "marked/audit_scale.txt", ".", "marked/scale.log"),
    ("marked/radicals.py", "marked/h.csv"),
    ("marked/cartier.py", "marked/local.log"),
    ("marked/gamma5.py", "marked/gamma5.log", "marked/h.csv", "marked/local.log"),
    ("marked/control.py", "marked/control.txt"),
    ("marked/transfer.py", "marked/transfer.txt"),
    ("marked/census.py", "marked/census.log"),
    ("marked/cm_types.py", "marked/cm_types.csv"),
    ("marked/sheets.py", "marked/sheets.txt"),
    ("marked/bridge.py", "marked/bridge.txt", "--root", "."),
    ("centres/sweep.py", "centres/sweep.txt"),
    ("centres/local_count.py", "centres/local_count.txt"),
    ("detector/check_locus.py", "detector/locus.txt"),
    ("detector/check_pair.py", "detector/pair.txt"),
    ("detector/point.py", "detector/point.log"),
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
