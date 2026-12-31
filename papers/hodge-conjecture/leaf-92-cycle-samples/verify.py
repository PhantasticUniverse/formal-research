"""Compile the conditional Leaf 92 implication using Lean with Mathlib v4.33.1."""

import os
from pathlib import Path
import shutil
import subprocess
import tempfile

root = Path(__file__).resolve().parent
standard = "[propext, Classical.choice, Quot.sound]"
steps = [
    ("OMAStatements/S_wp_hodge_conjecture", []),
    ("Reductions", []),
    ("Prune", ["Prune"]),
    ("Grid", ["Grid"]),
    ("Finite", ["avg_of_rank", "avg_of_factor", "exists_loss"]),
    ("Bridge", ["robust_of_cycle"]),
    ("Assemble", ["finite_obstruction_of_cycle"]),
    ("Transport", []),
    ("Variation", []),
    ("Path", ["period_move"]),
    ("Witness", ["samples_of_fine", "finite_obstruction_of_fine"]),
]

with tempfile.TemporaryDirectory() as d:
    run = Path(d)
    (run / "OMAStatements").mkdir()
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join(
        [d]
        + [os.path.abspath(p) for p in env.get("LEAN_PATH", "").split(os.pathsep) if p]
    )
    lean = shutil.which("lean")
    if not lean:
        raise RuntimeError("Lean is required")
    version = subprocess.check_output([lean, "--version"], text=True)
    if "version 4.33.1," not in version:
        raise RuntimeError(version)
    print("Lean 4.33.1")
    for stem, names in steps:
        source = stem + ".lean"
        shutil.copyfile(root / source, run / source)
        proc = subprocess.run(
            [lean, "-o", stem + ".olean", source],
            env=env,
            cwd=run,
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
        )
        expected = [
            f"'LeafBridge.{name}' depends on axioms: {standard}" for name in names
        ]
        if proc.returncode or proc.stdout.splitlines() != expected:
            raise RuntimeError(f"{source} returned {proc.returncode}\n{proc.stdout}")
        print("OK", source)
        for line in expected:
            print(line)
print("Conditional implication only. FineWitness is a hypothesis.")
