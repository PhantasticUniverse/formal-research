"""Run twelve baselines and deliberate negative controls on isolated source copies."""

from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
connected = "verify_connected.py"
curvature = "verify_curvature.py"
scaled = "verify_scaled.py"
strict = "verify_strict.py"
axes = "verify_axes.py"
crossed = "verify_crossed.py"
pairs = "verify_pairs.py"
coupling = "verify_coupling.py"
overlap = "verify_overlap.py"
swap = "verify_swap_arrows.py"
prym = "verify_prym.py"
e8 = "verify_e8.py"
baselines = (
    e8,
    prym,
    connected,
    curvature,
    scaled,
    strict,
    axes,
    crossed,
    pairs,
    coupling,
    overlap,
    swap,
)

# File, fault, unique replacement, expected failing assertion fragment.
faults = [
    (
        e8,
        "wrong split prime embedding",
        "SQRT_MINUS_ONE = 10",
        "SQRT_MINUS_ONE = 11",
        "assert SQRT_MINUS_ONE",
    ),
    (
        e8,
        "missing root span",
        "rankker(R)[0]",
        "rankker(R[:-1])[0]",
        "assert rankker(R",
    ),
    (
        e8,
        "wrong residue sign",
        "a[k], sign * J(a)[k]",
        "a[k], -sign * J(a)[k]",
        "assert residue",
    ),
    (
        e8,
        "lost Laurent cross term",
        "(s + q) * x[k]",
        "(s - q) * x[k]",
        "assert sum(row",
    ),
    (
        e8,
        "repeat one evaluation",
        "for u in range(9, 24)",
        "for u in [9, *range(9, 23)]",
        "assert g.rank_dense_qi",
    ),
    (
        e8,
        "drop a conormal column",
        "matrix = [relation[k : k + 4]",
        "matrix = [relation[k : k + 3]",
        "assert rankker(matrix)",
    ),
    (
        prym,
        "degenerate third marking",
        "(3, 1, 2, 0)",
        "(0, 1, 2, 3)",
        "assert len(outside)",
    ),
    (prym, "commuting padding", "(1, 2), (2, 3)", "(1, 2), (1, 3)", "assert compose"),
    (
        prym,
        "wrong normalizing twist",
        "a = (D - 8) * N // 8",
        "a = (D - 8) * N // 4",
        "assert coef",
    ),
    (
        prym,
        "ramified cyclic subgroup",
        'sigma = "1100"',
        'sigma = "1000"',
        "assert add(y, z)",
    ),
    (
        prym,
        "strict carry cutoff",
        "int(b[j]) >= 4",
        "int(b[j]) > 4",
        'assert poles["0000"]',
    ),
    (prym, "non-harmonic quotient", "Q(2, 3)", "Q(1, 3)", "assert b0 * b0"),
    (
        prym,
        "wrong polarization vector",
        "((1, 0), (0, -1))",
        "((1, 0), (0, 1))",
        "assert ((-y[0]",
    ),
    (prym, "wrong Cech velocity", "t * t - c.pop()", "t * t + c.pop()", "assert r =="),
    (
        prym,
        "lost graph correction",
        "return t - Q(sum",
        "return t + Q(sum",
        "assert derivative ==",
    ),
    (prym, "wrong inverse gluing", "forms(-4)", "forms(4)", "assert len(V) == 12"),
    (
        prym,
        "parallel second marking",
        "signs = (1, 1, -1, -1)",
        "signs = (1, 1, 1, 1)",
        "assert abs(signs",
    ),
    (prym, "real endomorphism", "power((2, 1), a)", "power((2, 0), a)", "assert z =="),
    (connected, "drop rotated copy", "[1, 1, 0, 0]", "[1, 0, 0, 0]", "assert count =="),
    (
        connected,
        "project onto occupied slot",
        "(1 - j, 3 - j)",
        "(j, 2 + j)",
        "assert g.rank_sparse_cols_qi(cols)",
    ),
    (
        connected,
        "discard second line test",
        "if projected_block(key, j):",
        "if j == 0 and projected_block(key, j):",
        "assert g.rank_sparse_cols_qi(equations)",
    ),
    (
        connected,
        "reuse product summands",
        "4 * ((i // 2) ^ (j // 2))",
        "0",
        "assert i == j",
    ),
    (
        connected,
        "reverse odd product",
        "mul(w, v)",
        "mul(v, w)",
        "assert all(not add(v, ob[h])",
    ),
    (connected, "remove polar correction", "q(-a * b)", "q(0)", "assert {k: c"),
    (
        connected,
        "drop one crossing edge",
        "for i, j in EDGES:\n        base",
        "for i, j in EDGES[1:]:\n        base",
        "assert all(not add(v, ob[h])",
    ),
    (
        curvature,
        "conjugation error",
        "g.qmul(t, g.qconj(det))",
        "g.qmul(t, det)",
        "assert top(mul(sq, weil",
    ),
    (
        curvature,
        "remove determinant cross term",
        "g.qsub(g.qmul(a, d), g.qmul(b, c))",
        "g.qmul(a, d)",
        "assert top(mul(sq, weil",
    ),
    (
        curvature,
        "relax rank floor on Y",
        "range(4, rest + 1)",
        "range(2, rest + 1)",
        "assert (c * first)",
    ),
    (
        scaled,
        "wrong single-slot correction",
        "c + 6 - m + m * m",
        "c + 5 - m + m * m",
        "assert char(rows)",
    ),
    (
        scaled,
        "disconnect a middle component",
        "(10, 0), (10, 4), (13, 2)",
        "(10, 0), (13, 2)",
        "assert len(seen)",
    ),
    (
        scaled,
        "free the common Hom twist",
        "matrix(rows[anchor])",
        "full",
        "assert hom ==",
    ),
    (
        scaled,
        "rotate return into period image",
        "plane = {(4, 13): one}",
        "plane = {(4, 15): one}",
        "assert g.rank_sparse_cols_qi(columns + [plane])",
    ),
    (
        scaled,
        "drop phase in equality space",
        "g.qneg(sign)",
        "g.qneg(one)",
        "assert not mul(mul(a, b), add(weil",
    ),
    (
        scaled,
        "lose the centred cubic",
        "x**3 / 6",
        "x**3 / 3",
        "assert mul(mul(h, exp)",
    ),
    (
        scaled,
        "omit one vertex in the edge balance",
        "add(target[1], target[3])",
        "target[1]",
        "assert add(edges[i, 1]",
    ),
    (strict, "force quadratic equality", "(16, 1)", "(36, 1)", "assert rho > 1"),
    (
        strict,
        "reverse quaternionic sign",
        "if swap and row:",
        "if not swap and row:",
        "assert part(result, 2)",
    ),
    (
        strict,
        "lose triple multiplicity",
        "6 * r**2 * big**3",
        "3 * r**2 * big**3",
        "assert part(result, 3)",
    ),
    (
        strict,
        "confuse squared moment with fourth trace",
        "2 * u - v / 12",
        "2 * u - v / 16",
        "assert squares ==",
    ),
    (
        axes,
        "flip a padding sign",
        "tuple(-int(k == i)",
        "tuple(int(k == i)",
        "assert sum(values)",
    ),
    (
        axes,
        "misplace outgoing triple",
        "if i != missing",
        "if i == missing",
        "assert (n, r)",
    ),
    (
        axes,
        "repeat an axis",
        "not mul(d, basis[axis])",
        "not mul(d, basis[0])",
        "assert not mul(d",
    ),
    (
        axes,
        "reverse horizontal cup",
        "mul(w, v)",
        "mul(v, w)",
        "assert all(not add(x, y)",
    ),
    (
        crossed,
        "change relative sign of graph packets",
        "+ tau) % 4",
        "- tau) % 4",
        "assert add(*terms)",
    ),
    (
        crossed,
        "duplicate relative antiholomorphic leg",
        "plus[0], poincare(1)",
        "plus[0], poincare(0)",
        "assert probe.get",
    ),
    (
        crossed,
        "test wrong surviving parameter",
        "columns(all_slots, PAIRS)",
        "columns(all_slots, BLOCK)",
        "assert RANK(columns(all_slots",
    ),
    (
        crossed,
        "twist along occupied coordinate",
        "ys[0]), poincare(0)",
        "ys[0]), poincare(2)",
        "assert h.get(key)",
    ),
    (
        pairs,
        "erase signed phase parity",
        "2 if a != b else 0",
        "0 if a != b else 0",
        "assert h ==",
    ),
    (
        pairs,
        "drop a cycle determinant term",
        "minors(4) + det[0] ** 2",
        "minors(4) + 0 * det[0] ** 2",
        "assert es[4] ==",
    ),
    (
        pairs,
        "swap census indices",
        "dims[0], dims[1], dims[8], dims[7]",
        "dims[1], dims[0], dims[7], dims[8]",
        "assert val == PIN",
    ),
    (
        coupling,
        "restrict joint contraction test",
        "for e in DISK for w, z",
        "for e in BLOCK for w, z",
        "assert len(rows) - rk",
    ),
    (
        coupling,
        "collapse third splitting",
        "((3, 4), (-4, 3))",
        "((5, 0), (0, 5))",
        "assert RANK(a + b)",
    ),
    (
        coupling,
        "repeat first matching",
        "results[1]]",
        "results[0]]",
        "assert RANK(columns(combined",
    ),
    (
        coupling,
        "reverse free-flow sign",
        "add(x, times(y, -1))",
        "add(x, times(y, 1))",
        "assert all(not add(b[j]",
    ),
    (
        coupling,
        "reuse the same Hessian",
        "zip(x, y)",
        "zip(x, x)",
        "assert RANK(joint)",
    ),
    (
        coupling,
        "lose quotient correction",
        "add(u, xx)",
        "add(u, yy)",
        "assert mul(add(u, yy)",
    ),
    (
        coupling,
        "suppress mixed component of period",
        "(0, 10): one",
        "(0, 10): q(0)",
        "assert all(ms)",
    ),
    (
        overlap,
        "omit swap sign",
        "2 if compensate",
        "0 if compensate",
        "assert add(*(mul(a, b)",
    ),
    (
        overlap,
        "duplicate polar kernel entry",
        "for i in [0, 1] + left",
        "for i in [0, 1] + left + [9, 8] + [n for n in W if n not in shared + left]",
        "assert RANK(test)",
    ),
    (
        overlap,
        "replace fourth test by low test",
        "high = mul(a, b)",
        "high = low",
        "assert RANK(second(high, union, new))",
    ),
    (
        overlap,
        "drop one factor correction",
        "exp(times(xa, -2))",
        "exp(times(xa, 0))",
        "assert all(",
    ),
    (
        overlap,
        "drop far endpoint",
        "for s in (0, 2)",
        "for s in (0, 0)",
        "assert RANK(stack(*endpoints))",
    ),
    (
        swap,
        "wrong phase in changed group",
        "rel = (i + j",
        "rel = (2 + i + j",
        "assert rel ==",
    ),
    (
        swap,
        "omit opposite-phase channels",
        "if a == b and s:",
        "if s:",
        "assert len(matrix)",
    ),
    (
        swap,
        "reverse row convention in full replay",
        "g.qmul(q(4), z)",
        "g.qmul(q(-4), z)",
        "assert all(Counter",
    ),
    (
        swap,
        "halve high corner term",
        "64 * WEIGHTS[side]",
        "32 * WEIGHTS[side]",
        "assert all(g.qnorm2",
    ),
    (
        swap,
        "reuse occupied copies",
        "max(loads.values()) <= n",
        "max(loads.values()) <= 1",
        "assert max(loads.values())",
    ),
    (
        swap,
        "remove changed-group equation",
        "add(mon(u, u + 4), mon(v, v + 4))",
        "add(mon(u, u + 4))",
        "assert columns([total]",
    ),
]


def main():
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        target = root / "bundles"
        target.mkdir()
        shutil.copyfile(
            here.parent / "verify_eightfold_lci.py", root / "verify_eightfold_lci.py"
        )
        for name in (
            "verify_presentation.py",
            "verify_gluing.py",
            "verify_matching.py",
            "swap_weights.json",
            *baselines,
        ):
            shutil.copyfile(here / name, target / name)

        def run(name):
            return subprocess.run(
                [sys.executable, "-BSWerror", name],
                cwd=target,
                capture_output=True,
                text=True,
                timeout=60,
            )

        for name in baselines:
            result = run(name)
            if result.returncode:
                raise RuntimeError(result.stderr)
        print("all twelve baselines passed")
        for name, description, old, new, needle in faults:
            file = target / name
            source = file.read_text(encoding="utf-8")
            if source.count(old) != 1:
                raise RuntimeError(description + " requires an updated control")
            file.write_text(source.replace(old, new), encoding="utf-8")
            result = run(name)
            file.write_text(source, encoding="utf-8")
            if (
                result.returncode != 1
                or not result.stderr.strip().endswith("AssertionError")
                or needle not in result.stderr
            ):
                raise RuntimeError(
                    description
                    + " did not fail at the expected assertion\n"
                    + result.stderr
                )
            print("detected", description)


if __name__ == "__main__":
    main()
