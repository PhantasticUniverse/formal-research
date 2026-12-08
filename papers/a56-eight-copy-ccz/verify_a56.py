#!/usr/bin/env python3
"""Replay the A56 certificate with exact integer and rational arithmetic."""
from fractions import Fraction
from itertools import product
from math import gcd
import os
from pathlib import Path
import re
import shlex
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
FULL = (1 << 8) - 1
E1 = 0b00001111
E2 = 0b00111001


def _require(condition, message):
    if not condition:
        raise RuntimeError(message)


def parity(value):
    return value.bit_count() % 2


def g(a, b, c, d):
    return [
        ("cx", a, d), ("cx", b, d), ("cx", c, d), ("x", d),
        ("cx", c, a), ("cx", c, b), ("h", c),
    ]


def decoder_programs():
    for a, b, c, d in ((0, 1, 2, 3), (2, 3, 0, 1)):
        yield (4, 5, 6), (
            [("cx", a, b)] + [("cx", a, j) for j in (4, 5, 6, 7)]
            + [("h", a), ("x", a), ("cx", c, d), ("h", c), ("x", d)]
            + g(4, 5, 6, 7)
        )
    yield (0, 1, 4), [
        ("cx", 0, 3), ("cx", 1, 2), ("cx", 4, 5), ("cx", 6, 7),
        ("cx", 3, 2), ("cx", 5, 7), ("cx", 3, 5), ("x", 5),
        ("h", 0), ("h", 1), ("h", 4), ("h", 6),
        ("cx", 4, 3), ("cx", 6, 3),
    ] + g(0, 1, 4, 6)


def decode(vector, gates):
    for gate, *bits in gates:
        a = 1 << bits[0]
        if gate == "h":
            # A common factor sqrt(2) per Hadamard leaves this integer.
            vector = tuple(
                vector[s ^ a] - vector[s] if s & a else vector[s] + vector[s ^ a]
                for s in range(256)
            )
        elif gate == "x":
            vector = tuple(vector[s ^ a] for s in range(256))
        else:
            _require(gate == "cx", "unknown decoder gate")
            b = 1 << bits[1]
            vector = tuple(vector[s ^ b] if s & a else vector[s] for s in range(256))
    return vector


def lowered_vector(weight, selected):
    """Twice the Z-sector leaf projector applied to the weight sum."""
    return tuple(
        int(s.bit_count() == weight) - int((s ^ FULL).bit_count() == weight)
        if selected(s) else 0
        for s in range(256)
    )


def check_ccz_spectrum():
    signs = (1, 1, 1, 1, 1, 1, 1, -1)
    walsh = [
        abs(sum(signs[s] * signs[s ^ x] * (-1)**parity(s & z) for s in range(8)))
        for x, z in product(range(8), repeat=2)
    ]
    _require(sorted(walsh) == [0] * 35 + [4] * 28 + [8], "CCZ Pauli spectrum mismatch")


def check_decoders():
    leaves = (
        lambda s: parity(s) == 0 and parity(s & E1) == 1 and parity(s & 3) == 0,
        lambda s: parity(s) == 0 and parity(s & E1) == 1 and parity(s & 3) == 1,
        lambda s: parity(s) == 0 and parity(s & E1) == 0 and parity(s & E2) == 1,
    )
    for idx, (selected, (pins, gates)) in enumerate(zip(leaves, decoder_programs()), 1):
        chi = lowered_vector(2, selected)
        _require(sum(x * x for x in chi) == 16, f"wrong capture for leaf {idx}")
        for w in range(9):
            expected = tuple(x * (int(w == 2) - int(w == 6)) for x in chi)
            _require(lowered_vector(w, selected) == expected, f"leaf {idx}, weight {w}")
        actual = decode(chi, gates)
        scale = actual[0]
        _require(scale != 0, f"vanishing decoder output at leaf {idx}")
        mask = sum(1 << b for b in pins)
        expected = tuple(
            scale * (-1 if s == mask else 1) if s & mask == s else 0
            for s in range(256)
        )
        _require(actual == expected, f"CCZ decoder failed for leaf {idx}")
    for weight in range(0, 9, 2):
        strings = tuple(s for s in range(256) if s.bit_count() == weight)
        expected = {0: 0, 2: Fraction(6, 7), 4: Fraction(24, 35), 6: Fraction(6, 7), 8: 0}
        accepted = sum(parity(s & E1) or parity(s & E2) for s in strings)
        rate = Fraction(accepted, len(strings))
        _require(rate == expected[weight], f"permutation-average weight {weight}")
        _require(Fraction(7, 6) * rate <= 1, "rescaled CSP effect exceeds identity")
    print("Zhang's three decoders and the full-space CSP effect passed.")


def norm_sq(real, imag):
    return real * real + imag * imag


def check_polynomial_identities():
    # The homogenized equations have degree at most 12 in each real coordinate.
    # Agreement on the Cartesian product of 13 distinct integers proves them.
    for a, b, c, d in product(range(13), repeat=4):
        n = norm_sq(a, b) + norm_sq(c, d)
        x, y, z = 2 * (a * c + b * d), 2 * (a * d - b * c), norm_sq(a, b) - norm_sq(c, d)
        plus = norm_sq(a * a - b * b + c * c - d * d, 2 * (a * b + c * d))
        minus = norm_sq(a * a - b * b - c * c + d * d, 2 * (a * b - c * d))
        ab = norm_sq(a, b) * norm_sq(c, d)
        f6_sq = ab * plus * minus
        _require(n * n == x * x + y * y + z * z, "Bloch sphere identity failed")
        _require(n**6 - x**6 - y**6 - z**6 == 12 * f6_sq, "m3 identity failed")
        _require(4 * ab + plus + minus == 2 * n * n, "sector sum identity failed")
    print("Homogeneous probability identities passed.")


def check_root_deficits(records):
    diagonal_count = 0
    singular_count = 0
    for values in records:
        diagonal = values[:3]
        _require(min(diagonal) >= 0, "root deficit has a negative diagonal")
        entries = [(i, j, norm_sq(*values[k:k + 2])) for i, j, k in (
            (0, 1, 3), (0, 2, 5), (1, 2, 7),
        ) if values[k] or values[k + 1]]
        _require(len(entries) <= 1, "root deficit has multiple off-diagonal pairs")
        if entries:
            (i, j, modulus_sq), = entries
            _require(min(diagonal[i], diagonal[j]) ** 2 >= modulus_sq,
                     "root deficit fails diagonal dominance")
            isolated = 3 - i - j
            singular_count += diagonal[isolated] == 0 or diagonal[i] * diagonal[j] == modulus_sq
        else:
            diagonal_count += 1
            singular_count += 0 in diagonal
    common_factor = gcd(*(entry for values in records for entry in values))
    _require((diagonal_count, singular_count, common_factor) == (37, 7, 2048),
             "root deficit structural counts changed")
    print("Root deficits: 37 diagonal, 156 with one off-diagonal pair, 7 singular, GCD 2048.")


def lean_rows():
    source = (HERE / "A56Certificate.lean").read_text(encoding="utf-8")
    _, marker, tail = source.partition("-- BEGIN ROOT DEFICITS")
    _require(bool(marker), "missing Lean certificate start")
    block, marker, _ = tail.partition("-- END ROOT DEFICITS")
    _require(bool(marker), "missing Lean certificate end")
    return [tuple(map(int, row.split(", "))) for row in re.findall(r"⟨([^⟩]+)⟩", block)]


def replay():
    cxx = shlex.split(os.environ.get("CXX", "c++"))
    _require(bool(cxx), "CXX is empty")
    with tempfile.TemporaryDirectory(prefix="a56-") as folder:
        executable = Path(folder) / "certificate"
        subprocess.run(cxx + [
            "-std=c++20", "-O3", "-Wall", "-Wextra", "-Wpedantic",
            str(HERE / "certificate.cpp"), "-o", str(executable),
        ], check=True)
        output = subprocess.run([str(executable)], check=True, capture_output=True, text=True).stdout
    body, start, trailer = output.partition("LEAN_ROOT_DEFICITS_BEGIN\n")
    table, end, rest = trailer.partition("LEAN_ROOT_DEFICITS_END\n")
    _require(bool(start and end) and not rest, "invalid certificate output framing")
    records = [tuple(map(int, row.split())) for row in table.splitlines()]
    _require(len(records) == 193 and records == sorted(set(records)), "root deficit count or order")
    _require(table == (HERE / "root-deficits.txt").read_text(encoding="ascii"),
             "archived root deficits differ from the replay")
    _require(records == lean_rows(), "Lean matrices differ from the generated root deficits")
    print(body, end="")
    check_root_deficits(records)
    print("All 193 root deficits match the archive and Lean and pass exact diagonal dominance.")


if __name__ == "__main__":
    check_ccz_spectrum()
    check_decoders()
    check_polynomial_identities()
    replay()
