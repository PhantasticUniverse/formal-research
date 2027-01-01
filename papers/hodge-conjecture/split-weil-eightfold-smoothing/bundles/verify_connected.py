"""Connected four-corner tests. Exact exterior coordinates from verify_matching."""

from itertools import product

from verify_gluing import LINES, slot
from verify_matching import (
    R,
    X,
    Y,
    add,
    characters,
    coefs,
    deriv,
    g,
    line,
    mul,
    one,
    put,
    q,
    scale,
    synthesize,
    theta,
    units,
    weil,
)

if not __debug__:
    raise RuntimeError("Enable assertions")

PHASES = range(4)
EDGES = list(product((0, 2), (1, 3)))
MIXED = [(i, Y + j) for i, j in product(PHASES, repeat=2) if i // 2 != j // 2]
HALF = g.qi_norm(1, 0, 2)
NEG = q(-1)


def variation(form, period):
    return add(*(scale(deriv(form, e), v) for e, v in period.items()))


def flatten(form):
    """Kunneth rank for the X,Y separation, not total exterior degree."""
    columns = {}
    for word, v in form.items():
        x = tuple(i for i in word if i < Y)
        y = tuple(i for i in word if i >= Y)
        put(columns.setdefault(y, {}), x, v)
    return g.rank_sparse_cols_qi(list(columns.values()))


def divisor(vector):
    return {
        (i, 4 + j): g.qmul(u, g.qconj(v))
        for i, u in vector.items()
        for j, v in vector.items()
        if u != g.Q0 and v != g.Q0
    }


def first_lines(k):
    """All eighty X line divisors, including repetitions."""
    result = []
    for word in LINES:
        d = {}
        for j in range(2):
            (a, b), power = slot(word, j, k)
            d = add(d, scale(divisor({j: q(*a), j + 2: q(*b)}), q(power)))
        result.append(d)
    c = coefs[X][k % 2]
    for i in PHASES:
        result.extend(
            [divisor({i: one}) if c > 0 else scale(divisor({i: one}), NEG)] * abs(c)
        )
    for a, b, t in product(range(2), range(2, 4), units):
        d = divisor({a: one, b: t})
        assert d == line(X, a, b, t)
        result.extend([d, scale(d, NEG)])
    result.extend([{} for _ in range(R - len(result))])
    assert len(result) == R and add(*result) == scale(theta(X), q(c))
    square = add(*(mul(h, h) for h in result))
    assert square == scale(weil(X, k), q(2))
    return result


def projected_block(word, slot_id):
    # Only one X anti-leg (on the other slot), one Y anti-leg.
    return len(word) == 2 and word[0] in (5 - slot_id, 7 - slot_id) and word[1] >= 12


def line_test():
    data = [first_lines(k) for k in PHASES]
    equations = [{} for _ in MIXED]
    for j in range(2):
        d = scale(divisor({j: one, j + 2: one}), q(-3))
        count = [row.count(d) for row in data]
        assert count == ([1, 1, 0, 0] if j == 0 else [1, 1, 1, 1])
        # For a return component x in H^1(O_X), (d'-d) wedge x must be zero.
        # Stack two coordinate projections to check that each vanishes on the kernel.
        ranks = [0] * 5
        for row in data:
            for h in row:
                delta = add(h, scale(d, NEG))
                if not delta:
                    continue
                cols = [mul(delta, {(4 + i,): one}) for i in PHASES]
                rk = g.rank_sparse_cols_qi(cols)
                ranks[rk] += 1
                for i in (1 - j, 3 - j):
                    cols[i][(99, i)] = one
                assert g.rank_sparse_cols_qi(cols) == rk
        weight = sum(n * coefs[Y][k % 2] for k, n in enumerate(count))
        assert weight == (4, 8)[j]
        block = add(scale(d, q(sum(count) * R)), scale(theta(Y), q(weight)))
        for col, e in zip(equations, MIXED):
            for key, v in deriv(block, e).items():
                if projected_block(key, j):
                    put(col, (j,) + key, v)
        assert ranks[3:] == ([72, 246] if j == 0 else [72, 244])
        print(
            "slot",
            j,
            "copies",
            sum(count),
            "Y weight",
            weight,
            "wedge ranks 3,4",
            ranks[3:],
        )
    assert g.rank_sparse_cols_qi(equations) == 8
    assert all(len(c) == 1 for c in equations)
    print("unrestricted line-return obstruction rank 8 of 8")


def channels(tau, k, period):
    terms = {}
    # Keep determinant and the unshifted X,Y first Atiyah moments.
    delta = variation(theta(X), period)
    a, b = coefs[X][k % 2], coefs[Y][k % 2]
    terms[0] = scale(delta, q(R * (a - b)))
    terms[1] = add(
        scale(variation(weil(X, k), period), q(R)),
        scale(mul(theta(X), delta), q(-a * b)),
    )
    terms[2] = add(
        scale(variation(weil(Y, tau - k), period), q(R)),
        scale(mul(theta(Y), delta), q(a * b)),
    )
    return terms


def normalized(terms, k):
    return [terms[0]] + [
        add(terms[h], scale(mul(theta(s), terms[0]), g.qi_norm(-coefs[s][k % 2], 0, R)))
        for h, s in [(1, X), (2, Y)]
    ]


def row_packets(matrix):
    out = {}
    for (i, j), v in matrix.items():
        assert 4 <= i < 8 and 12 <= j < 16
        put(out.setdefault(i, {}), (j,), v)
    return out


def forward_rows(target, s, polar):
    """Synthesize a Weil derivative plus theta times a mixed matrix."""
    packets = synthesize(add(target, scale(mul(theta(s), polar), NEG)), s)
    for a, b in ((0, 2), (1, 3)):
        for t in units:
            for i, row in row_packets(polar).items():
                key = (a, b, t, i)
                packets[key] = add(packets.get(key, {}), scale(row, g.qi_norm(1, 0, 4)))
    return packets


def arrows(tau, period):
    # Each edge has a separate set of shared product lines at both endpoints.
    # A label is (X line, Y line). An integer denotes a trivial copy.
    # A tuple (a,b,t) denotes the positive quotient line. Adjacent edges
    # have different palettes of four trivial copies, via a 2-edge-colouring.
    ob = [channels(tau, k, period) for k in PHASES]
    d = variation(theta(X), period)
    arrows = {}
    for i, j in EDGES:
        base = 4 * ((i // 2) ^ (j // 2))
        flow = [
            scale(
                add(
                    ob[i][h], scale(ob[j][h], NEG), scale(add(ob[1][h], ob[3][h]), HALF)
                ),
                HALF,
            )
            for h in range(3)
        ]
        vertical = {}
        for h, s, coeff in ((1, X, -3), (2, Y, 3)):
            packets = forward_rows(flow[h], s, scale(d, q(coeff)))
            for (a, b, t, row_id), beta in packets.items():
                index = base + row_id - 4
                key = ((a, b, t), index) if s == X else (index, (a, b, t))
                assert key not in vertical
                if beta:
                    vertical[key] = (row_id, beta)
        for row_id, beta in row_packets(flow[0]).items():
            vertical[base + row_id - 4, base] = (row_id, beta)
        for label, (row_id, beta) in vertical.items():
            for v, s in zip(label, (X, Y)):
                if isinstance(v, int):
                    assert 0 <= v < min(R - 48 - 4 * abs(c) for c in coefs[s])
            assert (j, i, label) not in arrows
            arrows[j, i, label] = beta
            arrows[i, j, label] = {(row_id,): one}
    return arrows


def product_square(data):
    source = {}
    for (i, j, label), val in data.items():
        source.setdefault((i, label), []).append((j, val))
    out = {}
    for (i, j, label), v in data.items():
        for k, w in source.get((j, label), []):
            key = i, k, label
            out[key] = add(out.get(key, {}), mul(w, v))
    return {key: value for key, value in out.items() if value}


def direction_rank(data, i, j):
    # Matrix of coefficients in matrix-unit bases on the two factors.
    cols = {}
    for (a, b, (x, y)), v in data.items():
        if (a, b) != (i, j):
            continue
        for (u,), c in v.items():
            row = (str(x), u if u < Y else -1)
            col = (str(y), u if u >= Y else -1)
            put(cols.setdefault(col, {}), row, c)
    return g.rank_sparse_cols_qi(list(cols.values()))


def control(tau, period):
    data = arrows(tau, period)
    square = product_square(data)
    traces = [[{}, {}, {}] for _ in PHASES]
    for (i, j, (x, y)), v in square.items():
        assert i == j and all(4 <= a < 8 and 12 <= b < 16 for a, b in v)
        traces[i][0] = add(traces[i][0], v)
        for h, s, key in ((1, X, x), (2, Y, y)):
            if not isinstance(key, int):
                traces[i][h] = add(traces[i][h], mul(line(s, *key), v))
    for k in PHASES:
        ob = channels(tau, k, period)
        assert all(not add(v, ob[h]) for h, v in enumerate(traces[k]))
        assert all(
            not add(v, w) for v, w in zip(normalized(traces[k], k), normalized(ob, k))
        )
    ranks = [(direction_rank(data, j, i), direction_rank(data, i, j)) for i, j in EDGES]
    assert all(a * b > 0 for a, b in ranks)
    return ranks


def check(tau, cs, period, d):
    moments = [variation(c, period) for c in cs]
    assert not add(*moments)
    assert flatten(variation(theta(X), period)) == d
    for i, v in enumerate(moments):
        assert flatten(v) == 2 * d
        assert {k: c for k, c in v.items() if len(k) <= 4} == add(
            *channels(tau, i, period).values()
        )
    for i, j in EDGES:
        assert flatten(add(moments[i], moments[j])) == 4 * d
    ranks = control(tau, period)
    expected = {1: (3, 3), 2: (5, 6), 4: (9, 6)}
    assert ranks == [expected[d]] * 4
    return ranks[0]


def report(tau, cs, periods, d):
    values = [check(tau, cs, period, d) for period in periods]
    assert len(set(values)) == 1
    print(
        "shift",
        tau,
        "period rank",
        d,
        "corner/cut ranks",
        2 * d,
        4 * d,
        "inputs",
        len(values),
        "vertical,horizontal per edge",
        values[0],
    )


if __name__ == "__main__":
    line_test()
    for tau in (0, 1):
        cs = characters(tau)
        report(tau, cs, [{edge: one} for edge in MIXED], 1)
        report(tau, cs, [{MIXED[0]: one, MIXED[4]: g.QI}], 2)
        report(tau, cs, [{e: q(i + 1, i * i - 3) for i, e in enumerate(MIXED)}], 4)
