# Two ways to check the geometric witness

Xavier Butler · 31 December 2026 · AI-assisted research notes

**Direct test.** For the Fermat fourfold of degree 114 we give an [eight-level intersection test](SHEETS.md). A nonzero count on an integral four-cycle carried by a proper algebraic subset would detect the exceptional packet. The 36 rotated tests recover the full normalized projection with an integral inverse. The positive calibration comes from a topological cycle with Zariski dense support. The [supported construction](../detector/README.md) gives a positive reading on the third packet under the cylinder, join and auxiliary comparisons. An independent transverse count is open.

**Construction through the two curves.** The [cylinder calculation](SCALES.md) gives all 18 constants of the [marked Abel system](../readout/ABEL.md) up to one common sign under the stated comparisons. [Pham conversion](PHAM_H.md) gives an independent calculation. For each row of [h.csv](h.csv) divide column four times $\sqrt3$ by the radical $H$ encoded in the remaining columns. The [Cartier test](CARTIER.md) confirms 14 independent necessary relations at 5. [Secant constraints](../centres/SECANTS.md) exclude solutions to the trace identity with a single projected coordinate. The [two linear systems](RECONSTRUCT.md) give a conditional finite recovery procedure. The current sufficient precision is too large to realize here. There are no reconstructed degree-114 surface equations or independent geometric period measurements in this release.

**Scope.** The [transfer argument](PRODUCTS.md) uses one nonzero algebraic line. Its [six-letter census](CENSUS.md) and [CM-type computation](CM_TYPES.md) identify the classes discussed. This does not give the universal geometric implication needed for [Leaf 92](../../leaf-92-cycle-samples/README.md).

## A complete small reconstruction

The [elliptic control](control.py) uses $\mathcal E:Y^2=x^3-x+1$, origin $O$ at infinity, $P=(0,1)$ and $Q=-P$. Use $W_0=W_1=P$, $W_2=Q$, $x_0=P$. For input $X=(t,y)$ near $P$, solve for output $(z,w)$ at $(0,1)$ by
$$
 y\,dz/dt=2w,\qquad w^2=z^3-z+1.
$$
The expected map is $X\mapsto 2X-P$ of degree four. With genus one the linear recovery uses $N=18$ coefficients and the nine functions $1,x,\ldots,x^4,Y,Yx,\ldots,Yx^3$ in $H^0(9O)$. The two target pencils have functions
$$
 1,\quad u=x((z,w)-P)=(2-z+2w)/z^2 \quad\text{for }2P,
 \qquad 1,\quad r=1/z \quad\text{for }P+Q.
$$
Use local frames multiplying by $z^2$ and $z$ respectively. The resulting [two 18 by 18 jet matrices](control.txt) each have rank 17. Their kernels give $u$ and $r$ as ratios of functions on the input curve. Recover $z=1/r$ and $w=(z^2u+z-2)/2$. Only after recovery does the script use the elliptic addition formulas. It verifies the cubic and both output coordinates as identities in the rational function field.

## Reproduction

The [main driver](../replay_checks.py) includes the exact tests. For the separate 150-digit check run `python3 -IB pham_h.py h.csv 150` here with mpmath. For independent linear solves add `--suite /path/to/lean_to_wasm_hypergraph_suite` to the commands for `cartier.py`, `control.py` and `sheets.py`. [Four anchored finite-field solves](cartier.log), [two rational reconstructions](control.log) and the [36-coordinate recovery](sheets.log) used SEGFAULT’s WASM tools. The software is external. The arithmetic checks do not prove the geometric comparisons.
