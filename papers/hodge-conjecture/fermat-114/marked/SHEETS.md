# An integral test for the three exceptional packets

Here is a precise geometric target on the degree-114 fourfold. We use the [first-slot conventions, Pham form and periods](../surface/period/PAIRING.md) throughout. Choose any one of
$$
 a=(1,7,78,79,86,91),\quad(1,13,43,72,103,110),\quad(1,13,43,80,102,103).
$$
It suffices to find a proper algebraic subset of $X$ carrying an integral singular four-cycle $v$ with
$$
 \boxed{m_0-m_6-m_{38}+m_{44}-m_{57}+m_{63}+m_{95}-m_{101}\ne0.}
$$
The $m_j$ are signed intersection counts grouped by an angle index below. A hit implies a nonzero algebraic projection into this packet and hence the [product implication](PRODUCTS.md). The converse holds **existentially**. For an individual candidate there are 36 tests. The [checker](sheets.py) handles the arithmetic once the counts are supplied. The [supported construction](../detector/README.md) derives a positive reading for the third packet under the stated geometric comparisons. It leaves an independent count open.

## 1. The sheets and their boundaries

Write $d=114$, $N=d^5$, $\epsilon=\exp(\pi i/d)$, $\zeta=\epsilon^2$. Use coordinate rotations $g_i$ by $\zeta$, acting by pushforward. In the chart $x_0=\epsilon$ take
$$
 \Delta=[\epsilon:y_1:\cdots:y_5],\qquad y_i\ge0,\qquad\sum_i y_i^d=1,
$$
oriented by $dy_1\wedge\cdots\wedge dy_4$. For $h\in(\mathbf Z/d)^5$ let $\Delta_h=\prod_{i=1}^5 g_i^{h_i}\Delta$. Its level is $j=\sum_{i=1}^5 a_i h_i\bmod d$. Write $C_j$ for the sum of all sheets at level $j$. These groups of sheets may have boundaries.

After recording the support and cycle, put the pushed cycle in general position **in the smooth host**. Use a smooth chain representative transverse to sheet interiors, missing every face of dimension at most three and with no intersections on its own lower dimensional faces. Ordinary smooth approximation and transversality on the finitely many simplices, respecting shared faces, allow this. Count signed intersections with $C_j$ to get $m_j$. The perturbation need not stay on the support. One must know that the original homology class comes from the support. At an intersection the positive magnitudes and the unique $d$th-root phases in this chart give the sheet label. Count all intersections with multiplicity. The formula uses eight **levels**, potentially many sheets per level.

Put
$$
 D(T)=(1-T^{57})(1-T^{38})(1-T^6)=\sum c_j T^j,\quad
 B=\sum c_j C_j,\quad B_t=g_0^t B=\sum c_{j-t} C_j
$$
with cyclic indices. The last equality uses $\sum_{i>0}a_i=-1\bmod d$. For all $u\bmod d$ put $S_u=\sum_j \zeta^{-uj}C_j$. Fourier inversion gives
$$
 B_t=d^{-1}\sum_{u\in U}\zeta^{ut}D(\zeta^u)S_u,\qquad U=(\mathbf Z/d)^\times,
$$
since the three factors kill exactly the nonunits together. For a unit $u$ each face $y_i=0$ cancels in $S_u$ by summing over $h_i$. Thus $B_t$ is an integral cycle. One can use a common face-compatible triangulation of the positive simplex and its rotated copies. Individual $m_j$ can depend on the perturbation, whereas $r_t=\sum c_{j-t}m_j=v\cdot B_t$ is invariant.

Eight is minimal among nonzero level coefficient vectors killing **all** nonunit frequencies. Under the Chinese remainder identification with a $2\times3\times19$ array, the Fourier condition says every axis-parallel line sums to zero. A nonzero slice perpendicular to the first axis requires at least two nonzero rows with at least two entries each. The other slice is its negative.

## 2. Integral basis

Let $\delta=\prod_{i=1}^5(1-g_i)\Delta$, $\delta_s=g_0^s\delta$. Write $E_b$ for the projector onto pushforward character $b$, and $w_b=\prod_{i=0}^5(1-\zeta^{b_i})$. Then
$$
 E_{ua}\delta=\frac{\prod_{i>0}(1-\zeta^{ua_i})}{N}S_u,\quad
 (E_{ua}\delta,E_{-ua}\delta)=w_{ua}/N,\quad
 \delta\cdot S_u=1-\zeta^u .
$$
The first identity follows by applying the projector to the simplex differences. The second is the marked [Pham intersection form](https://arxiv.org/pdf/1005.1733#page=4). The third uses invariance, which pairs only opposite characters. Each $S_u$ is therefore nonzero. The $36$ lines have type $(2,2)$ by the age test.

Inverting the Fourier sum yields
$$
 A_{st}=\delta_s\cdot B_t=c_{s-t}-c_{s-t-1},\qquad
 \det(A_{st})_{0\le s,t<36}=1 .
$$
In particular $\delta\cdot B=1$. [Exact elimination](sheets.txt) verifies the determinant. The 36 consecutive $B_t$ form a basis of the rational packet by dimension. If an integral class lies in it, pairing with the $\delta_s$ gives integer coordinates after applying $A^{-1}$. Thus they are a basis of the **saturated integral lattice** there, understood modulo torsion. The $\delta_s$ themselves need not lie in the packet. In fact the simplex has a totally real open patch in the smooth complex fourfold, so its support is Zariski dense. The unit reading on $\delta$ does not solve the support problem.

The pairing with the $\delta_s$ differs from the intrinsic Gram matrix. The latter is
$$
 B_i\cdot B_j=d^3 \mathop{\mathrm{Tr}}\nolimits_{\mathbf Q(\zeta)/\mathbf Q}
 \left(\zeta^{i-j}D(\zeta)D(\zeta^{-1})
 \frac{(1-\zeta)(1-\zeta^{-1})}{w_a}\right).
$$
This follows by inserting the two Fourier expansions. In the indicated order the self-intersections are $58100229504,9458176896,7431424704$. Each determinant is $2^{180}3^{162}19^{144}$. No integral algebraicity statement follows.

## 3. A normalized period from the same data

Define $x$ by $E_a v=xE_a\delta$. Then
$$
 x=\frac{\sum m_j\zeta^j}{1-\zeta^{-1}},\qquad
 q_a(\phi_*^{-1}v)=\frac{x}{-\gamma},\qquad\gamma=\zeta^{38}-\zeta^{76}.
$$
The numerator in the first formula is $v\cdot S_{-1}$, and only $E_a v$ contributes. The second follows from the [diagonal twist normalization](../surface/period/PAIRING.md#2-simultaneous-reduction-on-the-diagonal-twist), which assigns $1$ to the class with $x=-\gamma$. Here $\phi$ is the specified isomorphism from the twist to $X$ over the complex numbers. These formulas do not assert descent of a surface to the degree-18 field.

For integral $v$, $x\in\mathbf Z[\zeta]$ since $\Phi_{114}(1)=1$. Conversely every such $x$ occurs on an integral topological cycle by taking combinations of $\delta_s$. In the power basis $1,\zeta,\dots,\zeta^{35}$ its coordinate column is exactly $A^{-t}(r_0,\ldots,r_{35})^t$. Indeed a combination of the $\delta_s$ with those power coefficients has the same $E_a$ component, hence the same conjugate components. This proves that 36 integers determine the entire marked projection even in the presence of other packets. For a quick sufficient test one can also reduce the numerator at $\zeta=5\bmod229$, of order 114. A zero there is inconclusive. Reduction concerns the integer counts, never the complex points.

## 4. Why proper support is decisive

A nonzero $r_t$ means that the rational primitive Hodge class $\mathop{\mathrm{PD}}\nolimits(B_t)$ restricts nontrivially to the original proper algebraic subset. The [codimension-two argument](../../leaf-92-cycle-samples/geometry/FINE.md#a-sharp-consequence-in-codimension-two) gives an algebraic surface with nonzero pairing. Briefly, pull back to a resolution of a containing hypersurface component by strictness of weights. On the smooth threefold a nonzero rational $(2,2)$ class is the ample class times a rational divisor class by hard Lefschetz and $(1,1)$. The corresponding pairing with divisors is nondegenerate by Hodge index. Push a detecting divisor forward. Thus at least one algebraic surface has a nonzero component in this packet. Conversely such a surface pairs with some $B_t$ by perfect duality on the packet. Rotate the surface by $g_0^{-t}$ to get the boxed test. This existential equivalence uses no conjectural algebraicity input.

For a negative geometric control, a coordinate-paired plane is fixed by simultaneous rotation of each pair. None of the three words has a pair with sum zero modulo 114, so every primitive-frequency reading vanishes on these planes. For the positive topological control use the intersection form above. Raw sheets in $\delta$ overlap the testing sheets and cannot be counted without perturbation.

## Replay

Run `python3 -IB sheets.py` from this directory with SymPy. Supply `--counts` followed by 114 signed integers in order $0,\ldots,113$ to evaluate a proposed list. The script verifies the two readouts on every standard input, the three Gram matrices and the 108 split reductions. With `--suite /path/to/lean_to_wasm_hypergraph_suite` it also runs [SEGFAULT’s exact solver](sheets.log) on the 36 readings for $x=-\gamma$ with added nonprimitive frequencies in the input. That test uses synthesized data. The [recorded target readings](sheets.txt) are useful for comparing an actual correspondence. The script cannot check the support, transversality or completeness of an intersection list.
