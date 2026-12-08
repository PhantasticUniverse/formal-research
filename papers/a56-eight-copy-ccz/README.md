# Optimal Eight-Copy Universal Concentration into a CCZ State

**Xavier Butler · December 9, 2026**

[Manuscript (PDF)](paper/a56_eight_copy_ccz.pdf) · [LaTeX source](paper/a56_eight_copy_ccz.tex) · [Catalogue entry A56](https://openquantumproblems.com/p/A56)

For eight copies of an unknown pure qubit with Bloch vector $(x,y,z)$, the exact pointwise optimum for universal catalyst-free stabilizer protocols is $m_3(\psi)=(1-x^6-y^6-z^6)/2$. The upper bound uses an exact enumeration of adaptive Pauli measurement trees. Yuxuan Zhang’s nine-branch protocol attains the bound. The completely stabilizer-preserving instrument relaxation has optimum $7m_3(\psi)/6$. [Rizzo–Leone, arXiv v2](https://arxiv.org/abs/2608.13376v2) · [Zhang, manuscript v1.0](https://yuxuanzhang1995.github.io/assets/pdf/agentic/eight-copy-ccz-concentration.pdf)

## Exact replay

Run from this directory with Python 3.10 or later and a C++20 compiler.

~~~sh
shasum -a 256 -c SHA256SUMS
python3 -u -O -I verify_a56.py
~~~

The replay performs 426,427,320 signed terminal extension tests, retains 3,120 terminal permutation classes, and passes 1,292 root comparisons. It compares the 193 distinct root deficits against the text and Lean tables and checks diagonal dominance in exact integer arithmetic. [Replay transcript](replay.txt) · [Verification notes](verification.txt) · [Root deficit table](root-deficits.txt)

## Partial Lean formalization

The project pins Lean and Mathlib v4.33.1. From this directory, run:

~~~sh
lake exe cache get
lake build A56Certificate
lake env leanchecker A56Certificate
~~~

In [A56Certificate.lean](A56Certificate.lean), *Form.minors_sound* proves the principal-minor test sound, *root_minor_certificate* checks the 193 embedded deficits, and *Envelope.sound* proves the abstract binary-tree induction. *tree_root_bound* assumes a certified envelope and membership of its root deficit in the embedded table. *orthonormal_scale* verifies the normalization. The manuscript proves the physical reduction and graph completeness. The C++ replay generates the graph and root table, and the Python verifier compares that table against the archived and Lean copies.

The manuscript’s front-page AI disclosure describes Codex’s role and the audit that identified the Clifford-axis parity correction.
