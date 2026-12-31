# Diagonal measurements of one Fermat-114 template

SEGFAULT’s request to test a matrix diagonal suggested a finite question on the [mixed-probe table](mixed_probe.py). The table comes from the Fermat-114 mixed readout and TBI’s [predicted profile](https://github.com/theblobinc/Witness-State-Theory/blob/f394dec703d75be20facb46b1a8c7f423fccf330/labs/wst-hodge-lab/src/f114_gysin_cup_driver.py). For **one** rotated copy with arbitrary nonzero rational scale and constant rational offset take
$$
 Y_q=c(-6q,q)=A T_{-5q-j}+B,\qquad q\in\mathbf Z/114.
$$
The diagonal removes variation from the extra orbit. Because $T_{i+57}=-T_i$, the shift is determined modulo 57 if the scale has unknown sign. Requiring positive scale gives all 114 oriented shifts.

Subtract the first reading and normalize the remaining differences by their gcd and first nonzero sign on the integral template. Unique nonzero labels for all 57 shifts are necessary and sufficient for recovering shift, scale and offset. A zero difference vector loses the scale. A shared projective label permits adjusting scale and offset to make both candidates agree.

* Four fixed readings at $q=0,3,5,8$ suffice. Three never suffice. Translating all indices just permutes shifts, so the 6,328 triples containing zero cover all fixed choices. The maximum is 43 nonzero labels.
* Seven fixed readings at $q=0,3,5,8,14,17,19$ correct one arbitrary error in a rational reading. Every five of the seven separate, so two distinct vectors differ in at least three positions. Conversely a single-error decoder requires this distance. Six readings would therefore need every quartet to separate. Of the four-subsets containing 0, 3,620 separate, and none extends to a five-subset whose every quartet separates. Repeated rows cannot help since no triple separates. Thus seven is optimal under these conditions.

[The checker](separate.py) builds the table in two ways, enumerates the labels, and fits the two rational unknowns exactly. Run `python3 -BS separate.py` for the [standalone replay](separate.log). For the optional WASM checks append `--suite /path/to/lean_to_wasm_hypergraph_suite` using SEGFAULT’s v3.1 suite. SEGFAULT’s original WASM performed 228 independent fits, one clean and one corrupted control per oriented shift, with exact residual checks. Python tested all seven possible corruption positions and two negative controls. [Replay](separate-wasm.log).

These are controlled arithmetic examples. They do not classify transcendental numbers, certify the input geometry, or reduce the 37-reading bound for arbitrary mixtures. The selected rows are fixed in advance on this diagonal. Adaptive tests and measurements off this diagonal are separate questions.

## Try a reading

Supply values in the stated order. For example, both commands return shift 0, positive scale 1 and offset 0. The second input replaces the correct third reading of −6 with 311.

```
python3 -BS separate.py --read 0 6 -6 -12
python3 -BS separate.py --read 0 6 311 -12 -18 0 42
```

A positive scale is the output convention. If the sign is unknown, interpret the reported shift modulo 57. Outside the single-template hypothesis a coincidental fit is possible.
