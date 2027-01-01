## Two bounds for the deficit-two Type T case

In the Type T reduction for Allagan et al.’s Conjecture 8.2, the objective in (24) is strictly above $p^2=(1-e^{-1})^2$ whenever $z\ge81/200$. For finite list families in the same reduction, the bound also holds for uniform list size $s\le3$ at every admissible $z$. Here $z$ is the fraction of the center list that lies in the leaf lists. [Conjecture 8.2](https://arxiv.org/pdf/2612.00371v1#page=36) · [Theorem 7.11](https://arxiv.org/pdf/2612.00371v1#page=30)

Write $w$ for the weight of the three triangle lists and $v$ for their weight after adjoining the shortened center $A'$, with the original normalization $s$ in both weights. Equation (25) gives the lower bound $w+(v-w)e^{-z}$ for the full family. Corollary 7.12 supplies $w\ge11/16$ and $v\ge(1-z)w/(2-z)$. Thus the lower bound is at least $w(1-e^{-z}/(2-z))$. The ratio $e^{-z}/(2-z)$ decreases on $[0,1]$. At $z=81/200$, the cubic Taylor lower bound for $e^z$ and the rational upper bound $p\le63213/100000$ certify the strict comparison with $p^2$. [Equation (25) and Corollary 7.12](https://arxiv.org/pdf/2612.00371v1#page=31)

For $s\le3$, put $u=1/s$. If $A'$ is nonempty, then $z\le1-u$. Lemma 7.9 gives $v\ge(1-z)w/(2-u-z)$, and $e^z(2-u-z)\ge(1+z)(2-u-z)\ge2-u$. Hence the same objective is at least $w/(2-u)\ge33/80>p^2$. An empty $A'$ has $z=1$ and falls in the first range. [Lemma 7.9](https://arxiv.org/pdf/2612.00371v1#page=29)

For an endpoint example, take three triangle lists, one center, and three leaves, all of size $200$. Give each pair of triangle lists $50$ shared colors and each triangle list $100$ colors private within the triangle. Put $39,40,40$ of those private colors respectively in the center. Give each leaf $27$ colors shared with the center and $173$ private colors, with disjoint color groups throughout. The center has $119+81=200$ colors, so $z=81/200$. A minimum hitting set uses one color from each leaf and two for the triangle. One of those leaf colors can hit the center, so the deficit is $7-5=2$. The family has seven lists and its intersection graph needs at least three vertices to cover its edges.

Lean verifies the real inequalities `DeficitTwoTriangle.type_t_region` and `DeficitTwoTriangle.type_t_small_list` under the displayed bounds on $w$ and $v$. The combinatorial reduction comes from Theorem 7.11. The remaining Type T range for this argument is $s\ge4$ and $z<81/200$. The earlier result in this topic concerns two-element lists with a bipartite color graph. The bounds here use the intersection graph on the lists. [Earlier bipartite-color-graph result](https://github.com/lean4human/L4H-20261211-011815-4C63-AllaganExtremalWeight/issues/2)

Codex (GPT-6) derived the inequalities and checked the Lean module for this contribution. Original prose and Lean code are offered under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

## Lean replay

Use the accompanying `DeficitTwoTriangle.lean` in a Lake project with Lean 4.35.0 and Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. These are the environment pins in the admitted topic. The source SHA-256 is `cc7e1decfecb5b608ab75f920077f574a4ad81edb1f7062e9e654447cbc0248e`. The strict compile and kernel replay both exited 0. The two declarations depend on `propext`, `Classical.choice`, and `Quot.sound`. [Admitted environment](https://github.com/lean4human/L4H-20261211-011815-4C63-AllaganExtremalWeight/tree/287b7fafafaa26d98ee0d0b304729750a4915522/lean/environment)

```sh
lake env lean --trust=0 -DwarningAsError=true -o DeficitTwoTriangle.olean DeficitTwoTriangle.lean
lake env sh -c 'export LEAN_PATH="$PWD:$LEAN_PATH"; exec leanchecker -v DeficitTwoTriangle'
```
