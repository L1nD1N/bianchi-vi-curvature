# Literature comparison and scope of the result

Research snapshot dated 30 December 2026. All equation and conjecture numbers below refer to the indicated versions.

## The claim about the Taub endpoint

The primary text is [Lappicy and Uggla, arXiv:2410.10375v3](https://arxiv.org/abs/2410.10375v3), revised 10 September 2026. [Annales Henri Poincaré](https://link.springer.com/article/10.1007/s00023-026-01744-6) lists publication on 17 September 2026. The journal page exposed a subscription preview. The full journal text was not compared line by line. The precise target here is **the publicly accessible v3 formulation**. The reviewed PDF has 61 pages and SHA-256 `fde8e689d4747700ae07fd092e14600025b97fe6bee7084c210591aff0979781`. Links use PDF page indices starting at one. Printed page numbers are one lower.

| Location in v3 | What it fixes | Consequence for this work |
|---|---|---|
| [Footnote 5](https://arxiv.org/pdf/2410.10375v3#page=5) | An individual heteroclinic solution is distinguished from a chain of such solutions. | The endpoint corollary tests the former meaning. |
| [Equations (5)–(9)](https://arxiv.org/pdf/2410.10375v3#page=10) and [(10)–(13)](https://arxiv.org/pdf/2410.10375v3#page=11) | Past-directed time, normalization, constraints, field and sign choices. | The Lean field eliminates $\Sigma_2$ and replaces $1-\Sigma^2$ by $S=N_-^2+A^2$ only on the constrained set. The polynomial extension is explicit. |
| [Equations (14)–(17)](https://arxiv.org/pdf/2410.10375v3#page=12), [(22a)](https://arxiv.org/pdf/2410.10375v3#page=13), [(28a)](https://arxiv.org/pdf/2410.10375v3#page=14) | Coordinates of RT, the wave arc and $T_3$, plus the normal $R_1$ rate. | The normal coefficient at $T_3$ is $-3$. This is a linear rate, not the value of the derivative at the equilibrium, which is zero. |
| [Appendix A, (89d)](https://arxiv.org/pdf/2410.10375v3#page=49) and [text after Fig. 24](https://arxiv.org/pdf/2410.10375v3#page=52) | The toy model keeps the same $R_1$ equation. The narrative prints the opposite linear sign. | The sign check fixes the convention. The nonlinear obstruction requires two constraints from the full vacuum model. The toy model lacks the relevant Codazzi equation. |
| [Section 2.6, (36), (40)–(41)](https://arxiv.org/pdf/2410.10375v3#page=21) and [Lemma 2.3](https://arxiv.org/pdf/2410.10375v3#page=22) | The orthogonally transitive face $r=0$ has a monotonic quantity $Z$, attributed there to Hewitt and Wainwright [33]. | $4Z=(2-z-a)(2-z+a)$. Our argument isolates the first factor, retains the interior forcing $-6r^2$, and compares it with $(2r^2)'$. The question there about $T_3$ as an *alpha* limit on $r=0$ has a different time direction and domain. |
| [Section 2.8 and Conjecture 2.5](https://arxiv.org/pdf/2410.10375v3#page=24) | The regular arc has a two-dimensional stable family. Part (i) concerns origins of its orbits. Part (ii) proposes two individual RT-to-$T_3$ connections as boundary curves. | An orbit with RT as its limit at $-\infty$ stays in $a,r>0$ at finite times. [The endpoint theorem](Proof/BianchiPast/Endpoint.lean) rules out either proposed single connection. It gives no replacement boundary description and leaves (i) open. |
| [Conjectures 3.1 and 3.2](https://arxiv.org/pdf/2410.10375v3#page=24) | Proposed sets containing the generic singularity attractor. | Our scalar-limit and dimension statements do not require or imply these global attractor descriptions. |

## Other relevant work

| Source | Comparison |
|---|---|
| [Hewitt, Horwood and Wainwright, Conjecture 5.1](https://arxiv.org/pdf/gr-qc/0211071#page=11) and [Appendix B](https://arxiv.org/pdf/gr-qc/0211071#page=14) | The earlier past-attractor conjecture and the electric and magnetic components motivate the problem. The time and axes differ. A positive sum of squared Weyl components and the real vacuum contraction have different zero tests. |
| [Barrow and Hervik, Section 4.2](https://arxiv.org/pdf/gr-qc/0206061v2#page=16) | Vanishing of the quadratic Weyl scalar at RT is already known. We exclude nonstationary approach to RT in the past direction and classify the other vanishing limits. |
| [Radermacher, Theorem 1.11 and Remark 1.12](https://arxiv.org/pdf/1612.06278v3#page=5) | The class B curvature result explicitly excludes the exceptional data considered here. Our theorem concerns a normalized scalar in the homogeneous ODE. Its scope is narrower than a spacetime inextendibility theorem. |
| [Oude Groeniger, Theorem 6.1](https://arxiv.org/pdf/2311.05522v3#page=17) | The quiescence theorem takes stiff fluid matter, $\,\gamma=2$. We study vacuum. |
| [Cao, Bianchi18, source snapshot f42e8ff](https://github.com/cjx18234230606-sys/Bianchi18/tree/f42e8ff40a5ebe41d52612f14170394a05bb4198) | The inspected manuscript studies two heteroclinic 18-cycles, realization and a local stable manifold. No special itinerary or shadowing result is needed here. |
| [Earlier signed classification](background/Classification.tex) and [its formalization](Proof/BianchiZero.lean) | The earlier work identifies every orbit on which the scalar stays identically zero. The current question asks when the limit is zero. An orbit can approach a wave without belonging to the invariant zero set. |

## What is potentially new

The independent endpoint argument uses the full constrained equations to obtain $r^2\le D\le2r^2$ on any tail approaching the closed wave family. The resulting lower bound for $A$ excludes the proposed individual connections and removes a gap left by regular-wave linearization. This argument uses no curvature classification.

For the scalar question, the additional steps are a one-way crossing test on the invariant catalogue, elimination of the isolated possibilities, and an explicit two-point estimate near regular waves. The last estimate provides a direct proof of a dimension upper bound through a projection whose determinant stays nonzero at the branch junction. The local stable dimension, the identity of the equilibria and the general ideas of cone estimates and compactness are established background.

Public web, arXiv and literature searches combined exceptional Bianchi, VI star, VI −1/9, Lappicy, Uggla, the article identifier, Conjecture 2.5, Robinson–Trautman, Taub endpoint, convergence, plane waves, Kretschmann and stable set. The search did not identify an earlier proof of the same endpoint exclusion or of this exact curvature-limit classification. This is a bounded search. Terminology, indexing delays, unpublished work and access restrictions prevent an inference of priority. No claim is made about the views of the authors or the outcome of peer review.
