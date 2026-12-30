# Research log

30 December 2026 · Vacuum Bianchi VI₋₁/₉ · Past scalar limits

## Fixed target

Establish nonconvergence of the real Hubble-normalized Kretschmann scalar to zero for Lebesgue-almost every datum in the regular four-dimensional sector $A,R_1>0$. The signed invariant-zero catalogue was already available. All 47 prior Lean modules in the new package were compared byte for byte with that snapshot. The prior project was left intact.

## Decisions and checks

1. **Check the sign before selecting the proof.** In the time of (6), the right-hand side of (10d) has linear coefficient $-3$ at $T_3$. Equations (17), (22a), (28a) and (89d) agree. The prose following Fig. 24 gives the opposite value. The sign of the coefficient at $T_2$ is positive. We retained the original formal field. The article pages, exact version and scope are recorded in [PRIOR_ART.md](PRIOR_ART.md).
2. **Do not infer rarity from a list of zero orbits.** An equilibrium of a dissipative system can have a large basin even if it is the only orbit in a level set. We proved invariance of the accumulation set using both directions of the complete flow. The old result applies to each of its full orbits.
3. **Remove motion on the flat catalogue.** The function $V=z-x+3a$ has strictly positive derivative on moving flat frames. Its equilibrium values separate the two other Taub points, the wave family and RT. A late downward crossing at any intermediate regular level is impossible. The argument only uses a sign at accumulation points on that level. Global monotonicity of $V$ is unnecessary.
4. **Control the endpoint independently.** Linear rates degenerate at $T_3$, so a uniform argument based only on regular waves would be incomplete. The factor $D=2-z-a$ can be read from the older monotone function on $r=0$. The full equations give a forcing term $-6r^2$. The constraints give a sum of squares. Comparing $D$ with $2r^2$ yields a bound on the logarithmic rate of $a$. The formal proof uses the bounded, eventually increasing function $a\exp(-22r)$ in order to avoid an improper integral. Two more bounded monotone combinations give the limits of $a$ and $L$. This proves convergence to a single regular wave.
5. **Separate a literal literature consequence.** The endpoint estimate precludes a single solution with RT at one end and $T_3$ at the other. We matched the direction of time, positive signs, definition of a heteroclinic orbit and exact conjecture to the versioned PDF. [Endpoint.lean](Proof/BianchiPast/Endpoint.lean) and its own dependency test isolate this statement. Nothing in that argument identifies the entire boundary or rules out a chain.
6. **Handle the remaining equilibria.** At $T_1$ the Codazzi equation makes $(b^2)'$ strictly positive nearby in the sector. At $T_2$ use $r'\ge r$. At RT two successive positive definite forms remove first $(b,n)$ and then $(z-2/3,a^2-2/3)$. This avoids a black-box invariant manifold theorem.
7. **Measure the stable set.** A one-coordinate parametrization using $a$ alone loses information where the branches join. Comparing pairs of points gives the rotationally weighted expression $(\Delta P)^2+3(\Delta M)^2$. The second projection coordinate $(4\alpha-1)\Delta L-4\ell\Delta a$ works through the junction because the relevant determinant equals one. Exact polynomial differences transfer the strict tangent inequalities to nearby constrained pairs. This also avoids assuming smoothness of the positive square-root coordinate chart at $r=0$.
8. **Pass to the physical chart.** A countable cover and integer entry times reduce the problem to sets with a two-dimensional Lipschitz parametrization. The dimension bound is applied to four independent coordinates. Measuring the constrained set only in six-dimensional volume would not answer the question.
9. **Cross-check.** A preliminary stand-alone algebra check accidentally applied a factor of two to the linearization of $J$ alone. The unscaled identity is $\delta J=\ell\,\delta L+\alpha\,\delta P+(4\alpha-1)\delta a$ when $\delta D=0$. The test was corrected to agree with its definition. The Lean proof uses the equivalent equation for $2J$ throughout. All 64 symbolic checks then passed. The original signed certificate regenerated 12 files exactly.

## Review and verification

Claude Opus 5.6 reviewed the endpoint comparison, isolated equilibria and local projection. The review raised a regularity issue at the branch junction. Equations (15)–(17) use exact normalized differences of constrained pairs and avoid a chart assumption there.

Gemini Neon independently checked the endpoint comparison and the distinction between individual connections and chains. Its weighted-volume approach to nullity was not used. The two-point proof also provides a Hausdorff dimension bound.

Both reviews worked from supplied equations. Codex checked the conventions against the primary source and prepared the formalization. The [verification record](DEPENDENCIES.md) gives the checks on the final sources. [Contributions and rights](CREDITS.md) records the individual roles. External peer review remains outstanding.
