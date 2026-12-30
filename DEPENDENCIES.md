# Verification record

## Boundary of the proof

The physical input consists of the normalized vacuum field, two constraints, frame conventions and the Lorentzian contraction. [State.lean](Proof/BianchiZero/State.lean) fixes the order $(x,z,r,b,n,a)=(\Sigma_1,\Sigma_3,R_1,R_3,N_-,A)$. On the constraints, the library proves `Frame.kretschmann = 48 * normalizedK` pointwise. The geometric interpretation uses the conventions in the cited literature. The proof does not formalize the construction of a spacetime from initial data.

Time points towards the singularity. `Path` contains a global solution and membership in the signed constrained space. `Sector` requires $a>0$, $r>0$ and both constraints. No curvature condition is implicit in these definitions. The global chart uses $(z,b,n,a)$, $a>0$ and a strictly positive radicand. The theorem covers all chart data except an outer-measure-zero subset. Existence and uniqueness of the solution through **each** admissible datum are proved separately.

| Paper | Formal statement in `BianchiPast` | Premises or output |
|---|---|---|
| Section 2 | `path_through`, `Path.sector`, `growth` | Global existence on the signed constraints, sign preservation and a fixed-time Lipschitz bound in both time directions |
| Section 3 | `taub3_rate` | $k(T_3)=-3$ for the coefficient $k=2S-x-2z$ denoted by `BianchiPast.K` |
| Theorem 1 | `ToWave.trap`, `ToWave.a_pos`, `ToWave.limit` | All accumulation points are waves in the closed family. The structure also records catalogue membership, which follows immediately from being a wave. The limit has $a>0$. |
| Corollary 2 | `no_taub3_limit`, `no_rt_to_taub3` | No positive-sector solution converges to $T_3$. The second statement only assumes a hypothetical signed path and the two limits, with nonnegative $a,r$ at its RT end. |
| Lemmas 4–6 | `catalogue_iff`, `Approach.alternatives`, `Approach.rt_only` | Equivalence of the scalar limit and containment of the past limit set, followed by exclusion and stationarity |
| Theorem 3, classification | `dichotomy`, `exceptional_eq` | Both implications for every eligible solution and a set equality for initial data |
| Lemmas 7–8 | `Regular.weight`, `Regular.tube`, `Regular.patch` | For each regular wave one weight works on every tangent direction, then one neighbourhood and one positive inverse constant work on constrained pairs. |
| Proposition 9 | `Patch.graph`, `Patch.dimension` | Future containment from one fixed time implies a Lipschitz inverse to a projection into two dimensions. |
| Theorem 3, size | `approaching_dim`, `exceptional_dim`, `chart_dim`, `chart_null` | Dimension at most two in the ambient space and the chart, then four-dimensional Lebesgue nullity |
| Nonvacuity | `domain_open`, `domain_nonempty`, `sector_chart`, `project_lift`, `lift_sector`, `lift_smooth`, `path_exists_unique` | A nonempty open domain, both inverse identities, smooth parametrization and a unique path for every datum |
| Equation (6) | `excursions_iff`, `generic` | Almost everywhere on the open chart, every corresponding solution has a past accumulation point outside the catalogue and arbitrarily late excursions of the absolute scalar. |

The full types of principal results are printed at the end of [axioms.log](evidence/axioms.log). Use [roots.tsv](evidence/roots.tsv) for individual axiom dependencies and project references. `BianchiZero.catalogue_iff` is the earlier algebraic equivalence. `BianchiPast.catalogue_iff` is the new limit-set equivalence.

## Checks on the delivered sources

| Check | Outcome | Record |
|---|---|---|
| Project build | All 68 local modules freshly built, including the 47 modules of the preceding library. Lake reported 5,906 total jobs including dependencies. | [Build](evidence/build.log) |
| Project pins | Nine dependency Git revisions matched the Lake manifest. Public dependency caches were reused. | [Manifest](Proof/lake-manifest.json), [source digests](evidence/verification.json) |
| Named-root axiom inspection | 91 roots, including the earlier 30. Each depends only on `propext`, `Classical.choice` and `Quot.sound`. | [Input](audit/roots.txt), [output](evidence/axioms.log) |
| Endpoint separation | The 21,165-declaration closure of `no_rt_to_taub3` excludes the curvature certificate, frame calculation, motion library and the named classification theorems tested in the driver. | [Replay driver](audit/Replay.lean), [record](evidence/replay.log) |
| Kernel replay | An initially empty Lean kernel accepted and matched all 48,043 declarations in the combined closure. | [Replay](evidence/replay.log) |
| Separate implementation | A 378,887,040-byte export for the same roots plus required primitives was accepted by Nanoda with exit status 0. | [Export digest and exit status](evidence/external.json) |
| Rejection control | On the same small export, the standard allow-list produced exit 0. Removing `Classical.choice` produced exit 1 and explicitly named the disallowed axiom. | [Control](evidence/control.json) |
| Algebraic cross-checks | 64 exact identities or substitutions for this paper, including both Taub signs, the reduced equations, two source forms and the linearized constraints. | [Checks](scripts/identities.py), [output](evidence/identities.log) |
| Earlier certificate | Curvature and elimination checks rerun. Twelve generated Lean sources matched byte for byte. | [Reproduction](scripts/reproduce.py), [output](evidence/symbolic.log) |

The two verification JSON records contain the same 74 source digests and 91 root names. Each run compares inputs before and after checking. Nanoda prints nothing on success in this toolchain, so `nanoda.log` is empty by design. The recorded zero exit code and its separate rejection control are the relevant evidence. Exact timings, serialized sizes and log hashes can vary in a new run.

The three accepted axioms are propositional extensionality, classical choice and quotient soundness. The replay traverses dependencies of both types and values, handles inductive groups and primitive quotients, and rejects unsafe or partial declarations and other axioms. The Python scripts are verification drivers. Their symbolic outputs are never imported by the theorem library.

## Dependency map

```mermaid
flowchart TD
    G[Generic excursions] --> C[Chart and global dimension]
    G --> A[Limit-set equivalence]
    C --> D[Dichotomy]
    C --> P[Countable capture and Lipschitz inverse]
    P --> I[Energy on pairs and normalized secants]
    I --> Q[Wave coordinates and both constraints]
    D --> R[RT source and Taub exclusions]
    D --> W[Convergence to one regular wave]
    D --> A
    A --> Z[Signed invariant-zero classification]
    Z --> F[Frame contraction and rank certificate]
    E[No RT to T3 connection] --> W
    W --> Q
    W --> B[Scalar comparison and compact flow]
```

This diagram shows mathematical implications. The [full import graph](evidence/modules.dot) has 68 project modules and 101 direct imports between them. The [direct-uses table](evidence/direct-uses.tsv) lists 45,920 outgoing declaration references from 760 reachable declarations with project prefixes. It is filtered to project callers. The actual kernel replay includes upstream dependencies as well.

## Environment

The tested [Lean release](evidence/version.log) was 4.36.0 on Windows x86-64. The Mathlib pin is `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The clean build used four Lean threads, and each kernel checker used one. Python 3.10.0 and SymPy 1.14.0 were used for the algebra checks. See [README](README.md) for all commands.
