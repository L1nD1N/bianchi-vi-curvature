# Past curvature limits and the Taub endpoint in exceptional vacuum Bianchi VI₋₁/₉

**L1nD1N** · **OpenAI Codex** (AI co-author)

30 December 2026 · Research manuscripts and verified Lean 4 proofs

[Lean](Proof/BianchiPast.lean) · [Verification](DEPENDENCIES.md) · [Prior work](PRIOR_ART.md) · [Contributions and rights](CREDITS.md)

## Manuscripts

| Study | Manuscript | Formalization |
|---|---|---|
| I. Which complete orbits have identically zero normalized curvature? | [PDF](background/Classification.pdf) · [TeX](background/Classification.tex) | [BianchiZero](Proof/BianchiZero.lean) |
| II. Which initial data lead to a zero limit towards the past? | [PDF](paper/paper.pdf) · [TeX](paper/paper.tex) | [BianchiPast](Proof/BianchiPast.lean) |

## Results

Consider the expanding vacuum system in [Lappicy and Uggla, version 3](https://arxiv.org/pdf/2410.10375v3#page=11). Time $\tau$ increases toward the singularity. Both $A$ and $R_1$ are positive. Write $\mathcal K=R_{abcd}R^{abcd}/H^4$ for the **real** Hubble-normalized Kretschmann contraction.

* **Endpoint.** If the past limit set lies in the closed plane-wave family, the orbit converges to one wave with $A>0$. No interior orbit converges to $T_3$. In particular the individual $\mathrm{RT}\to T_3$ connections proposed in [Conjecture 2.5(ii)](https://arxiv.org/pdf/2410.10375v3#page=24) are excluded. This conclusion needs no curvature theorem.
* **Classification.** $\mathcal K\to0$ holds exactly for the Robinson–Trautman equilibrium and for orbits converging to a regular wave.
* **Size.** These initial data have Hausdorff dimension at most two and zero four-dimensional Lebesgue measure in the global chart $(\Sigma_3,R_3,N_-,A)$. For almost every such datum there is an orbit-dependent $\varepsilon>0$ with $|\mathcal K|\ge\varepsilon$ at arbitrarily large $\tau$.

The result permits intermittent returns near zero. It does not settle the boundary geometry of the stable surface, the generic past attractor or strong cosmic censorship. The draft has not been peer reviewed.

## Reading the proof

| Question | Formal source |
|---|---|
| Why is the coefficient at the Taub point negative? | [Coordinates](Proof/BianchiPast/Coordinates.lean) and [Endpoint](Proof/BianchiPast/Endpoint.lean) |
| What rules out convergence to the endpoint? | [Trap](Proof/BianchiPast/Trap.lean), [Converge](Proof/BianchiPast/Converge.lean), [Endpoint](Proof/BianchiPast/Endpoint.lean) |
| What turns a scalar limit into a classification? | [Selection](Proof/BianchiPast/Selection.lean), [Dichotomy](Proof/BianchiPast/Dichotomy.lean), [Exceptional](Proof/BianchiPast/Exceptional.lean) |
| How are nearby solutions compared? | [Tangent](Proof/BianchiPast/Tangent.lean), [Tube](Proof/BianchiPast/Tube.lean), [Graph](Proof/BianchiPast/Graph.lean) |
| Where does the four-dimensional statement enter? | [Dimension](Proof/BianchiPast/Dimension.lean), [Chart](Proof/BianchiPast/Chart.lean), [Main](Proof/BianchiPast/Main.lean) |

The preceding invariant-zero result is included as the library [BianchiZero](Proof/BianchiZero.lean) and [companion manuscript](background/Classification.pdf) with [source](background/Classification.tex). The [research log](RESEARCH_LOG.md) documents proof choices and review. The combined audit covers both libraries.

## Reproduction

Use a fresh extracted copy, Git, Python 3.10 or later and [elan](https://github.com/leanprover/elan) with the full Lean 4.36.0 toolchain. The [Lake manifest](Proof/lake-manifest.json) pins Mathlib and its dependencies. The first dependency fetch requires network access. The verification commands regenerate files in `evidence/`.

```sh
python scripts/check_files.py
python scripts/check_record.py
cd Proof
lake exe cache get
lake --no-ansi build BianchiPast
cd ..
python scripts/verify.py
python scripts/verify.py --external-only
python scripts/check_control.py
python scripts/graph.py
```

The verification scripts use the Python standard library. The separate algebra checks below use a virtual environment and do not supply facts to Lean.

```sh
python -m pip install -r requirements.txt
python -X utf8 scripts/identities.py
python -X utf8 scripts/reproduce.py
```

Compile the manuscript with `cd paper` and `tectonic paper.tex`. The tested Tectonic version is 0.17.0. Compile `background/Classification.tex` separately if desired.

## Attribution and distribution

OpenAI Codex developed the mathematical argument, formalization and exposition, with additional work and review by Claude Opus 5.6 and Gemini Neon. See [Contributions and rights](CREDITS.md) for individual roles and reuse terms.

Original Lean code, scripts and build configuration are licensed under the [MIT License](LICENSE). Both papers, including their LaTeX sources and PDFs, and the original research notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

Lean and Mathlib are external dependencies under their respective Apache-2.0 licences. The manifest identifies upstream repositories and revisions. The package excludes third-party libraries, papers, model transcripts, toolchain binaries and build caches.
