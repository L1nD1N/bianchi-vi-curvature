module
public import BianchiPast.Chart
public import BianchiPast.Exceptional

@[expose] public section

/-! # Generic nonvanishing along a sequence of past times -/
noncomputable section
namespace BianchiPast
open BianchiZero Set Filter Metric
open scoped Topology NNReal


open MeasureTheory

theorem chart_dim : dimH (chart '' exceptional) ≤ 2 :=
  (chart_lipschitz.dimH_image_le _).trans exceptional_dim

theorem chart_null : volume (chart '' exceptional) = 0 := by
  rw [← hausdorffMeasure_pi_real]
  have h : dimH (chart '' exceptional) < ((4:ℝ≥0) : ENNReal) :=
    chart_dim.trans_lt (by norm_num)
  simpa using hausdorffMeasure_of_dimH_lt h

theorem path_exists_unique {y : Data4} (hy : y ∈ domain) :
    ∃! f, Path f ∧ f 0 = liftData y := by
  obtain ⟨f,hf,he⟩ := path_through (lift_sector hy).1
  refine ⟨f,⟨hf,he⟩,?_⟩
  rintro g ⟨hg,he'⟩
  exact hg.ode.unique hf.ode (t := 0) (he'.trans he.symm)

def Excursions (f : ℝ → State) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ T : ℝ, ∃ t ≥ T, ε ≤ |Frame.kretschmann (f t)|

lemma excursions_iff {f : ℝ → State} : Excursions f ↔ ¬ Vanishes f := by
  simp only [Vanishes,Metric.tendsto_nhds,eventually_atTop,Real.dist_eq,sub_zero]
  push Not
  rfl

/-- Almost every physical initial condition has a past accumulation point
outside the catalogue, and the magnitude of the real Hubble-normalized
Kretschmann contraction returns above an orbit-dependent positive threshold. -/
theorem generic : ∀ᵐ y ∂volume.restrict domain,
    ∀ f : ℝ → State, Path f → f 0 = liftData y →
      (∃ q, Acc f q ∧ ¬ Catalogue q) ∧ Excursions f := by
  rw [ae_restrict_iff' domain_open.measurableSet]
  have hn : ∀ᵐ y ∂volume, y ∉ chart '' exceptional := by
    simpa only [ae_iff,not_not,ofPred_mem_eq] using chart_null
  filter_upwards [hn] with y he
  intro hy f hf h0
  have hs : Sector (f 0) := h0.symm ▸ lift_sector hy
  have hv : ¬ Vanishes f := fun hv => he ⟨f 0,⟨hs,f,hf,rfl,hv⟩,h0 ▸ project_lift y⟩
  refine ⟨?_,excursions_iff.mpr hv⟩
  by_contra! h
  exact hv ((catalogue_iff hf hs).mp h)

end BianchiPast
