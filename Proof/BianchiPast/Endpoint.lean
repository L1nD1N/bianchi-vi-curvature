module
public import BianchiPast.Converge

@[expose] public section

/-! # The Taub endpoint obstruction for single heteroclinic orbits -/
noncomputable section
namespace BianchiPast
open BianchiZero Set Filter Metric
open scoped Topology NNReal


/-- The equilibrium at the zero-A end of the closed wave family. -/
def taub3 : State := ![-1,2,0,0,0,0]

lemma taub3_wave : Wave taub3 := by norm_num [Wave,taub3]

/-- At T₃ the coefficient of the linear R₁ equation is negative. -/
theorem taub3_rate : K taub3 = -3 := t3_sign rfl rfl rfl rfl

/-- No orbit with positive A and R₁ can have T₃ as its limit.
There is no assumption on the curvature of this orbit. -/
theorem no_taub3_limit {f : ℝ → State} (h : Path f) (hs : Sector (f 0)) :
    ¬ Tendsto f atTop (𝓝 taub3) := by
  intro hl
  have he (q : State) (hq : Acc f q) : q = taub3 := hq.val continuous_id hl
  have waves (q : State) (hq : Acc f q) : Wave q := (he q hq).symm ▸ taub3_wave
  have ht : ToWave f := ⟨⟨h,hs,fun q hq => Or.inr (Or.inl (waves q hq))⟩,waves⟩
  obtain ⟨q,hq⟩ := h.has_acc
  have ha := ht.a_pos hq
  rw [he q hq] at ha
  exact lt_irrefl (0:ℝ) ha

/-- In particular, even a trajectory with a positive-sector alpha-limit point
cannot tend to T₃. Time increases towards the singularity. -/
lemma no_connection {f : ℝ → State} {p : State} (h : Path f)
    (hp : Sector p) (hα : Tendsto f atBot (𝓝 p)) :
    ¬ Tendsto f atTop (𝓝 taub3) := by
  have he (i : Fin 6) (hi : 0 < p i) : ∀ᶠ t in atBot, 0 < f t i :=
    ((continuous_apply i).continuousAt.tendsto.comp hα).eventually (lt_mem_nhds hi)
  obtain ⟨s,ha,hr⟩ := ((he 5 hp.2.1).and (he 2 hp.2.2)).exists
  have hs : Sector (f (s+0)) := by simpa using (show Sector (f s) from ⟨h.stays s,ha,hr⟩)
  have h0 := (h.shift s).sector hs (-s)
  exact no_taub3_limit h (by simpa using h0)

/-- Excludes an individual trajectory of the form specified in
Lappicy--Uggla, arXiv:2410.10375v3, Conjecture 2.5(ii), in convention (13).
It says nothing about limits of families of trajectories or chains. -/
theorem no_rt_to_taub3 :
    ¬ ∃ (f : ℝ → State) (p : State), Path f ∧ RobinsonTrautman p ∧
      0 ≤ p 5 ∧ 0 ≤ p 2 ∧ Tendsto f atBot (𝓝 p) ∧ Tendsto f atTop (𝓝 taub3) := by
  rintro ⟨f,p,h,⟨_,_,_,_,ha,hr⟩,ha0,hr0,hα,hω⟩
  have hp : p ∈ space := space_compact.isClosed.mem_of_tendsto hα (.of_forall h.stays)
  have hs : Sector p := ⟨hp,by nlinarith,by nlinarith⟩
  exact (no_connection h hs hα) hω

end BianchiPast
