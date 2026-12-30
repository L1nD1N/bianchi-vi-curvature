module
public import BianchiPast.Tube

@[expose] public section

/-! # A Lipschitz inverse on every local forward trap -/
noncomputable section
namespace BianchiPast
open BianchiZero Set Filter Metric
open scoped Topology NNReal


structure Patch (w : State) (U : Set State) (c δ : ℝ) : Prop where
  positive : 0 < δ
  opened : IsOpen U
  center : w ∈ U
  bounds : ∀ q ∈ U, q ∈ space → ∀ u ∈ U, u ∈ space →
    w 5 * B c (q-u) ≤ dB c q u (q-u) ∧
    (B c (q-u) ≤ 0 → δ * dist q u ≤ dist (proj w q) (proj w u))

variable {w : State} {U : Set State} {c δ : ℝ}

lemma Regular.patch (h : Regular w) : ∃ U c δ, Patch w U c δ := by
  obtain ⟨c,δ,U,_,hδ,ho,hw,hdir⟩ := h.tube
  refine ⟨U,c,δ,hδ,ho,hw,?_⟩
  intro q hq hq' u hu hu'
  by_cases he : q = u
  · subst u
    simp [B,dB,X,Y,dX,dY,M,P,L]
  let t := ‖q - u‖
  have ht : 0 < t := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  let v : State := t⁻¹ • (q-u)
  have heq : q-u = t • v := (smul_inv_smul₀ ht.ne' _).symm
  have hv : ‖v‖ = 1 := by
    rw [show v = t⁻¹ • (q-u) from rfl,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr ht)]
    exact inv_mul_cancel₀ ht.ne'
  obtain ⟨hd,hj⟩ := chord hq' hu' ht heq
  obtain ⟨hi,hp⟩ := hdir q hq u hu v hv hd hj
  rw [heq,B_scaled,dB_scaled]
  constructor
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (sub_pos.mp hi).le (sq_nonneg t)
  · intro hb
    rcases hp with hb'|hn
    · exact False.elim ((mul_pos (sq_pos_of_pos ht) hb').not_ge hb)
    · rw [dist_eq_norm,dist_eq_norm,proj_diff w q u v t heq,norm_smul,Real.norm_eq_abs,
        abs_of_pos ht]
      change δ*t ≤ t*‖proj w v‖
      rw [mul_comm δ]
      exact mul_le_mul_of_nonneg_left hn.le ht.le

lemma Patch.graph (p : Patch w U c δ) (hw : Regular w)
    {f g : ℝ → State} (h : Path f) (k : Path g) (a : ℝ)
    (hf : ∀ t ≥ a, f t ∈ U) (hg : ∀ t ≥ a, g t ∈ U) :
    δ * dist (f a) (g a) ≤ dist (proj w (f a)) (proj w (g a)) := by
  have H (t : ℝ) (ht : a ≤ t) := p.bounds (f t) (hf t ht) (h.stays t)
    (g t) (hg t ht) (k.stays t)
  apply (H a le_rfl).2
  obtain ⟨C,hC⟩ := B_bound c
  exact rise_bound (a := a) (u := fun s => B c (f s-g s))
    (v := fun s => dB c (f s) (g s) (f s-g s)) (energy h k c) hw.pos (fun t ht => (H t ht).1)
    ⟨C,fun t _ => hC _ (h.stays t) _ (k.stays t)⟩

end BianchiPast
