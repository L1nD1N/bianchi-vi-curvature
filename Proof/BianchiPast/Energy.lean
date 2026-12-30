module
public import BianchiPast.Secants

@[expose] public section

/-! # Differentiating a quadratic form on pairs of solutions -/
noncomputable section
namespace BianchiPast
open BianchiZero Set Filter Metric
open scoped Topology NNReal


@[fun_prop] lemma cB (c : ℝ) : Continuous (B c) := by unfold B X Y; fun_prop

lemma energy {f g : ℝ → State} (h : Path f) (k : Path g) (c t : ℝ) :
    HasDerivAt (fun s => B c (f s - g s)) (dB c (f t) (g t) (f t - g t)) t := by
  have hp (s : ℝ) : P (f s - g s) = P (f s) - P (g s) := by simp [P]; ring
  have hm (s : ℝ) : M (f s - g s) = M (f s) - M (g s) := by simp [M]; ring
  have hl (s : ℝ) : L (f s - g s) = L (f s) - L (g s) := by simp [L]; ring
  obtain ⟨ep,em,ea,el,er⟩ := differences (f t) (g t)
  have ex := (((h.P' t).sub (k.P' t)).pow 2).add
    ((((h.M' t).sub (k.M' t)).pow 2).const_mul 3)
  have ey := ((((h.A' t).sub (k.A' t)).pow 2).add
    (((h.L' t).sub (k.L' t)).pow 2)).add (((h.R' t).sub (k.R' t)).pow 2)
  convert ex.sub (ey.const_mul c) using 1
  · ext s
    simp [B,X,Y,hp,hm,hl]
  · simp [dB,dX,dY,hp,hm,hl,ep,em,ea,el,er]
    ring

lemma B_bound (c : ℝ) : ∃ C, ∀ q ∈ space, ∀ u ∈ space, B c (q-u) ≤ C := by
  have hc : Continuous (fun z : State × State => B c (z.1-z.2)) := by fun_prop
  obtain ⟨C,hC⟩ := (space_compact.prod space_compact).bddAbove_image hc.continuousOn
  exact ⟨C,fun q hq u hu => hC ⟨(q,u),⟨hq,hu⟩,rfl⟩⟩

end BianchiPast
