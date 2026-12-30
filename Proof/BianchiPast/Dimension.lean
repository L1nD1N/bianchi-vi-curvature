module
public import BianchiPast.Graph
public import Mathlib.Topology.MetricSpace.HausdorffDimension

@[expose] public section

/-! # Dimension of a set captured at a fixed time -/
noncomputable section
namespace BianchiPast
open BianchiZero Set Filter Metric
open scoped Topology NNReal


def captured (U : Set State) (a : ℝ) : Set State :=
  {q | ∃ f, Path f ∧ f 0 = q ∧ ∀ t ≥ a, f t ∈ U}

lemma dim_of_inverse {s : Set State} {C : ℝ≥0} {g : s → Fin 2 → ℝ}
    (h : AntilipschitzWith C g) : dimH s ≤ 2 := by
  have he : dimH (univ : Set s) = dimH s := by
    simpa using (isometry_subtype_coe (s := s)).dimH_image (univ : Set s) |>.symm
  calc
    dimH s = dimH (univ : Set s) := he.symm
    _ ≤ dimH (g '' univ) := h.le_dimH_image _
    _ ≤ dimH (univ : Set (Fin 2 → ℝ)) := dimH_mono (subset_univ _)
    _ = 2 := by simpa using Real.dimH_univ_pi_fin 2

lemma Patch.dimension {w : State} {U : Set State} {c δ : ℝ}
    (p : Patch w U c δ) (hw : Regular w) (a : ℝ) : dimH (captured U a) ≤ 2 := by
  have H (q : captured U a) : ∃ f, Path f ∧ f 0 = q.val ∧ ∀ t ≥ a, f t ∈ U := q.property
  choose f hf he ht using H
  obtain ⟨C,hC,hgrow⟩ := growth (-a)
  have hδ := p.positive
  let k : ℝ≥0 := ⟨C/δ,(div_pos hC hδ).le⟩
  apply dim_of_inverse (C := k) (g := fun q => proj w (f q a))
  apply AntilipschitzWith.of_le_mul_dist
  intro q u
  have heq := hgrow _ _ ((hf q).shift a) ((hf u).shift a)
  simp only [add_neg_cancel,add_zero,he] at heq
  have hp := p.graph hw (hf q) (hf u) a (ht q) (ht u)
  change dist q.val u.val ≤ C/δ * dist (proj w (f q a)) (proj w (f u a))
  refine heq.trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hδ, mul_assoc, mul_comm _ δ]
  exact mul_le_mul_of_nonneg_left hp hC.le

def approaching : Set State := {q | ∃ f, Path f ∧ f 0 = q ∧ WaveLimit f}

lemma approaching_dim : dimH approaching ≤ 2 := by
  let T := {w : State | Regular w}
  have hw (w : T) : ∃ U c δ, Patch w.val U c δ := Regular.patch w.property
  choose U c δ hp using hw
  have hcover : T ⊆ ⋃ w : T, U w := fun w h => mem_iUnion.mpr ⟨⟨w,h⟩,(hp ⟨w,h⟩).center⟩
  obtain ⟨r,hr,hc⟩ := (HereditarilyLindelofSpace.isLindelof T).elim_countable_subcover
    U (fun w => (hp w).opened) hcover
  have hs : approaching ⊆ ⋃ w ∈ r, ⋃ n : ℕ, captured (U w) (n:ℝ) := by
    rintro q ⟨f,hf,he,u,hu,hu',ha,hl⟩
    obtain ⟨w,huw⟩ := mem_iUnion.mp (hc (show u ∈ T from ⟨hu,hu',ha⟩))
    obtain ⟨hw',hmem⟩ := mem_iUnion.mp huw
    obtain ⟨a,ht⟩ := eventually_atTop.1 (hl.eventually ((hp w).opened.mem_nhds hmem))
    obtain ⟨n,hn⟩ := exists_nat_gt a
    refine mem_iUnion.mpr ⟨w,mem_iUnion.mpr ⟨hw',mem_iUnion.mpr ⟨n,?_⟩⟩⟩
    exact ⟨f,hf,he,fun t ht' => ht t (hn.le.trans ht')⟩
  refine (dimH_mono hs).trans ?_
  rw [dimH_bUnion hr]
  refine iSup_le fun w => iSup_le fun _ => ?_
  rw [dimH_iUnion]
  exact iSup_le fun n => (hp w).dimension w.property n

end BianchiPast
