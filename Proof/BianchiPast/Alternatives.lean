module
public import BianchiPast.Selection

@[expose] public section

/-! # Eliminating the two other Taub levels -/
noncomputable section
namespace BianchiPast
open BianchiZero Set Filter Metric
open scoped Topology NNReal


variable {f : ℝ → State}

lemma bsquare (q : State) (h : q ∈ space) :
    2*(q 3)^1*field q 3 =
      2*(2*radial q+2*q 0+q 1)*q 3^2 + 4*q 0*q 5^2 := by
  have H := h.2
  unfold codazzi at H
  simp [field]
  linear_combination -4*q 5*H

lemma Approach.not_t1 (h : Approach f) (ht : ∀ q, Acc f q → T1 q) : False := by
  have hh : ∀ᶠ t in atTop, 0 < f t 0 ∧ 1 < 2*radial (f t)+2*f t 0+f t 1 := by
    refine h.toPath.tail (P := fun q => 0 < q 0 ∧ 1 < 2*radial q+2*q 0+q 1) ?_
    intro q hq
    obtain ⟨hx,hz,ha,hn⟩ := ht q hq
    have hc : Continuous (fun q : State => 2*radial q+2*q 0+q 1) := by unfold radial; fun_prop
    exact ((show Continuous (fun q : State => q 0) from continuous_apply 0).continuousAt.eventually
      (lt_mem_nhds (show 0 < q 0 by linarith))).and
      (hc.continuousAt.eventually (lt_mem_nhds (show 1 < 2*radial q+2*q 0+q 1 by
        norm_num [radial,hx,hz,ha,hn])))
  obtain ⟨a,ha⟩ := eventually_atTop.mp hh
  have ht0 : (f a 3)^2 ≤ 0 := by
    refine rise_bound (u := fun t => (f t 3)^2)
      (v := fun t => 2*(f t 3)^1*field (f t) 3)
      (fun t => (h.toPath.at_i t 3).pow 2) (k := 1) one_pos ?_ ⟨4,?_⟩
    · intro t hta
      rw [bsquare _ (h.stays t)]
      obtain ⟨h1,h2⟩ := ha t hta
      nlinarith only [mul_nonneg h1.le (sq_nonneg (f t 5)),
        mul_nonneg (sub_nonneg.mpr h2.le) (sq_nonneg (f t 3)),sq_nonneg (f t 3)]
    · intro t _
      obtain ⟨hl,hu⟩ := abs_le.mp (coord _ (h.stays t) 3)
      nlinarith
  have he := (h.stays a).2
  have hb : f a 3 = 0 := sq_eq_zero_iff.mp (le_antisymm ht0 (sq_nonneg _))
  simp [codazzi,hb] at he
  exact (mul_pos (ha a le_rfl).1 (h.toPath.sector h.start a).2.1).ne'
    (mul_eq_zero.mpr he)

lemma Approach.not_t2 (h : Approach f) (ht : ∀ q, Acc f q → T2 q) : False := by
  have hh : ∀ᶠ t in atTop, 1 < K (f t) := by
    refine h.toPath.tail (P := fun q => 1 < K q) ?_
    intro q hq
    obtain ⟨hx,hz,ha,hn⟩ := ht q hq
    exact ck.continuousAt.eventually (lt_mem_nhds (show 1 < K q by
        norm_num [K,radial,hx,hz,ha,hn]))
  obtain ⟨a,ha⟩ := eventually_atTop.mp hh
  apply (h.toPath.sector h.start a).2.2.not_ge
  refine rise_bound (u := fun t => f t 2) h.toPath.R' (k := 1) one_pos ?_
    ⟨2,fun t _ => (abs_le.mp (coord _ (h.stays t) 2)).2⟩
  exact fun t ht => mul_le_mul_of_nonneg_right (ha t ht).le (h.toPath.sector h.start t).2.2.le

lemma Approach.alternatives (h : Approach f) :
    (∀ q, Acc f q → Wave q) ∨ (∀ q, Acc f q → RobinsonTrautman q) := by
  have gt := rtLevel_gt
  have n1 (q) (hq : Acc f q) : ¬ T1 q := by
    intro ht
    apply h.not_t1
    intro p hp
    have he := (h.same hp hq).trans (t1_level ht)
    rcases h.equilibria hp with hh|hh|hh|hh
    · exact hh
    · linarith [t2_level hh]
    · linarith [(wave_info (h.a_nonneg hp) hh).2.2.2.2]
    · linarith [rt_info (h.a_nonneg hp) hh]
  have n2 (q) (hq : Acc f q) : ¬ T2 q := by
    intro ht
    apply h.not_t2
    intro p hp
    have he := (h.same hp hq).trans (t2_level ht)
    rcases (h.equilibria hp).resolve_left (n1 p hp) with hh|hh|hh
    · exact hh
    · linarith [(wave_info (h.a_nonneg hp) hh).2.2.2.2]
    · linarith [rt_info (h.a_nonneg hp) hh]
  by_cases hw : ∀ q, Acc f q → Wave q
  · exact Or.inl hw
  push Not at hw
  obtain ⟨q,hq,hn⟩ := hw
  have hr := (((h.equilibria hq).resolve_left (n1 q hq)).resolve_left (n2 q hq)).resolve_left hn
  right
  intro p hp
  rcases ((h.equilibria hp).resolve_left (n1 p hp)).resolve_left (n2 p hp) with w|r
  · linarith [(wave_info (h.a_nonneg hp) w).2.2.2.2,rt_info (h.a_nonneg hq) hr,h.same hp hq]
  · exact r

end BianchiPast
