module
public import BianchiPast.Trap

@[expose] public section

/-! # Convergence to one wave and exclusion of every rate of approach to T₃ -/
noncomputable section
namespace BianchiPast
open BianchiZero Set Filter Metric
open scoped Topology NNReal


variable {f : ℝ → State} {p q : State}

lemma same_monotone {u v : State → ℝ} (hc : Continuous u)
    (hu : ∀ t, HasDerivAt (fun s => u (f s)) (v (f t)) t)
    (hv : ∀ᶠ t in atTop, 0 ≤ v (f t))
    (hp : Acc f p) (hq : Acc f q) : u p = u q := by
  obtain ⟨s,hs⟩ := mono_tail hu hv
  suffices hh : ∀ x y, Acc f x → Acc f y → u x ≤ u y from
    le_antisymm (hh _ _ hp hq) (hh _ _ hq hp)
  intro x y hx hy
  by_contra! h
  obtain ⟨z,hyz,hzx⟩ := exists_between h
  obtain ⟨t,ht,htx⟩ := frequently_atTop.mp (MapClusterPt.frequently hx
    (hc.continuousAt.eventually (lt_mem_nhds hzx))) s
  obtain ⟨v,hv',hyv⟩ := frequently_atTop.mp (MapClusterPt.frequently hy
    (hc.continuousAt.eventually (gt_mem_nhds hyz))) t
  exact htx.not_ge ((hs ht (ht.trans hv') hv').trans (le_of_lt hyv))

lemma ToWave.a_pos (h : ToWave f) (hp : Acc f p) : 0 < p 5 := by
  let u := fun q : State => q 5 * Real.exp (-22*q 2)
  have hc : Continuous u := by unfold u; fun_prop
  have du (t : ℝ) : HasDerivAt (fun s => u (f s))
      (Real.exp (-22*f t 2) * (f t 5) *
        (E (f t) - D (f t) - 22*(K (f t)*f t 2))) t := by
    convert (h.toPath.A' t).mul (((h.toPath.R' t).const_mul (-22)).exp) using 1
    unfold dA
    ring
  obtain ⟨s,hs⟩ := eventually_atTop.mp h.trap
  have hm : MonotoneOn (fun t => u (f t)) (Ici s) := by
    apply rising du
    intro t ht
    obtain ⟨hk,hr,hd⟩ := hs t ht
    have hh := h.toPath.sector h.start t
    have hv := (slow_rates hh hr hd).1
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le hh.2.1.le)
      (by nlinarith only [hv,hh.2.2,mul_le_mul_of_nonneg_right hk hh.2.2.le])
  have ht : u (f s) ≤ u p :=
    (isClosed_le continuous_const hc : IsClosed {q | u (f s) ≤ u q}).mem_of_mapClusterPt hp
      ((eventually_ge_atTop s).mono fun t ht => hm le_rfl ht ht)
  have hl : 0 < u (f s) := mul_pos (h.toPath.sector h.start s).2.1 (Real.exp_pos _)
  exact pos_of_mul_pos_left (hl.trans_le ht) (Real.exp_pos _).le

lemma ToWave.a_eq (h : ToWave f) (hp : Acc f p) (hq : Acc f q) : p 5 = q 5 := by
  have hd (t : ℝ) := (h.toPath.A' t).sub ((h.toPath.R' t).const_mul 50)
  have hh : ∀ᶠ t in atTop, 0 ≤ dA (f t)-50*(K (f t)*f t 2) := by
    filter_upwards [h.trap] with t ht
    have hs := h.toPath.sector h.start t
    have hb := (slow_rates hs ht.2.1 ht.2.2).2.1
    nlinarith only [hb,hs.2.2,mul_le_mul_of_nonneg_right ht.1 hs.2.2.le]
  have he := same_monotone (u := fun q => q 5-50*q 2)
    (v := fun q => dA q-50*(K q*q 2)) (by fun_prop) hd hh hp hq
  simpa [(h.waves p hp).2.2.2.2.2.2,(h.waves q hq).2.2.2.2.2.2] using he

lemma ToWave.l_eq (h : ToWave f) (hp : Acc f p) (hq : Acc f q) : L p = L q := by
  have hd (t : ℝ) := (h.toPath.L' t).sub ((h.toPath.R' t).const_mul 150)
  have hh : ∀ᶠ t in atTop, 0 ≤ dL (f t)-150*(K (f t)*f t 2) := by
    filter_upwards [h.trap] with t ht
    have hs := h.toPath.sector h.start t
    have hb := (slow_rates hs ht.2.1 ht.2.2).2.2
    nlinarith only [hb,hs.2.2,mul_le_mul_of_nonneg_right ht.1 hs.2.2.le]
  have he := same_monotone (u := fun q => L q-150*q 2)
    (v := fun q => dL q-150*(K q*q 2)) (by fun_prop) hd hh hp hq
  simpa [(h.waves p hp).2.2.2.2.2.2,(h.waves q hq).2.2.2.2.2.2] using he

lemma ToWave.acc_unique (h : ToWave f) (hp : Acc f p) (hq : Acc f q) : p = q := by
  have hd := h.def_zero hp
  have he := h.def_zero hq
  obtain ⟨p1,p2,p3⟩ := zero_defect (h.toPath.limit_in hp) hd
  obtain ⟨q1,q2,q3⟩ := zero_defect (h.toPath.limit_in hq) he
  have ha := h.a_eq hp hq
  have hl := h.l_eq hp hq
  unfold D at hd he
  unfold P at p1 q1
  unfold M at p2 q2
  unfold L at hl
  ext i
  fin_cases i <;> norm_num <;> linarith

theorem ToWave.limit (h : ToWave f) :
    ∃ p, p ∈ space ∧ Wave p ∧ 0 < p 5 ∧ Tendsto f atTop (𝓝 p) := by
  obtain ⟨p,hp⟩ := h.toPath.has_acc
  exact ⟨p,h.toPath.limit_in hp,h.waves p hp,h.a_pos hp,
    space_compact.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall h.stays)
      (fun _ _ hq => h.acc_unique hq hp)⟩

end BianchiPast
