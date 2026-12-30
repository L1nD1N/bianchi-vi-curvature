module
public import BianchiPast.Alternatives

@[expose] public section

/-! # A uniform comparison all the way to the degenerate endpoint -/
noncomputable section
namespace BianchiPast
open BianchiZero Set Filter Metric
open scoped Topology NNReal


structure ToWave (f : ℝ → State) : Prop extends Approach f where
  waves : ∀ q, Acc f q → Wave q

variable {f : ℝ → State} {q : State}

lemma zero_defect (h : q ∈ space) (hd : D q = 0) :
    P q = 0 ∧ M q = 0 ∧ q 2 = 0 := by
  have hh := defect h
  rw [hd] at hh
  have hp := sq_nonneg (P q)
  have hm := sq_nonneg (M q)
  have hr := sq_nonneg (q 2)
  exact ⟨sq_eq_zero_iff.mp (by linarith),sq_eq_zero_iff.mp (by linarith),
    sq_eq_zero_iff.mp (by linarith)⟩

lemma ToWave.def_zero (h : ToWave f) (hq : Acc f q) : D q = 0 :=
  (wave_info (h.a_nonneg hq) (h.waves q hq)).1

lemma ToWave.trap (h : ToWave f) : ∀ᶠ t in atTop,
    K (f t) ≤ -2 ∧ f t 2 ≤ 1 ∧ D (f t) ≤ 2*(f t 2)^2 := by
  have hk : ∀ᶠ t in atTop, K (f t) ≤ -2 := by
    refine h.toPath.tail (P := fun q => K q ≤ -2) ?_
    intro p hp
    obtain ⟨_,_,he,hu,_⟩ := wave_info (h.a_nonneg hp) (h.waves p hp)
    exact (ck.continuousAt.eventually (gt_mem_nhds (show K p < -2 by linarith))).mono
      fun _ hh => le_of_lt hh
  have hr : Tendsto (fun t => f t 2) atTop (𝓝 0) :=
    h.toPath.lim_val (continuous_apply 2) (fun p hp => (h.waves p hp).2.2.2.2.2.2)
  have hd := h.toPath.lim_val cd (fun p hp => h.def_zero hp)
  have dl : Tendsto (fun t => D (f t)-2*(f t 2)^2) atTop (𝓝 0) := by
    simpa using hd.sub ((hr.pow 2).const_mul 2)
  have dd (t : ℝ) :=
    (h.toPath.D' t).sub (((h.toPath.R' t).pow 2).const_mul 2)
  have hn : ∀ᶠ t in atTop, 0 ≤ dD (f t) - 2*(2*(f t 2)^1*(K (f t)*f t 2)) := by
    filter_upwards [hk] with t ht
    have ha := (h.toPath.sector h.start t).2.1
    have hpos : 0 ≤ 2*radial (f t) + f t 5 := by unfold radial; positivity
    unfold dD
    nlinarith only [mul_nonneg hpos (Dpos (h.stays t)),sq_nonneg (f t 2),
      mul_le_mul_of_nonneg_right ht (sq_nonneg (f t 2))]
  filter_upwards [hk, hr.eventually (gt_mem_nhds zero_lt_one),
    le_of_rising_limit dd hn dl] with t ht ht' hu
  exact ⟨ht,le_of_lt ht',sub_nonpos.mp hu⟩

lemma small_vars (hq : Sector q) (hr : q 2 ≤ 1) (ht : D q ≤ 2*(q 2)^2) :
    |P q| ≤ 3*q 2 ∧ |M q| ≤ 2*q 2 ∧ |D q| ≤ 2*q 2 ∧ |L q| ≤ 4 := by
  have hd := defect hq.1
  have h := hq.2.2
  have hm := sq_nonneg (M q)
  have hp := sq_nonneg (P q)
  have hh := sq_nonneg (D q)
  refine ⟨?_,?_,?_,?_⟩
  · rw [← sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs]
    nlinarith
  · rw [← sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs]
    nlinarith
  · rw [abs_of_nonneg (Dpos hq.1)]
    nlinarith
  · exact (abs_add_le (q 3) (q 4)).trans (by linarith only [coord _ hq.1 3, coord _ hq.1 4])

lemma rate_small (hq : Sector q) (hr : q 2 ≤ 1) (ht : D q ≤ 2*(q 2)^2) :
    |E q| ≤ 20*q 2 := by
  obtain ⟨hp,hm,hd,hl⟩ := small_vars hq hr ht
  have ha := coord _ hq.1 5
  have h1 := mul_le_mul ha hp (abs_nonneg _) (by norm_num)
  have h2 := mul_le_mul ha hd (abs_nonneg _) (by norm_num)
  have h3 := mul_le_mul hl hm (abs_nonneg _) (by norm_num)
  have h4 := mul_le_mul hm (hm.trans (show 2*q 2 ≤ 2 by linarith)) (abs_nonneg _)
    (le_trans (abs_nonneg _) hm)
  rw [reducedE hq.1]
  refine (abs_add_le _ _).trans ?_
  apply le_trans (add_le_add_left (abs_sub _ _) _)
  have hm2 : |M q|^2 ≤ 4*q 2 := by nlinarith only [h4]
  have hsum := abs_sub (-q 5 * P q) (q 5 * D q / 2)
  simp only [abs_mul, abs_div, abs_neg, abs_of_pos (show (0:ℝ) < 2 by norm_num),
    abs_pow] at *
  linarith only [h1,h2,h3,hm2,hsum]

lemma slow_rates (hq : Sector q) (hr : q 2 ≤ 1) (ht : D q ≤ 2*(q 2)^2) :
    -(22*q 2) ≤ E q - D q ∧ -(50*q 2) ≤ dA q ∧ -(150*q 2) ≤ dL q := by
  obtain ⟨hp,hm,hd,hl⟩ := small_vars hq hr ht
  have he := rate_small hq hr ht
  have ha := coord _ hq.1 5
  have h := hq.2.2
  have h1 : |E q-D q| ≤ 22*q 2 := (abs_sub _ _).trans (by linarith)
  have h2 : |E q-D q/2| ≤ 21*q 2 := (abs_sub _ _).trans (by
    rw [abs_div,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    linarith)
  have h3 : |D q/2+7*q 5+2*P q| ≤ 21 := by
    apply (abs_add_le _ _).trans
    have h4 := abs_add_le (D q/2) (7*q 5)
    rw [abs_div,abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num),
      abs_of_pos (show (0:ℝ) < 7 by norm_num)] at h4
    rw [abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    linarith
  refine ⟨(abs_le.mp h1).1, (abs_le.mp ?_).1, (abs_le.mp ?_).1⟩
  · rw [dA,abs_mul]
    exact (mul_le_mul h1 ha (abs_nonneg _) (by positivity)).trans (by linarith)
  · unfold dL
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    have h4 := mul_le_mul h2 hl (abs_nonneg _) (by positivity)
    have h5 := mul_le_mul h3 hm (abs_nonneg _) (by norm_num)
    linarith only [h4,h5,h]

end BianchiPast
