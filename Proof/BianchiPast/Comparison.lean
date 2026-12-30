module
public import BianchiPast.Path

@[expose] public section

/-! # Scalar estimates on a tail and a one-way crossing test -/
noncomputable section
namespace BianchiPast
open BianchiZero Set Filter Metric
open scoped Topology NNReal


variable {u v : ℝ → ℝ} {a b k : ℝ}

lemma rising (h : ∀ t, HasDerivAt u (v t) t) (hd : ∀ t ≥ a, 0 ≤ v t) :
    MonotoneOn u (Ici a) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici a)
    (continuous_iff_continuousAt.mpr fun t => (h t).continuousAt).continuousOn
    (fun t _ => (h t).differentiableAt.differentiableWithinAt)
  intro t ht
  rw [(h t).deriv]
  exact hd t (interior_subset ht)

lemma le_of_rising_limit (h : ∀ t, HasDerivAt u (v t) t)
    (hd : ∀ᶠ t in atTop, 0 ≤ v t) (hl : Tendsto u atTop (𝓝 b)) :
    ∀ᶠ t in atTop, u t ≤ b := by
  obtain ⟨s,hs⟩ := eventually_atTop.1 hd
  refine eventually_atTop.2 ⟨s,fun t ht => le_of_tendsto_of_tendsto tendsto_const_nhds hl ?_⟩
  exact (eventually_ge_atTop t).mono fun y hy => rising h hs ht (ht.trans hy) hy

lemma mono_tail (h : ∀ t, HasDerivAt u (v t) t)
    (hd : ∀ᶠ t in atTop, 0 ≤ v t) : ∃ s, MonotoneOn u (Ici s) := by
  obtain ⟨s,hs⟩ := eventually_atTop.1 hd
  exact ⟨s,rising h hs⟩

lemma rise_bound (h : ∀ t, HasDerivAt u (v t) t) (hk : 0 < k)
    (hd : ∀ t ≥ a, k * u t ≤ v t) (hu : ∃ M, ∀ t ≥ a, u t ≤ M) :
    u a ≤ 0 := by
  obtain ⟨M,hM⟩ := hu
  have H (t : ℝ) : HasDerivAt (fun s => Real.exp (-k*s) * u s)
      (Real.exp (-k*t) * (v t - k*u t)) t := by
    convert (((hasDerivAt_id' t).const_mul (-k)).exp.mul (h t)) using 1
    ring
  have hm := rising H (a := a) (fun t ht =>
    mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hd t ht)))
  have he : Tendsto (fun t => Real.exp (-k*t)*M) atTop (𝓝 0) := by
    have hh := Real.tendsto_exp_atBot.comp
      (tendsto_id.atTop_mul_const_of_neg (neg_neg_of_pos hk))
    simpa [Function.comp_def,mul_comm] using hh.mul_const M
  have hc : Real.exp (-k*a)*u a ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds he
      ((eventually_ge_atTop a).mono fun t ht =>
       (hm (le_refl a) ht ht).trans (mul_le_mul_of_nonneg_left (hM t ht) (Real.exp_pos _).le))
  exact nonpos_of_mul_nonpos_right hc (Real.exp_pos _)

lemma no_downcross (h : ∀ t, HasDerivAt u (v t) t)
    (hd : ∀ᶠ t in atTop, u t = k → 0 < v t)
    (hh : ∃ᶠ t in atTop, k < u t) (hl : ∃ᶠ t in atTop, u t < k) : False := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp hd
  obtain ⟨s,hs,h1⟩ := frequently_atTop.mp hh T
  obtain ⟨t,ht,h2⟩ := frequently_atTop.mp hl s
  have hc : Continuous u := continuous_iff_continuousAt.mpr fun t => (h t).continuousAt
  obtain ⟨w,hw⟩ := (isCompact_Icc.inter_right (isClosed_le continuous_const hc) :
    IsCompact (Icc s t ∩ {y | k ≤ u y})).exists_isGreatest ⟨s,⟨le_rfl,ht⟩,h1.le⟩
  have hwt : w < t := hw.1.1.2.lt_of_ne (by
    rintro rfl
    exact h2.not_ge hw.1.2)
  have he : ∃ᶠ y in 𝓝[>] w, k ≤ u y := by
    rcases (show k ≤ u w from hw.1.2).eq_or_lt with he|hlt
    · have hp := hT w (hs.trans hw.1.1.1) he.symm
      have hh := ((h w).tendsto_slope.mono_left (nhdsGT_le_nhdsNE w)).eventually
        (lt_mem_nhds hp)
      apply Eventually.frequently
      filter_upwards [hh,self_mem_nhdsWithin] with y hy hyw
      rw [slope_def_field] at hy
      have hwy : w < y := hyw
      have hpos := (div_pos_iff_of_pos_right (sub_pos.mpr hwy)).mp hy
      exact he.le.trans (sub_pos.mp hpos).le
    · exact ((hc.continuousWithinAt (s := Ioi w)).eventually
        (lt_mem_nhds hlt)).frequently.mono fun _ hy => le_of_lt hy
  obtain ⟨y,hy,hyw,hyt⟩ := (he.and_eventually (Eventually.and self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hwt)))).exists
  have hwy : w < y := hyw
  exact hwy.not_ge (hw.2 ⟨⟨hw.1.1.1.trans hwy.le,le_of_lt hyt⟩,hy⟩)

lemma Path.one_level {f : ℝ → State} (hf : Path f)
    {V W : State → ℝ} (cv : Continuous V) (cw : Continuous W)
    (dh : ∀ t, HasDerivAt (fun s => V (f s)) (W (f t)) t)
    {S : Set ℝ} (fin : S.Finite)
    (good : ∀ p, Acc f p → V p ∈ S ∨ 0 < W p)
    {p q : State} (hp : Acc f p) (hq : Acc f q) : V p = V q := by
  suffices hh : ∀ x y, Acc f x → Acc f y → V x ≤ V y from
    le_antisymm (hh _ _ hp hq) (hh _ _ hq hp)
  intro x y hx hy
  by_contra! h
  obtain ⟨k,⟨hyk,hkx⟩,hkn⟩ := (Set.Ioo_infinite h).exists_notMem_finite fin
  have hc : ∀ᶠ t in atTop, V (f t) = k → 0 < W (f t) := by
    apply hf.tail (P := fun z => V z = k → 0 < W z)
    intro z hz
    by_cases hzk : V z = k
    · have hpos := (good z hz).resolve_left (hzk.symm ▸ hkn)
      exact (cw.continuousAt.eventually (lt_mem_nhds hpos)).mono fun u hu _ => hu
    · exact (cv.continuousAt.eventually_ne hzk).mono fun u hu he => (hu he).elim
  exact no_downcross dh hc (MapClusterPt.frequently hx
    (cv.continuousAt.eventually (lt_mem_nhds hkx)))
    (MapClusterPt.frequently hy (cv.continuousAt.eventually (gt_mem_nhds hyk)))

end BianchiPast
