module
public import BianchiPast.Coordinates
public import BianchiPast.Comparison
public import BianchiZero

@[expose] public section

/-! # Reducing all accumulation sets to four equilibrium levels -/
noncomputable section
namespace BianchiPast
open BianchiZero Set Filter Metric
open scoped Topology NNReal


structure Approach (f : ℝ → State) : Prop extends Path f where
  start : Sector (f 0)
  list : ∀ q, Acc f q → Catalogue q

def rtLevel : ℝ := 2/3 + 3*Real.sqrt (2/3)
def exceptionalLevels : Set ℝ := {-3,0,3,rtLevel}

lemma rtLevel_gt : 3 < rtLevel := by
  have hh := Real.sq_sqrt (show (0:ℝ) ≤ 2/3 by norm_num)
  have hn := Real.sqrt_nonneg (2/3)
  unfold rtLevel
  nlinarith

lemma wave_info {q : State} (ha : 0 ≤ q 5) (hw : Wave q) :
    D q = 0 ∧ P q = 0 ∧ K q = q 5 - 3 ∧ q 5 ≤ 1/2 ∧ V q = 3 := by
  obtain ⟨hl,hu,hz,hd,hn,hv,hr⟩ := hw
  have he : 2*q 5 = 1+q 0 := by
    refine (sq_eq_sq₀ (by positivity) (by linarith only [hl])).mp ?_
    nlinarith only [hd]
  unfold D P K V radial
  refine ⟨by linarith only [he,hz], by linarith only [he,hz], ?_,
    by linarith only [he,hu], by linarith only [he,hz]⟩
  nlinarith only [he,hz,hd,hn]

lemma rt_info {q : State} (ha : 0 ≤ q 5) (hrt : RobinsonTrautman q) :
    V q = rtLevel := by
  obtain ⟨hx,hz,_,_,hd,_⟩ := hrt
  have he : q 5 = Real.sqrt (2/3) := by
    rw [← show q 5 ^ 2 = 2/3 by linarith,Real.sqrt_sq ha]
  unfold V rtLevel
  linarith

def T1 (q : State) : Prop := q 0 = 2 ∧ q 1 = -1 ∧ q 5 = 0 ∧ q 4 = 0
def T2 (q : State) : Prop := q 0 = -1 ∧ q 1 = -1 ∧ q 5 = 0 ∧ q 4 = 0

lemma flat_level {q : State} (h : q ∈ space) (hf : FlatFrame q) (hz : dV q ≤ 0) :
    T1 q ∨ T2 q ∨ Wave q := by
  obtain ⟨ha,hn,hor⟩ := hf
  have hg := h.1
  simp [dV,field,radial,hn,ha] at hz
  have hr : q 2 = 0 := by nlinarith [sq_nonneg (q 3)]
  have hb : q 3 = 0 := by nlinarith [sq_nonneg (q 2)]
  simp [gauss,ha,hn,hr,hb] at hg
  rcases hor with ⟨hx,_⟩|⟨hx,_⟩
  · have eq : (q 1+1)*(q 1-2) = 0 := by rw [hx] at hg; nlinarith
    rcases mul_eq_zero.mp eq with h1|h2
    · exact Or.inr (Or.inl ⟨hx,by linarith,ha,hn⟩)
    · right; right
      norm_num [Wave,hx,show q 1=2 by linarith,ha,hn,hr,hb]
  · have eq : (q 0+1)*(q 0-2) = 0 := by rw [hx] at hg; nlinarith
    rcases mul_eq_zero.mp eq with h1|h2
    · exact Or.inr (Or.inl ⟨by linarith,hx,ha,hn⟩)
    · exact Or.inl ⟨by linarith,hx,ha,hn⟩

lemma type_level {q : State} (h : q ∈ space) (hc : Catalogue q) (hd : dV q ≤ 0) :
    T1 q ∨ T2 q ∨ Wave q ∨ RobinsonTrautman q := by
  rcases hc with h1|h2
  · exact (flat_level h h1 hd).imp id fun t => t.imp id Or.inl
  · exact Or.inr (Or.inr h2)

lemma t1_level {q : State} (h : T1 q) : V q = -3 := by
  norm_num [V,h.1,h.2.1,h.2.2.1]

lemma t2_level {q : State} (h : T2 q) : V q = 0 := by
  norm_num [V,h.1,h.2.1,h.2.2.1]

variable {f : ℝ → State} {p q : State}

lemma approach_of_tendsto (h : Path f) (hs : Sector (f 0))
    (hk : Tendsto (fun t => normalizedK (f t)) atTop (𝓝 0)) :
    Approach f := by
  refine ⟨h,hs,?_⟩
  intro q hq
  obtain ⟨g,hg,he⟩ := path_through (h.limit_in hq)
  rw [← he, ← orbit_iff hg.ode (hg.stays 0)]
  have h0 : Acc f (g 0) := he.symm ▸ hq
  exact fun s => (Acc.along h hg h0 s).val normalizedK_continuous hk

lemma Approach.a_nonneg (h : Approach f) (hq : Acc f q) : 0 ≤ q 5 :=
  (isClosed_le continuous_const (continuous_apply 5) :
    IsClosed {q : State | 0 ≤ q 5}).mem_of_mapClusterPt hq
    (Eventually.of_forall fun t => (h.toPath.sector h.start t).2.1.le)

lemma Approach.same (h : Approach f) (hp : Acc f p) (hq : Acc f q) : V p = V q := by
  apply h.toPath.one_level cv cdv h.toPath.V'
    (show exceptionalLevels.Finite by unfold exceptionalLevels; simp) _ hp hq
  intro z hz
  rcases lt_or_ge 0 (dV z) with hpos|hle
  · exact Or.inr hpos
  left
  rcases type_level (h.toPath.limit_in hz) (h.list z hz) hle with h1|h2|h3|h4
  · simp [exceptionalLevels,t1_level h1]
  · simp [exceptionalLevels,t2_level h2]
  · simp [exceptionalLevels,(wave_info (h.a_nonneg hz) h3).2.2.2.2]
  · simp [exceptionalLevels,rt_info (h.a_nonneg hz) h4]

lemma Approach.equilibria (h : Approach f) (hp : Acc f p) :
    T1 p ∨ T2 p ∨ Wave p ∨ RobinsonTrautman p := by
  apply type_level (h.toPath.limit_in hp) (h.list p hp)
  obtain ⟨g,hg,he⟩ := path_through (h.toPath.limit_in hp)
  have h0 : Acc f (g 0) := he.symm ▸ hp
  have hv : (fun t => V (g t)) = fun _ : ℝ => V p :=
    funext fun t => h.same (Acc.along h.toPath hg h0 t) hp
  have H := hg.V' 0
  rw [hv,he] at H
  exact (H.unique (hasDerivAt_const _ _)).le

end BianchiPast
