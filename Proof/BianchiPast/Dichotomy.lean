module
public import BianchiPast.Converge
public import BianchiPast.Source

@[expose] public section

/-! # Complete dichotomy for asymptotically vanishing normalized curvature -/
noncomputable section
namespace BianchiPast
open BianchiZero Set Filter Metric
open scoped Topology NNReal


variable {f : ℝ → State} {q : State}

lemma I_zero (hi : I q ≤ 0) : U q = 0 ∧ W q = 0 := by
  unfold I at hi
  have hs := sq_nonneg (U q+3*W q)
  constructor <;> apply sq_eq_zero_iff.mp <;>
    nlinarith only [hi, hs, sq_nonneg (U q), sq_nonneg (W q)]

lemma Approach.rt_only (h : Approach f) (ht : ∀ q, Acc f q → RobinsonTrautman q) :
    RobinsonTrautman (f 0) := by
  have hH : Tendsto (fun s => H (f s)) atTop (𝓝 0) := by
    refine h.toPath.lim_val (by unfold H; fun_prop) ?_
    intro p hp
    obtain ⟨_,_,hb,hn,_⟩ := ht p hp
    simp [H,hb,hn]
  have hI : Tendsto (fun s => I (f s)) atTop (𝓝 0) := by
    refine h.toPath.lim_val (by unfold I U W; fun_prop) ?_
    intro p hp
    obtain ⟨_,hz,_,_,ha,_⟩ := ht p hp
    norm_num [I,U,W,show p 1 = 2/3 by linarith, show p 5^2 = 2/3 by linarith]
  have hnb := h.toPath.tail (P := fun q => |q 5| ≤ 1 ∧ 0 ≤ dH q ∧
      4 ≤ iU q ∧ 25 ≤ iW q ∧ |iC q| ≤ 18) fun q hq => rtInterior (ht q hq)
  have hc := le_of_rising_limit h.toPath.H' (hnb.mono fun _ t => t.2.1) hH
  have hx : ∀ᶠ t in atTop, f t 0 = 0 ∧ f t 3 = 0 ∧ f t 4 = 0 ∧ 0 ≤ dI (f t) := by
    filter_upwards [hnb,hc] with t hn hh
    obtain ⟨ha,_,hu,hw,hi⟩ := hn
    obtain ⟨hb,hN⟩ := H_zero ha hh
    have hj := (h.stays t).2
    have hx : f t 0 = 0 := by
      simpa [codazzi,hb,(h.toPath.sector h.start t).2.1.ne'] using hj
    exact ⟨hx,hb,hN,source_I (h.stays t) hx hb hN hu hw hi⟩
  have hi := le_of_rising_limit h.toPath.I' (hx.mono fun _ t => t.2.2.2) hI
  obtain ⟨t,⟨he,hb,hn,_⟩,hl⟩ := (hx.and hi).exists
  obtain ⟨hu,hw⟩ := I_zero hl
  unfold U at hu
  unfold W at hw
  have hz : 3*f t 1 = 2 := by linarith
  have ha : 3*f t 5^2 = 2 := by linarith
  have eq := (stationary_rt (h.stays t) he hz (by simp [hb]) (by simp [hn]) ha).1
  have hfix : IsOrbit (fun _ => f t) := fun s => eq.symm ▸ hasDerivAt_const s (f t)
  have heq : f 0 = f t := congrFun (h.ode.unique hfix (t := t) rfl) 0
  rw [heq]
  refine ⟨he,hz,hb,hn,ha,?_⟩
  have hg := (h.stays t).1
  simp [gauss,he,hb,hn,show f t 1 = 2/3 by linarith] at hg
  linarith

def Vanishes (f : ℝ → State) : Prop :=
  Tendsto (fun t => Frame.kretschmann (f t)) atTop (𝓝 0)

def WaveLimit (f : ℝ → State) : Prop :=
  ∃ p, p ∈ space ∧ Wave p ∧ 0 < p 5 ∧ Tendsto f atTop (𝓝 p)

lemma Path.normalize (h : Path f) : Vanishes f ↔
    Tendsto (fun t => normalizedK (f t)) atTop (𝓝 0) := by
  unfold Vanishes
  simp only [Frame.kretschmann_eq (h.stays _)]
  constructor
  · intro ht
    have hh := ht.const_mul (1/48 : ℝ)
    norm_num [← mul_assoc] at hh
    exact hh
  · intro ht
    simpa using ht.const_mul 48

theorem dichotomy (h : Path f) (hs : Sector (f 0)) :
    Vanishes f ↔ RobinsonTrautman (f 0) ∨ WaveLimit f := by
  rw [h.normalize]
  constructor
  · intro hk
    have hh := approach_of_tendsto h hs hk
    rcases hh.alternatives with h1|h2
    · exact Or.inr (ToWave.limit ⟨hh,h1⟩)
    · exact Or.inl (hh.rt_only h2)
  · rintro (hr|⟨p,hp,hw,_,hl⟩)
    · have he := (orbit_iff h.ode hs.1).mpr (.inr (.inr hr))
      simp only [he]
      exact tendsto_const_nhds
    · have he : normalizedK p = 0 := by
        obtain ⟨_,_,hz,hd,hn,hv,_⟩ := hw
        exact (stationary_wave hp hz hd hn hv).2
      exact he ▸ (normalizedK_continuous.continuousAt.tendsto.comp hl)

end BianchiPast
