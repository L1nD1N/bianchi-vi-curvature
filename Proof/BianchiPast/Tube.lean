module
public import BianchiPast.Weight

@[expose] public section

/-! # From tangent inequalities to uniform bounds on constrained chords -/
noncomputable section
namespace BianchiPast
open BianchiZero Set Filter Metric
open scoped Topology NNReal


abbrev Params := ℝ × State × State

def usable (w : State) (c : ℝ) (p : Params) (v : State) : Prop :=
  gd p.2.1 p.2.2 v ≠ 0 ∨ gj p.2.1 p.2.2 v ≠ 0 ∨
    (0 < strict w c p.2.1 p.2.2 v ∧ (0 < B c v ∨ p.1 < ‖proj w v‖))

variable {w : State} {c : ℝ}

/-- Normalized secants only have to satisfy the two polynomial difference
equations. Neither a smooth extension of the chart to r = 0 nor a
tangent-bundle trivialization is assumed. -/
lemma along_sphere (hw : ∀ v ∈ dirs w, 0 < strict w c w w v ∧
    (0 < B c v ∨ 0 < ‖proj w v‖)) (v : State) (hv : v ∈ sphere (0:State) 1) :
    ∀ᶠ z : Params × State in 𝓝 ((0,w,w),v), usable w c z.1 z.2 := by
  let z₀ : Params × State := ((0,w,w),v)
  have hd : Continuous (fun z : Params × State => gd z.1.2.1 z.1.2.2 z.2) := by
    unfold gd j
    fun_prop
  have hj : Continuous (fun z : Params × State => gj z.1.2.1 z.1.2.2 z.2) := by
    unfold gj
    fun_prop
  by_cases h₁ : gd w w v = 0
  · by_cases h₂ : gj w w v = 0
    · obtain ⟨hs,hp⟩ := hw v ⟨by simpa [mem_sphere] using hv,h₁,h₂⟩
      have hf : Continuous (fun z : Params × State => strict w c z.1.2.1 z.1.2.2 z.2) :=
        cstrict w continuous_const (by fun_prop) (by fun_prop) continuous_snd
      have hi := continuousAt_const.eventually_lt (hf.continuousAt (x := z₀)) hs
      rcases hp with hb|hn
      · have hb' : Continuous (fun z : Params × State => B c z.2) := by fun_prop
        have hbs := continuousAt_const.eventually_lt (hb'.continuousAt (x := z₀)) hb
        filter_upwards [hi,hbs] with z h1 h2 using Or.inr (Or.inr ⟨h1,Or.inl h2⟩)
      · have hδ : Continuous (fun z : Params × State => z.1.1) := by fun_prop
        have hn' : Continuous (fun z : Params × State => ‖proj w z.2‖) :=
          ((cproj w).comp continuous_snd).norm
        have hns := (hδ.continuousAt (x := z₀)).eventually_lt hn'.continuousAt hn
        filter_upwards [hi,hns] with z h1 h2 using Or.inr (Or.inr ⟨h1,Or.inr h2⟩)
    · exact ((hj.continuousAt (x := z₀)).eventually_ne h₂).mono fun _ hz => Or.inr (Or.inl hz)
  · exact ((hd.continuousAt (x := z₀)).eventually_ne h₁).mono fun _ hz => Or.inl hz

lemma open_shrink {α : Type*} [TopologicalSpace α] {x : α} {s : Set α} (hs : s ∈ 𝓝 x) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ s :=
  ⟨interior s,isOpen_interior,mem_interior_iff_mem_nhds.mpr hs,interior_subset⟩

lemma Regular.tube (h : Regular w) : ∃ (c δ : ℝ) (U : Set State),
    0 < c ∧ 0 < δ ∧ IsOpen U ∧ w ∈ U ∧
    ∀ q ∈ U, ∀ u ∈ U, ∀ v : State, ‖v‖ = 1 → gd q u v = 0 → gj q u v = 0 →
      0 < strict w c q u v ∧ (0 < B c v ∨ δ < ‖proj w v‖) := by
  obtain ⟨c,hc,hw⟩ := h.weight
  have ht : ∀ᶠ p : Params in 𝓝 (0,w,w), ∀ v ∈ sphere (0:State) 1, usable w c p v :=
    (isCompact_sphere _ _).eventually_forall_of_forall_eventually
      (P := usable w c) (along_sphere hw)
  obtain ⟨R,hR,V,hV,hRV⟩ := mem_nhds_prod_iff.mp ht
  obtain ⟨U₁,h₁,U₂,h₂,hU⟩ := mem_nhds_prod_iff.mp hV
  obtain ⟨U,ho,hwU,hs⟩ := open_shrink (inter_mem h₁ h₂)
  obtain ⟨δ,hδ,hr⟩ := positive_near (p := fun d => d ∈ R) hR
  refine ⟨c,δ,U,hc,hδ,ho,hwU,?_⟩
  intro q hq u hu v hv hd hj
  have hp : (δ,q,u) ∈ R ×ˢ V := ⟨hr,hU ⟨(hs hq).1,(hs hu).2⟩⟩
  have hgood : usable w c (δ,q,u) v := hRV hp v (by simpa [mem_sphere] using hv)
  exact (hgood.resolve_left (not_not.mpr hd)).resolve_left (not_not.mpr hj)

end BianchiPast
