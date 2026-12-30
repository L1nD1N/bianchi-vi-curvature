module
public import BianchiPast.Tangent
public import BianchiPast.Energy

@[expose] public section

/-! # Choosing a single cone on a compact set of tangent directions -/
noncomputable section
namespace BianchiPast
open BianchiZero Set Filter Metric
open scoped Topology NNReal


lemma cproj (w : State) : Continuous (proj w) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [proj] <;> fun_prop

lemma dirs_compact (w : State) : IsCompact (dirs w) := by
  have hc : IsCompact {v : State | ‖v‖ = 1} := by
    simpa [sphere,dist_zero_right] using isCompact_sphere (0 : State) 1
  exact hc.inter_right ((isClosed_eq (show Continuous (gd w w) by unfold gd j; fun_prop)
      continuous_const).inter
    (isClosed_eq (show Continuous (gj w w) by unfold gj; fun_prop) continuous_const))

lemma positive_near {p : ℝ → Prop} (h : ∀ᶠ a in 𝓝 0, p a) :
    ∃ a : ℝ, 0 < a ∧ p a := by
  exact (eventually_mem_nhdsWithin.and
    (h.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))).exists

variable {w : State}

lemma cdy {α : Type*} [TopologicalSpace α] {q u v : α → State}
    (hq : Continuous q) (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun x => dY (q x) (u x) (v x)) := by
  unfold dY sa sl sr se j
  fun_prop

lemma cdx {α : Type*} [TopologicalSpace α] {q u v : α → State}
    (hq : Continuous q) (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun x => dX (q x) (u x) (v x)) := by
  unfold dX sp sm se j radial
  fun_prop

def strict (w : State) (c : ℝ) (q u v : State) : ℝ :=
  dB c q u v - w 5 * B c v

lemma cstrict {α : Type*} [TopologicalSpace α] {q u v : α → State} {c : α → ℝ}
    (w : State) (hc : Continuous c) (hq : Continuous q) (hu : Continuous u)
    (hv : Continuous v) : Continuous (fun x => strict w (c x) (q x) (u x) (v x)) := by
  have h₁ := cdx hq hu hv
  have h₂ := cdy hq hu hv
  unfold strict dB B X Y
  fun_prop

def small (w : State) (c : ℝ) (v : State) : Prop :=
  (0 < w 5*Y v-dY w w v ∨ 0 < strict w c w w v) ∧ (0 < B c v ∨ 0 < ‖proj w v‖)

lemma Regular.small_at_zero (h : Regular w) (v : State) (hv : v ∈ dirs w) :
    ∀ᶠ z : ℝ × State in 𝓝 (0,v), small w z.1 z.2 := by
  have hi : Continuous (fun z : ℝ × State => strict w z.1 w w z.2) :=
    cstrict w continuous_fst continuous_const continuous_const continuous_snd
  have hb : Continuous (fun z : ℝ × State => B z.1 z.2) := by unfold B X Y; fun_prop
  have hy : Continuous (fun z : ℝ × State => w 5*Y z.2 - dY w w z.2) :=
    Continuous.sub (by unfold Y; fun_prop) (cdy continuous_const continuous_const continuous_snd)
  have hn : Continuous (fun z : ℝ × State => ‖proj w z.2‖) :=
    ((cproj w).comp continuous_snd).norm
  rcases (xpos v).eq_or_lt with he|hx
  · have h₁ := continuousAt_const.eventually_lt (hy.continuousAt (x := (0,v))) (h.stable hv he.symm)
    have h₂ := continuousAt_const.eventually_lt (hn.continuousAt (x := (0,v))) (h.projected hv he.symm)
    filter_upwards [h₁,h₂] with z h1 h2 using ⟨Or.inl h1,Or.inr h2⟩
  · have hs : 0 < strict w 0 w w v := by
      unfold strict dB B
      rw [h.expansion hv]
      nlinarith only [mul_pos h.pos hx]
    have h₁ := continuousAt_const.eventually_lt (hi.continuousAt (x := (0,v))) hs
    have h₂ := continuousAt_const.eventually_lt (hb.continuousAt (x := (0,v)))
      (show 0 < B 0 v by simpa [B] using hx)
    filter_upwards [h₁,h₂] with z h1 h2 using ⟨Or.inr h1,Or.inl h2⟩

lemma Regular.weight (h : Regular w) : ∃ c : ℝ, 0 < c ∧
    ∀ v ∈ dirs w, 0 < strict w c w w v ∧ (0 < B c v ∨ 0 < ‖proj w v‖) := by
  have hc : ∀ᶠ c in 𝓝 (0:ℝ), ∀ v ∈ dirs w, small w c v :=
    (dirs_compact w).eventually_forall_of_forall_eventually (P := small w) h.small_at_zero
  obtain ⟨c,hc0,hsmall⟩ := positive_near hc
  refine ⟨c,hc0,fun v hv => ⟨?_,(hsmall v hv).2⟩⟩
  rcases (hsmall v hv).1 with hy|hh
  · unfold strict dB B
    rw [h.expansion hv]
    nlinarith only [mul_nonneg h.pos.le (xpos v),mul_pos hc0 hy]
  · exact hh

end BianchiPast
