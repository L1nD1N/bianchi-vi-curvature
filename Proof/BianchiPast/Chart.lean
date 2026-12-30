module
public import BianchiPast.Dimension
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-! # A global smooth coordinate chart on the open sector -/
noncomputable section
namespace BianchiPast
open BianchiZero Set Filter Metric
open scoped Topology NNReal


abbrev Data4 := Fin 4 → ℝ
def indices : Fin 4 → Fin 6 := ![1,3,4,5]
def chart (q : State) : Data4 := q ∘ indices
def xVal (y : Data4) : ℝ := -2*y 1*y 2/y 3
def rSq (y : Data4) : ℝ :=
  1-(xVal y^2+xVal y*y 0+(y 0)^2)/3-(y 1)^2-(y 2)^2-(y 3)^2
def domain : Set Data4 := {y | 0 < y 3 ∧ 0 < rSq y}
def liftData (y : Data4) : State :=
  ![xVal y, y 0, Real.sqrt (rSq y), y 1, y 2, y 3]

lemma chart_lipschitz : LipschitzWith 1 chart := by
  apply LipschitzWith.of_dist_le_mul
  intro q u
  simp only [NNReal.coe_one,one_mul]
  exact (dist_pi_le_iff dist_nonneg).mpr (fun i => dist_le_pi_dist q u (indices i))

lemma project_lift (y : Data4) : chart (liftData y) = y := by
  funext i
  fin_cases i <;> rfl

lemma lift_sector {y : Data4} (h : y ∈ domain) : Sector (liftData y) := by
  refine ⟨⟨?_,?_⟩,h.1,Real.sqrt_pos_of_pos h.2⟩
  · simp [gauss,liftData,rSq]
    have hr := Real.sq_sqrt h.2.le
    unfold rSq at hr
    linear_combination 3*hr
  · simp [codazzi,liftData,xVal,h.1.ne']

lemma sector_chart {q : State} (h : Sector q) :
    chart q ∈ domain ∧ liftData (chart q) = q := by
  have hx : xVal (chart q) = q 0 := by
    change -2*q 3*q 4/q 5 = q 0
    rw [div_eq_iff h.2.1.ne']
    have hh := h.1.2
    unfold codazzi at hh
    linear_combination -hh
  have hr : rSq (chart q) = q 2 ^ 2 := by
    unfold rSq
    rw [hx]
    simp [chart,indices]
    have hg := h.1.1
    unfold gauss at hg
    linear_combination -hg/3
  refine ⟨⟨h.2.1,hr.symm ▸ sq_pos_of_pos h.2.2⟩,?_⟩
  unfold liftData
  rw [hr,hx,Real.sqrt_sq h.2.2.le]
  ext i
  fin_cases i <;> rfl

lemma smooth_x {y : Data4} (h : 0 < y 3) : ContDiffAt ℝ ⊤ xVal y := by
  unfold xVal
  fun_prop (disch := exact h.ne')

lemma smooth_r {y : Data4} (h : 0 < y 3) : ContDiffAt ℝ ⊤ rSq y := by
  have := smooth_x h
  unfold rSq
  fun_prop

lemma domain_open : IsOpen domain := by
  rw [isOpen_iff_mem_nhds]
  intro y h
  have ha : ContinuousAt (fun x : Data4 => x 3) y := (continuous_apply _).continuousAt
  exact inter_mem (ha.eventually (lt_mem_nhds h.1))
    ((smooth_r h.1).continuousAt.eventually (lt_mem_nhds h.2))

lemma lift_smooth : ContDiffOn ℝ ⊤ liftData domain := by
  intro y hy
  apply ContDiffAt.contDiffWithinAt
  have hx := smooth_x hy.1
  have hr := ContDiffAt.sqrt (smooth_r hy.1) hy.2.ne'
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact hx
  · exact contDiffAt_apply ℝ (fun _ : Fin 4 => ℝ) (0 : Fin 4) y
  · exact hr
  · exact contDiffAt_apply ℝ (fun _ : Fin 4 => ℝ) (1 : Fin 4) y
  · exact contDiffAt_apply ℝ (fun _ : Fin 4 => ℝ) (2 : Fin 4) y
  · exact contDiffAt_apply ℝ (fun _ : Fin 4 => ℝ) (3 : Fin 4) y

lemma domain_nonempty : domain.Nonempty := by
  refine ⟨![0,0,0,1/2],?_⟩
  norm_num [domain,rSq,xVal]

end BianchiPast
