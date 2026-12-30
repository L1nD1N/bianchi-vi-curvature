module
public import BianchiZero.Chart

@[expose] public section

/-! # Rigidity at a constant positive ratio -/
noncomputable section
namespace BianchiZero
open Filter Topology Set Cert Polynomial

def zRat (x t : ℝ) : ℝ := -(4*t+3)*x/(2*t)
def dRat (x t : ℝ) : ℝ := ((8*t^2+18*t+9)*x^2-8*t^2)/(4*t^2*(2*t+1))

def quartic (t : ℝ) : ℝ[X] :=
  (C (t+1) * X + C t) *
  (C (16*t^4+156*t^3+384*t^2+351*t+108)*X^3 -
   C (16*t^4+112*t^3+192*t^2+90*t)*X^2 -
   C (80*t^4+248*t^3+144*t^2)*X + C (96*t^4+128*t^3))

lemma quartic_nonzero {t : ℝ} (ht : 0 < t) : quartic t ≠ 0 := by
  intro h
  have hh := congrArg (eval (0 : ℝ)) h
  simp [quartic] at hh
  have : 0 < t * (96*t^4+128*t^3) := by positivity
  exact this.ne' (by simpa using hh)

set_option maxHeartbeats 3200000 in
lemma quartic_eval {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (4*t+3) * eval x (quartic t) =
      8*t^4*(2*t+1)^2 * curv x (zRat x t) (x^2/(4*t)) (t*dRat x t) (dRat x t) := by
  simp only [quartic, eval_mul, eval_C, eval_X, eval_add, eval_sub, eval_pow]
  unfold zRat dRat curv
  field_simp
  ring

lemma dRat_eq {x d t : ℝ} (ht : 0 < t)
    (h : -(4*t+3)*fx x (x^2/(4*t)) (t*d) d -
      2*t*fz x (zRat x t) (x^2/(4*t)) (t*d) d = 0) : d = dRat x t := by
  have he : -(4*t+3)*fx x (x^2/(4*t)) (t*d) d -
      2*t*fz x (zRat x t) (x^2/(4*t)) (t*d) d = -6*t*(2*t+1)*(d-dRat x t) := by
    unfold fx fz energy zRat dRat
    field_simp
    ring
  rw [he] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by
    have : -6*t*(2*t+1) < 0 := by
      have hh : 0 < 6*t*(2*t+1) := by positivity
      linarith
    exact this.ne))

lemma stationary_ratio {x t d : ℝ} (ht : 0 < t) (hx : x ≠ -4) (hd : 0 < d)
    (h1 : fx x (x^2/(4*t)) (t*d) d = 0)
    (h2 : fd (zRat x t) (t*d) d = 0) : (1+t)*x = -t := by
  unfold fd at h2
  have he := (mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hd.ne')).resolve_left
    (by norm_num)
  have he' : d = (2-zRat x t)/(2*(1+t)) := by
    field_simp; linarith
  rw [he'] at h1
  have eq : fx x (x^2/(4*t)) (t*((2-zRat x t)/(2*(1+t)))) ((2-zRat x t)/(2*(1+t))) =
      2*(x+4)*((1+t)*x+t)/(1+t) := by
    unfold fx zRat
    field_simp
    ring
  rw [eq] at h1
  have h3 := (div_eq_zero_iff.mp h1).resolve_right (by positivity)
  have h4 := (mul_eq_zero.mp h3).resolve_left (by
    exact mul_ne_zero (by norm_num) (by intro h; exact hx (by linarith only [h])))
  linarith only [h4]

namespace Motion
variable {x z v w d : ℝ → ℝ} (m : Motion x z v w d)
include m

lemma lower_x (s : ℝ) : x s ≠ -4 := by
  have h := m.hu s
  unfold energy at h
  nlinarith [sq_nonneg (x s+2*z s), m.hv s, m.hw s, m.hd s]

variable (h : ∀ y, curv (x y) (z y) (v y) (w y) (d y) = 0)
include h

lemma chart_values {s : ℝ} (hw : 0 < w s) (hd : 0 < d s) {t : ℝ}
    (ht : (w/d) s = t) :
    z s = zRat (x s) t ∧ d s = dRat (x s) t ∧ (quartic t).IsRoot (x s) := by
  have hp : 0 < t := ht ▸ (show 0 < (w/d) s from div_pos hw hd)
  have hw' : w s = t*d s := (div_eq_iff hd.ne').mp ht
  have hv := m.vEq hw hd
  rw [ht] at hv
  have hvt : ∀ᶠ y in 𝓝 s, -(4*t+3)*x y - 2*t*z y = 0 := by
    filter_upwards [m.near hw hd, m.ratio_const h hw hd] with y hy he
    have hh := m.vt_zero h hy.1 hy.2
    rw [he, ht] at hh
    exact hh
  have hz : z s = zRat (x s) t := by
    unfold zRat
    field_simp
    linarith only [hvt.self_of_nhds]
  have hl := (((m.dx s).const_mul (-(4*t+3))).sub ((m.dz s).const_mul (2*t))).unique
    ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hvt)
  rw [hv,hw',hz] at hl
  have hde := dRat_eq hp hl
  refine ⟨hz,hde,?_⟩
  have h0 := h s
  rw [hz,hv,hw',hde] at h0
  have hh := quartic_eval hp (x s)
  rw [h0,mul_zero] at hh
  exact (mul_eq_zero.mp hh).resolve_left (by positivity)

theorem wave {s : ℝ} (hw : 0 < w s) (hd : 0 < d s) :
    -1 ≤ x s ∧ x s ≤ 0 ∧ 2*z s = 3-x s ∧ 4*d s = (1+x s)^2 ∧
      4*w s = -x s*(1+x s) ∧ v s = w s := by
  let t := (w/d) s
  have ht : 0 < t := div_pos hw hd
  have hw' : w s = t*d s := (div_eq_iff hd.ne').mp rfl
  have hv : v s = (x s)^2/(4*t) := m.vEq hw hd
  have hc : ∀ᶠ y in 𝓝 s, z y = zRat (x y) t ∧ d y = dRat (x y) t ∧
      (quartic t).IsRoot (x y) := by
    filter_upwards [m.near hw hd, m.ratio_const h hw hd] with y hy he
    exact m.chart_values h hy.1 hy.2 he
  obtain ⟨hz,hde,_⟩ := hc.self_of_nhds
  have hxx := finiteValues (m.dx s).continuousAt
    (finite_setOfPred_isRoot (quartic_nonzero ht)) (hc.mono fun _ hy => hy.2.2)
  have h1 := locallyZero (m.dx s) hxx
  have h2 := locallyZero (m.dd s) (by
    filter_upwards [hc,hxx] with y hy he
    rw [hy.2.1,he,hde])
  rw [hv,hw'] at h1
  rw [hw',hz] at h2
  have hh := stationary_ratio ht (m.lower_x s) hd h1 h2
  have hx : x s = -t / (1+t) := by field_simp; linarith only [hh]
  rw [hv,hw',hz,hde,hx]
  unfold zRat dRat
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · field_simp; linarith
  · field_simp; linarith
  all_goals field_simp; ring

end Motion
end BianchiZero
