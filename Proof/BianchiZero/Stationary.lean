module
public import BianchiZero.State

@[expose] public section

/-! # Exact signed representatives of the stationary components -/
noncomputable section
namespace BianchiZero

lemma wave_sign {x a b n : ℝ} (hc : 2*b*n+x*a = 0)
    (hd : a^2 = (1+x)^2/4) (hw : n^2 = -x*(1+x)/4) (hv : b^2 = n^2) :
    2*n*a = (1+x)*b := by
  apply sub_eq_zero.mp
  apply sq_eq_zero_iff.mp
  calc
    _ = 4*n^2*a^2 + 2*(1+x)*x*a^2 + (1+x)^2*b^2 := by
      linear_combination -2*(1+x)*a*hc
    _ = 0 := by rw [hv,hw,hd]; ring

theorem stationary_wave {q : State} (h : q ∈ space)
    (hz : 2*q 1 = 3-q 0) (hd : 4*q 5^2 = (1+q 0)^2)
    (hw : 4*q 4^2 = -q 0*(1+q 0)) (hv : q 3^2 = q 4^2) :
    field q = 0 ∧ normalizedK q = 0 := by
  have ez : q 1 = (3-q 0)/2 := by linarith only [hz]
  have ed : q 5^2 = (1+q 0)^2/4 := by linarith only [hd]
  have ew : q 4^2 = -q 0*(1+q 0)/4 := by linarith only [hw]
  have er : q 2^2 = 0 := by
    rw [← energy_eq h, energy, hv, ez, ed, ew]; ring
  have ec : 2*q 3*q 4+q 0*q 5 = 0 := h.2
  have e1 := wave_sign ec ed ew hv
  have e2 := wave_sign (x := q 0) (a := q 5) (b := q 4) (n := q 3)
    (by linear_combination ec) ed (hv.trans ew) hv.symm
  constructor
  · ext i
    fin_cases i <;> simp [field,radial,hv,ew,ez,ed,sq_eq_zero_iff.mp er]
    all_goals first | (left; ring1) | ring1 | linear_combination -2*e1 | linear_combination 3/2*e2
  · unfold normalizedK curv
    rw [hv,ew,ed,ez]
    ring

theorem stationary_rt {q : State} (h : q ∈ space)
    (hx : q 0 = 0) (hz : 3*q 1 = 2) (hv : q 3^2 = 0)
    (hw : q 4^2 = 0) (hd : 3*q 5^2 = 2) :
    field q = 0 ∧ normalizedK q = 0 := by
  have ez : q 1 = 2/3 := by linarith only [hz]
  have ed : q 5^2 = 2/3 := by linarith only [hd]
  have er : q 2^2 = 5/27 := by
    rw [← energy_eq h, energy, hx, hv, ez, ed, hw]; norm_num
  constructor
  · ext i
    fin_cases i <;> norm_num [field,radial,sq_eq_zero_iff.mp hv,
      sq_eq_zero_iff.mp hw,hx,ez,ed,er]
  · unfold normalizedK curv
    rw [hx,hv,hw,ed,ez]
    norm_num

end BianchiZero
