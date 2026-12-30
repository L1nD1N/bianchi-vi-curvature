module
public import BianchiZero.Projection

@[expose] public section

/-! # The whole type I face, including moving frames -/
noncomputable section
namespace BianchiZero
open Set

def flatInvariant (x z v : ℝ) : ℝ := (2-x)*(x+1)^2+3*v*(z-x)

lemma Motion.flat {x z v w d : ℝ → ℝ} (m : Motion x z v w d)
    (hd : d 0 = 0) (hw : w 0 = 0) (s : ℝ) :
    curv (x s) (z s) (v s) (w s) (d s) = flatInvariant (x 0) (z 0) (v 0) := by
  have ed : ∀ t, d t = 0 := by
    refine fun t => scalar_zero isOpen_univ isPreconnected_univ (f := d)
      (b := fun y => 2*(-2+2*(w y+d y)+z y)) ?_ (fun y _ => m.dd y)
      (mem_univ _) hd t trivial
    intro y _
    have cw := (m.dw y).continuousAt
    have cd := (m.dd y).continuousAt
    have cz := (m.dz y).continuousAt
    fun_prop
  have ew : ∀ t, w t = 0 := by
    refine fun t => scalar_zero isOpen_univ isPreconnected_univ (f := w)
      (b := fun y => -4*(1-w y+x y)) ?_ ?_ (mem_univ _) hw t trivial
    · intro y _
      have cw := (m.dw y).continuousAt
      have cx := (m.dx y).continuousAt
      fun_prop
    · intro y _
      simpa only [fw, ed y, sub_zero, mul_zero] using m.dw y
  have hf : ∀ t, HasDerivAt (fun y => flatInvariant (x y) (z y) (v y)) 0 t := by
    intro t
    have dx := m.dx t
    have dz := m.dz t
    have dv := m.dv t
    have he := ((dx.const_sub 2).mul ((dx.add_const 1).pow 2)).add
      ((dv.const_mul 3).mul (dz.sub dx))
    convert he using 1
    · funext y; simp [flatInvariant]
    · simp [fx,fz,fv,ed,ew,energy]; ring
  have hh := is_const_of_deriv_eq_zero (fun t => (hf t).differentiableAt)
    (fun t => (hf t).deriv) s 0
  rw [← hh, ew, ed, curv, flatInvariant]
  ring

end BianchiZero
