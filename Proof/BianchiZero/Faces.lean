module
public import BianchiZero.Interior

@[expose] public section

/-! # The two coordinate faces. No division at the corner. -/
noncomputable section
namespace BianchiZero
open Filter Topology Set Polynomial

def typeII (x w : ℝ) : ℝ :=
  12*w^2 + (-10*x^2+x+2)*w - x^3+3*x+2

def obstruction : ℝ[X] :=
  (X+1)*(1211*X^5+385*X^4-616*X^3-2416*X^2-1424*X-256)

lemma obstruction_nonzero : obstruction ≠ 0 := by
  intro h
  have hh := congrArg (eval (0 : ℝ)) h
  norm_num [obstruction] at hh

lemma typeII_root {x w : ℝ} (hf : typeII x w = 0)
    (hg : 48*w^2 - 40*w*x^2 - 125*w*x - 40*w + 17*x^3 + 6*x^2 - 3*x + 8 = 0) :
    obstruction.IsRoot x := by
  let A := 129*x+48
  let B := 21*x^3+6*x^2-15*x
  have h : B-A*w = 0 := by
    unfold A B
    unfold typeII at hf
    linear_combination hg - 4*hf
  have hit : (-18)*eval x obstruction =
      12*B^2 + (-10*x^2+x+2)*A*B+(-x^3+3*x+2)*A^2 := by
    simp [obstruction, A, B]
    ring
  apply (mul_eq_zero.mp (show (-18)*eval x obstruction = 0 by
    rw [hit,sub_eq_zero.mp h]
    unfold typeII at hf
    linear_combination A^2*hf)).resolve_left (by norm_num)

lemma typeII_deriv {x w : ℝ → ℝ} {s : ℝ}
    (hx : HasDerivAt x (fx (x s) 0 (w s) 0) s)
    (hw : HasDerivAt w (fw (x s) (w s) 0) s) :
    HasDerivAt (fun y => typeII (x y) (w y))
      (2*w s*(48*w s^2-40*w s*x s^2-125*w s*x s-40*w s+
        17*x s^3+6*x s^2-3*x s+8)) s := by
  have H := (((((hw.pow 2).const_mul 12).add
    (((((hx.pow 2).const_mul (-10)).add hx).add_const 2).mul hw)).sub
    (hx.pow 3)).add (hx.const_mul 3)).add_const 2
  convert H using 1
  · funext y; simp [typeII]
  · simp [fx,fw]
    ring

lemma ho_cases {z d : ℝ} (hd : 0 < d) (hf : 8*d^2-2*d*z-7*d+2 = 0)
    (hg : 16*d*fd z 0 d - 2*(fd z 0 d*z + d*fz 0 z 0 0 d) - 7*fd z 0 d = 0) :
    (3*d=2 ∧ 3*z=2) ∨ (4*d=1 ∧ 2*z=3) := by
  have he : z = (8*d^2-7*d+2)/(2*d) := by field_simp; linarith
  rw [he] at hg
  have hi : 3*(3*d-2)*(4*d-1)^2=0 := by
    rw [← hg]
    unfold fd fz energy
    field_simp
    ring
  rcases mul_eq_zero.mp hi with h|h
  · have hh : d = 2/3 := by linarith [(mul_eq_zero.mp h).resolve_left (by norm_num)]
    left; rw [hh] at he ⊢; norm_num [he]
  · have hh : d = 1/4 := by linarith [sq_eq_zero_iff.mp h]
    right; rw [hh] at he ⊢; norm_num [he]

namespace Motion
variable {x z v w d : ℝ → ℝ} (m : Motion x z v w d)
include m

lemma wave_closed : IsClosed {s | -1 ≤ x s ∧ x s ≤ 0 ∧ 2*z s = 3-x s ∧
    4*d s = (1+x s)^2 ∧ 4*w s = -x s*(1+x s) ∧ v s = w s} := by
  have cx := continuous_iff_continuousAt.mpr fun s => (m.dx s).continuousAt
  have cz := continuous_iff_continuousAt.mpr fun s => (m.dz s).continuousAt
  have cv := continuous_iff_continuousAt.mpr fun s => (m.dv s).continuousAt
  have cw := continuous_iff_continuousAt.mpr fun s => (m.dw s).continuousAt
  have cd := continuous_iff_continuousAt.mpr fun s => (m.dd s).continuousAt
  simp only [Set.ofPred_and]
  repeat' first | apply IsClosed.inter | apply isClosed_le | apply isClosed_eq | fun_prop

variable (h : ∀ y, curv (x y) (z y) (v y) (w y) (d y) = 0)
include h

lemma no_typeII {s : ℝ} (hs : 0 < w s)
    (he : ∀ᶠ y in 𝓝 s, w y = 0 ∨ d y = 0) : False := by
  have ha : ∀ᶠ y in 𝓝 s, 0 < w y ∧ v y = 0 ∧ d y = 0 ∧ typeII (x y) (w y) = 0 := by
    filter_upwards [he,(m.dw s).continuousAt.eventually (lt_mem_nhds hs)] with y hy hw
    have hd := hy.resolve_left hw.ne'
    have hrel := m.rel y
    rw [hd,mul_zero] at hrel
    have hv := (mul_eq_zero.mp ((mul_eq_zero.mp hrel).resolve_right hw.ne')).resolve_left
      (by norm_num)
    refine ⟨hw,hv,hd,?_⟩
    have hh := h y
    rw [hv,hd] at hh
    unfold typeII
    unfold curv at hh
    linear_combination hh
  have hr : ∀ᶠ y in 𝓝 s, obstruction.IsRoot (x y) := by
    filter_upwards [eventually_eventually_nhds.mpr ha] with y hy
    obtain ⟨hw,hv,hd,hf⟩ := hy.self_of_nhds
    have hx := m.dx y
    have hw' := m.dw y
    rw [hv,hd] at hx
    rw [hd] at hw'
    have hh := (typeII_deriv hx hw').unique
      ((hasDerivAt_const y 0).congr_of_eventuallyEq (hy.mono fun _ ht => ht.2.2.2))
    exact typeII_root hf ((mul_eq_zero.mp hh).resolve_left (by positivity))
  have hl := locallyZero (m.dx s) (finiteValues (m.dx s).continuousAt
    (finite_setOfPred_isRoot obstruction_nonzero) hr)
  obtain ⟨_,hv,hd,_⟩ := ha.self_of_nhds
  rw [hv,hd,fx] at hl
  have hl' : 2*w s*(x s+4)=0 := by linarith
  exact m.lower_x s (by linarith [(mul_eq_zero.mp hl').resolve_left (by positivity)])

lemma only_ho {s : ℝ} (hs : 0 < d s)
    (he : ∀ᶠ y in 𝓝 s, w y = 0 ∨ d y = 0) :
    Listed (x s) (z s) (v s) (w s) (d s) := by
  have ha : ∀ᶠ y in 𝓝 s, 0 < d y ∧ w y = 0 ∧ x y = 0 := by
    filter_upwards [he,(m.dd s).continuousAt.eventually (lt_mem_nhds hs)] with y hy hd
    have hw := hy.resolve_right hd.ne'
    have hrel := (m.rel y).symm
    rw [hw,mul_zero] at hrel
    exact ⟨hd,hw,sq_eq_zero_iff.mp ((mul_eq_zero.mp hrel).resolve_right hd.ne')⟩
  have hb : ∀ᶠ y in 𝓝 s, v y = 0 ∧ 8*d y^2 - 2*d y*z y-7*d y+2 = 0 := by
    filter_upwards [eventually_eventually_nhds.mpr ha] with y hy
    obtain ⟨_,hw,hx⟩ := hy.self_of_nhds
    have hl := (m.dx y).unique
      ((hasDerivAt_const y 0).congr_of_eventuallyEq (hy.mono fun _ ht => ht.2.2))
    rw [fx, hw,hx] at hl
    have hv : v y = 0 := by linarith
    refine ⟨hv,?_⟩
    have hh := h y
    rw [curv,hv,hw,hx] at hh
    linear_combination hh
  obtain ⟨_,hw,hx⟩ := ha.self_of_nhds
  obtain ⟨hv,hf⟩ := hb.self_of_nhds
  have dd := m.dd s
  have dz := m.dz s
  rw [hw] at dd
  rw [hx, hv, hw] at dz
  have H := (((((dd.pow 2).const_mul 8).sub
    ((dd.const_mul 2).mul dz)).sub (dd.const_mul 7)).add_const 2).unique
    ((hasDerivAt_const s 0).congr_of_eventuallyEq (hb.mono fun _ ht => ht.2))
  have hg : 16*d s*fd (z s) 0 (d s) - 2*(fd (z s) 0 (d s)*z s +
    d s*fz 0 (z s) 0 0 (d s)) - 7*fd (z s) 0 (d s) = 0 := by
    norm_num at H
    linear_combination H
  rcases ho_cases hs hf hg with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact Or.inr (Or.inr ⟨hx,h2,hv,hw,h1⟩)
  · right; left
    norm_num [hx,hv,hw,h1,h2]

theorem necessary (s : ℝ) : Listed (x s) (z s) (v s) (w s) (d s) := by
  by_cases hh : -1 ≤ x s ∧ x s ≤ 0 ∧ 2*z s = 3-x s ∧
    4*d s = (1+x s)^2 ∧ 4*w s = -x s*(1+x s) ∧ v s = w s
  · exact Or.inr (Or.inl hh)
  have he : ∀ᶠ y in 𝓝 s, w y = 0 ∨ d y = 0 := by
    filter_upwards [m.wave_closed.isOpen_compl.mem_nhds hh] with y hy
    by_cases hw : w y = 0
    · exact Or.inl hw
    by_cases hd : d y = 0
    · exact Or.inr hd
    exact False.elim (hy (m.wave h ((m.hw y).lt_of_ne (Ne.symm hw)) ((m.hd y).lt_of_ne (Ne.symm hd))))
  rcases (m.hw s).eq_or_lt with hw|hw
  · rcases (m.hd s).eq_or_lt with hd|hd
    · refine Or.inl ⟨hd.symm,hw.symm,?_⟩
      have hh' := h s
      rw [curv,← hw,← hd] at hh'
      linear_combination hh'
    · exact m.only_ho h hd he
  · exact False.elim (m.no_typeII h hw he)

end Motion
end BianchiZero
