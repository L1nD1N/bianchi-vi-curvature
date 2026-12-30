module
public import BianchiZero.Specialization
public import BianchiZero.Residual

@[expose] public section

/-! # The finite-exception theorem in the ratio chart -/
noncomputable section
namespace BianchiZero.Cert

/-- All solutions of the five polynomial equations are the wave point,
with at most finitely many exceptional values of the parameter. -/
theorem finite_exception :
    ∃ S : Set ℝ, S.Finite ∧ ∀ t ∉ S, 0 < t → ∀ x z d, Zeros x z d t →
      scale t*x = -2*t ∧ scale t*z = 3+4*t ∧ scale t^2*d = 1 := by
  obtain ⟨S,hS,H⟩ := generic specialization
  refine ⟨S,hS,?_⟩
  intro t ht hp x z d hz
  have residual_zero := H t ht (fun i => residual x z d t (table.getD i.val (0,0,0))) (by
    intro r hr
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hr
    rw [packed _ _ _ (encode_ok f hf)]
    exact residual_vanishes hz f hf)
  have exx : residual x z d t (2,0,0) = 0 := congrFun residual_zero 2
  have ez : residual x z d t (0,1,0) = 0 := congrFun residual_zero 9
  have ed : residual x z d t (0,0,1) = 0 := congrFun residual_zero 30
  rw [residual_XX] at exx
  have ha : 0 < ax t := by unfold ax; positivity
  have hs : 0 < scale t := by unfold scale; positivity
  have h1 : scale t*x+2*t = 0 :=
    (sq_eq_zero_iff.mp ((mul_eq_zero.mp exx).resolve_left (by positivity)))
  rw [residual_Z, h1, zero_mul, zero_mul, sub_zero] at ez
  rw [residual_D, h1, zero_mul, zero_mul, sub_zero] at ed
  exact ⟨by linarith only [h1], sub_eq_zero.mp ((mul_eq_zero.mp ez).resolve_left (by positivity)),
    sub_eq_zero.mp ((mul_eq_zero.mp ed).resolve_left (by positivity))⟩

theorem finite_vt :
    ∃ S : Set ℝ, S.Finite ∧ ∀ t ∉ S, 0 < t → ∀ x z d, Zeros x z d t → vt x z t = 0 := by
  obtain ⟨S,hS,H⟩ := finite_exception
  refine ⟨S,hS,?_⟩
  intro t ht hp x z d hz
  obtain ⟨hx,hz',_⟩ := H t ht hp x z d hz
  apply mul_left_cancel₀ (show scale t ≠ 0 by unfold scale; positivity)
  unfold vt
  linear_combination -(4*t+3)*hx - 2*t*hz'

end BianchiZero.Cert
