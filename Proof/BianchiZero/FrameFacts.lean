module
public import BianchiZero.Frame

@[expose] public section

/-! # Time derivative and the signature factors in the contraction -/
noncomputable section
namespace BianchiZero.Frame

lemma riemann_swap (s : ℝ) (q : State) (i j k l : I) :
    riemann s q j i k l = -riemann s q i j k l := by
  simp only [riemann,sum4,bracket]
  ring

lemma block_swap (s : ℝ) (q : State) (i j : I) : block s q j i = block s q i j := by
  unfold block
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  rw [riemann_swap s q i j k l,neg_sq,mul_comm (sign j)]

lemma block_self (s : ℝ) (q : State) (i : I) : block s q i i = 0 := by
  have he (k l : I) : riemann s q i i k l = 0 := by
    linarith only [riemann_swap s q i i k l]
  simp [block,he]

lemma six_blocks (s : ℝ) (q : State) :
    contraction s q = 2*(block s q 0 1 + block s q 0 2 + block s q 0 3 +
      block s q 1 2 + block s q 1 3 + block s q 2 3) := by
  simp only [contraction,sum4,block_self]
  rw [block_swap s q 0 1, block_swap s q 0 2, block_swap s q 0 3,
    block_swap s q 1 2, block_swap s q 1 3, block_swap s q 2 3]
  ring

variable {f : ℝ → State} {u : ℝ}

set_option maxHeartbeats 2400000 in
lemma half_deriv (s : ℝ) (hf : HasDerivAt f (field (f u)) u) (i j k : I) :
    HasDerivAt (fun t => half s 1 (f t) i j k) (half s 0 (field (f u)) i j k) u := by
  have h := hasDerivAt_pi.mp hf
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [half]
  all_goals first
    | exact hasDerivAt_const _ _
    | exact h _
    | exact (h _).const_mul _
    | exact (h _).const_sub _
    | exact ((h _).const_add _).add (h _)

lemma gamma_deriv (s : ℝ) (hf : HasDerivAt f (field (f u)) u) (j l k : I) :
    HasDerivAt (fun t => gamma s 1 (f t) j l k) (gamma s 0 (field (f u)) j l k) u := by
  have h (i j k : I) : HasDerivAt (fun t => bracket s 1 (f t) i j k)
      (bracket s 0 (field (f u)) i j k) u :=
    (half_deriv s hf i j k).sub (half_deriv s hf j i k)
  exact (((h j l k).sub ((h l k j).const_mul (sign j*sign k))).add
    ((h k j l).const_mul (sign l*sign k))).div_const 2

/-- The factor -H from the physical normal cancels one factor in H². -/
theorem normal_derivative (s : ℝ) (hf : HasDerivAt f (field (f u)) u)
    {H : ℝ → ℝ} (hh : HasDerivAt H ((3-2*radial (f u))*H u) u) (j l k : I) :
    HasDerivAt (fun t => H t * gamma s 1 (f t) j l k)
      (-(H u)*diffGamma s (f u) 0 j l k) u := by
  convert hh.mul (gamma_deriv s hf j l k) using 1
  simp [diffGamma]
  ring

end BianchiZero.Frame
