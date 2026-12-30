module
public import BianchiZero.State
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! # The four-dimensional orthonormal-frame calculation

Index 0 is timelike. The parameters are s = √3, h = 1 for the
Hubble-normalized bracket. Setting h = 0 gives the linear part with
respect to a state increment. No field equation for the curvature is
assumed in the definition of the contraction.
-/
noncomputable section
namespace BianchiZero.Frame
abbrev I := Fin 4

def sign (i : I) : ℝ := if i = 0 then -1 else 1

/-- The nonzero oriented brackets, completed by antisymmetry. -/
def half (s h : ℝ) (q : State) (i j k : I) : ℝ :=
  match i, j, k with
  | 0,1,1 => -h-q 0
  | 0,2,1 => 2*s*q 3
  | 0,2,2 => -h+q 0+q 1
  | 0,3,2 => 2*s*q 2
  | 0,3,3 => -h-q 1
  | 2,3,1 => 2*s*q 4
  | 2,3,2 => q 5
  | 3,1,1 => 2*q 5
  | _,_,_ => 0

def bracket (s h : ℝ) (q : State) (i j k : I) :=
  half s h q i j k - half s h q j i k

/-- Koszul coefficients with the last index raised. -/
def gamma (s h : ℝ) (q : State) (i j k : I) :=
  (bracket s h q i j k - sign i*sign k*bracket s h q j k i +
    sign j*sign k*bracket s h q k i j)/2

/-- Derivative of the physical connection divided by H².
The normal derivative is -H times the derivative in LU time. -/
def diffGamma (s : ℝ) (q : State) (i j l k : I) :=
  if i = 0 then -(3-2*radial q)*gamma s 1 q j l k - gamma s 0 (field q) j l k else 0

/-- g(R(e_i,e_j)e_l,e_k)/H² in the non-coordinate frame. -/
def riemann (s : ℝ) (q : State) (i j k l : I) : ℝ :=
  sign k * (diffGamma s q i j l k - diffGamma s q j i l k +
    ∑ m : I, (gamma s 1 q j l m * gamma s 1 q i m k -
      gamma s 1 q i l m * gamma s 1 q j m k -
      bracket s 1 q i j m * gamma s 1 q m l k))

def block (s : ℝ) (q : State) (i j : I) : ℝ :=
  ∑ k : I, ∑ l : I, sign i * sign j * sign k * sign l * (riemann s q i j k l)^2

/-- K/H⁴, retaining the square-root parameter for the algebraic proof. -/
def contraction (s : ℝ) (q : State) := ∑ i : I, ∑ j : I, block s q i j

theorem sum4 (f : I → ℝ) : ∑ i, f i = f 0 + f 1 + f 2 + f 3 := by
  simp [I, Fin.sum_univ_succ]; ring

end BianchiZero.Frame
