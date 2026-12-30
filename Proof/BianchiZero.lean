module
public import BianchiZero.Classification
public import BianchiZero.Contraction

@[expose] public section

/-!
# The maximum invariant subset of the Kretschmann zero locus

The contraction is defined directly from the signed four-dimensional frame.
The time derivative of its connection is checked in `Frame.normal_derivative`.
The state space is compact and solutions through it exist uniquely on ℝ.
-/
noncomputable section
namespace BianchiZero
open Set _root_.BianchiZero.Frame

def curvatureZeros : Set State := {q | q ∈ space ∧ kretschmann q = 0}

theorem identification : curvatureZeros = zeroSet := by
  ext q
  constructor
  · intro h
    have := h.2
    rw [kretschmann_eq h.1] at this
    exact ⟨h.1,(mul_eq_zero.mp this).resolve_left (by norm_num)⟩
  · intro h
    exact ⟨h.1,by rw [kretschmann_eq h.1,h.2,mul_zero]⟩

/-- The main theorem. The predicate `Catalogue` contains only explicit
equalities and inequalities in the signed initial state. -/
theorem kretschmann_maximal :
    IsGreatest {S : Set State | S ⊆ curvatureZeros ∧ Invariant S}
      {q | q ∈ space ∧ Catalogue q} := by
  rw [identification]
  exact maximal_invariant

theorem kretschmann_orbit_iff {f : ℝ → State} (hf : IsOrbit f) (h0 : f 0 ∈ space) :
    (∀ t, kretschmann (f t) = 0) ↔ Catalogue (f 0) := by
  rw [← orbit_iff hf h0]
  exact forall_congr' fun t => by
    rw [kretschmann_eq (hf.stays h0 t),mul_eq_zero]
    norm_num

/-- With both A and R₁ nonzero, the only such orbits are signed RT copies. -/
theorem exceptional_iff {f : ℝ → State} (hf : IsOrbit f) (h0 : f 0 ∈ space)
    (ha : f 0 5 ≠ 0) (hr : f 0 2 ≠ 0) :
    (∀ t, kretschmann (f t) = 0) ↔ RobinsonTrautman (f 0) := by
  rw [kretschmann_orbit_iff hf h0]
  simp [Catalogue,FlatFrame,Wave,ha,hr]

end BianchiZero
