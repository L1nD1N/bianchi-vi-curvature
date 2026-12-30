module
public import BianchiZero.State
public import BianchiZero.Faces

@[expose] public section

/-! # Squaring does not restrict the sign of any state coordinate -/
noncomputable section
namespace BianchiZero
open Set

lemma IsOrbit.project {f : ℝ → State} (h : IsOrbit f) (h0 : f 0 ∈ space) :
    Motion (fun t => f t 0) (fun t => f t 1) (fun t => (f t 3)^2)
      (fun t => (f t 4)^2) (fun t => (f t 5)^2) := by
  have H (s : ℝ) := hasDerivAt_pi.mp (h s)
  have hc (s : ℝ) : 2*f s 3*f s 4+f s 0*f s 5 = 0 := (h.stays h0 s).2
  constructor
  · intro s
    exact H s 0
  · intro s
    simpa [field, fz, radial, energy_eq (h.stays h0 s)] using H s 1
  · intro s
    convert (H s 3).pow 2 using 1
    simp [field, fv, radial]
    linear_combination 4*f s 5*hc s
  · intro s
    convert (H s 4).pow 2 using 1
    simp [field, fw, radial]
    linear_combination -3*f s 5*hc s
  · intro s
    convert (H s 5).pow 2 using 1
    simp [field, fd, radial]
    ring
  · exact fun _ => sq_nonneg _
  · exact fun _ => sq_nonneg _
  · exact fun _ => sq_nonneg _
  · intro s
    rw [energy_eq (h.stays h0 s)]
    exact sq_nonneg _
  · intro s
    linear_combination (2*f s 3*f s 4 - f s 0*f s 5)*hc s

theorem IsOrbit.only_listed {f : ℝ → State} (h : IsOrbit f) (h0 : f 0 ∈ space)
    (hz : ∀ s, normalizedK (f s) = 0) (t : ℝ) :
    Classified (f t) :=
  (h.project h0).necessary hz t

end BianchiZero
