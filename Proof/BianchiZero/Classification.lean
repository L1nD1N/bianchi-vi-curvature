module
public import BianchiZero.Flat
public import BianchiZero.Stationary

@[expose] public section

/-! # The classification in the full signed state space

The equations in the answer involve neither the time variable nor curvature.
-/
noncomputable section
namespace BianchiZero
open Set

def FlatFrame (q : State) : Prop :=
  q 5 = 0 ∧ q 4 = 0 ∧ ((q 0 = -1 ∧ q 3 = 0) ∨ (q 1 = -1 ∧ q 2 = 0))

def Wave (q : State) : Prop :=
  -1 ≤ q 0 ∧ q 0 ≤ 0 ∧ 2*q 1 = 3-q 0 ∧ 4*q 5^2 = (1+q 0)^2 ∧
  4*q 4^2 = -q 0*(1+q 0) ∧ q 3^2 = q 4^2 ∧ q 2 = 0

def RobinsonTrautman (q : State) : Prop :=
  q 0 = 0 ∧ 3*q 1 = 2 ∧ q 3 = 0 ∧ q 4 = 0 ∧ 3*q 5^2 = 2 ∧ 27*q 2^2 = 5

def Catalogue (q : State) : Prop := FlatFrame q ∨ Wave q ∨ RobinsonTrautman q

lemma flat_case {x z b r : ℝ} (he : energy x z (b^2) 0 0 = r^2) :
    (2-x)*(x+1)^2+3*b^2*(z-x) = 0 ↔
      (x = -1 ∧ b = 0) ∨ (z = -1 ∧ r = 0) := by
  let A := (1-x-z)*(1+z)-3*r^2
  let B := (1+x)*(1+z)
  let C := (1+x)*(1-x-z)-3*b^2
  have H : A^2+B^2+C^2+6*(b*(1+z))^2+6*(r*(1+x))^2+18*(b*r)^2 =
      6*((2-x)*(x+1)^2+3*b^2*(z-x)) := by
    unfold A B C
    rw [mul_pow b r, ← he]
    rw [mul_pow r, ← he]
    unfold energy
    ring
  constructor
  · intro h
    rw [h,mul_zero] at H
    have H' : A^2+B^2+C^2 ≤ 0 := by
      linarith only [H, sq_nonneg (b*(1+z)), sq_nonneg (r*(1+x)), sq_nonneg (b*r)]
    have HB : B = 0 := sq_eq_zero_iff.mp
      (by linarith only [H',sq_nonneg A,sq_nonneg B,sq_nonneg C])
    rcases mul_eq_zero.mp HB with hx | hz
    · have hC : C = 0 := sq_eq_zero_iff.mp
        (by linarith only [H',sq_nonneg A,sq_nonneg B,sq_nonneg C])
      unfold C at hC
      rw [hx] at hC
      exact Or.inl ⟨by linarith, sq_eq_zero_iff.mp (by linarith only [hC])⟩
    · have hA : A = 0 := sq_eq_zero_iff.mp
        (by linarith only [H',sq_nonneg A,sq_nonneg B,sq_nonneg C])
      unfold A at hA
      rw [hz] at hA
      exact Or.inr ⟨by linarith, sq_eq_zero_iff.mp (by linarith only [hA])⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · norm_num
    · unfold energy at he
      linear_combination 3*(x+1)*he

theorem catalogue_iff {q : State} (h : q ∈ space) :
    Classified q ↔ Catalogue q := by
  have e := energy_eq h
  constructor
  · rintro (⟨hd,hw,hf⟩ | ⟨l,u,hz,hd,hw,hv⟩ | ⟨hx,hz,hv,hw,hd⟩)
    · rw [hd,hw] at e
      exact Or.inl ⟨sq_eq_zero_iff.mp hd,sq_eq_zero_iff.mp hw,(flat_case e).mp hf⟩
    · refine Or.inr (Or.inl ⟨l,u,hz,hd,hw,hv,sq_eq_zero_iff.mp ?_⟩)
      rw [← e,energy,hv,show q 1 = (3-q 0)/2 by linarith only [hz],
        show q 4^2 = -q 0*(1+q 0)/4 by linarith only [hw],
        show q 5^2 = (1+q 0)^2/4 by linarith only [hd]]
      ring
    · refine Or.inr (Or.inr ⟨hx,hz,sq_eq_zero_iff.mp hv,sq_eq_zero_iff.mp hw,hd,?_⟩)
      rw [← e,energy,hx,show q 1 = 2/3 by linarith only [hz],hv,hw,
        show q 5^2 = 2/3 by linarith only [hd]]
      norm_num
  · rintro (⟨hd,hw,hf⟩ | ⟨l,u,hz,hd,hw,hv,_⟩ | ⟨hx,hz,hv,hw,hd,_⟩)
    · rw [hd,hw,show (0:ℝ)^2=0 by norm_num] at e
      exact Or.inl ⟨sq_eq_zero_iff.mpr hd,sq_eq_zero_iff.mpr hw,(flat_case e).mpr hf⟩
    · exact Or.inr (Or.inl ⟨l,u,hz,hd,hw,hv⟩)
    · exact Or.inr (Or.inr ⟨hx,hz,sq_eq_zero_iff.mpr hv,sq_eq_zero_iff.mpr hw,hd⟩)

theorem IsOrbit.stationary {f : ℝ → State} (h : IsOrbit f)
    (he : field (f 0) = 0 ∧ normalizedK (f 0) = 0) (t : ℝ) :
    normalizedK (f t) = 0 := by
  have hc : IsOrbit (fun _ => f 0) := fun s => he.1.symm ▸ hasDerivAt_const s (f 0)
  have heq : f = (fun _ => f 0) := h.unique hc (t := 0) rfl
  exact (congrArg normalizedK (congrFun heq t)).trans he.2

theorem IsOrbit.sufficient {f : ℝ → State} (h : IsOrbit f)
    (h0 : f 0 ∈ space) (hc : Classified (f 0)) (t : ℝ) : normalizedK (f t) = 0 := by
  rcases hc with ⟨hd,hw,hf⟩ | ⟨_,_,hz,hd,hw,hv⟩ | ⟨hx,hz,hv,hw,hd⟩
  · exact ((h.project h0).flat hd hw t).trans hf
  · exact h.stationary (stationary_wave h0 hz hd hw hv) t
  · exact h.stationary (stationary_rt h0 hx hz hv hw hd) t

/-- The orbit criterion in signed LU variables. -/
theorem orbit_iff {f : ℝ → State} (hf : IsOrbit f) (h0 : f 0 ∈ space) :
    (∀ t, normalizedK (f t) = 0) ↔ Catalogue (f 0) :=
  ⟨fun hz => (catalogue_iff h0).mp (hf.only_listed h0 hz 0),
    fun hc => hf.sufficient h0 ((catalogue_iff h0).mpr hc)⟩

/-- Invariance for the full, two-sided autonomous flow. -/
def Invariant (S : Set State) : Prop :=
  ∀ f : ℝ → State, IsOrbit f → f 0 ∈ S → ∀ t, f t ∈ S

def zeroSet : Set State := {q | q ∈ space ∧ normalizedK q = 0}
def kernelSet : Set State := {q | q ∈ space ∧ Catalogue q}

/-- Greatest by inclusion, including every degenerate stratum. -/
theorem maximal_invariant :
    IsGreatest {S : Set State | S ⊆ zeroSet ∧ Invariant S} kernelSet := by
  constructor
  · constructor
    · intro q hq
      obtain ⟨f,⟨h0,hf⟩,_⟩ := orbit_exists_unique hq.1
      refine ⟨hq.1,?_⟩
      have hh := (orbit_iff hf (h0.symm ▸ hq.1)).mpr (h0.symm ▸ hq.2) 0
      rwa [h0] at hh
    · intro f hf h0 t
      have hz := (orbit_iff hf h0.1).mpr h0.2
      have ht := hf.stays h0.1 t
      exact ⟨ht,(catalogue_iff ht).mp (hf.only_listed h0.1 hz t)⟩
  · rintro S ⟨hsub,hinv⟩ q hq
    have hspace := (hsub hq).1
    obtain ⟨f,⟨h0,hf⟩,_⟩ := orbit_exists_unique hspace
    have hf0 : f 0 ∈ S := h0.symm ▸ hq
    have hh := (orbit_iff hf (hsub hf0).1).mp
      (fun t => (hsub (hinv f hf hf0 t)).2)
    exact ⟨hspace,h0 ▸ hh⟩

end BianchiZero
