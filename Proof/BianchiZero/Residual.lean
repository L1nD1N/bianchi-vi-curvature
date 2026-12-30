module
public import BianchiZero.Differentiate
public import BianchiZero.Univ0
public import BianchiZero.Univ1
public import BianchiZero.Univ2
public import BianchiZero.Univ3
public import BianchiZero.Univ4

@[expose] public section

/-! # Eliminating the three persistent null vectors -/
noncomputable section
namespace BianchiZero.Cert

def residual0 (x z d t : ℝ) (e : Exp) : ℝ :=
  ax t * (scale t ^ 8 * ev x z d e - point t 8 e) -
    (scale t*x + 2*t) * jet t 8 e

def residual (x z d t : ℝ) (e : Exp) : ℝ :=
  residual0 x z d t e -
    (residual0 x z d t (8,0,0) / 6561) * infinityV t 8 e

lemma residual_1 (x z d t : ℝ) : residual x z d t (0,0,0) = 0 := by
  norm_num [residual,residual0,point,jet,infinityV,wp,weight,ev,dir,monD]

lemma residual_X (x z d t : ℝ) : residual x z d t (1,0,0) = 0 := by
  norm_num [residual,residual0,point,jet,infinityV,wp,weight,ev,dir,monD]
  ring

lemma residual_top (x z d t : ℝ) : residual x z d t (8,0,0) = 0 := by
  norm_num [residual,infinityV,wp,weight,ev]

lemma residual_XX (x z d t : ℝ) :
    residual x z d t (2,0,0) = ax t * scale t ^ 6 * (scale t*x+2*t)^2 := by
  norm_num [residual,residual0,point,jet,infinityV,wp,weight,ev,dir,monD]
  ring

lemma residual_Z (x z d t : ℝ) :
    residual x z d t (0,1,0) = ax t * scale t ^ 7 * (scale t*z-(3+4*t)) -
      (scale t*x+2*t) * scale t^7 * az t := by
  norm_num [residual,residual0,point,jet,infinityV,wp,weight,ev,dir,monD]
  ring

lemma residual_D (x z d t : ℝ) :
    residual x z d t (0,0,1) = ax t * scale t ^ 6 * (scale t^2*d-1) -
      (scale t*x+2*t) * scale t^6 * ad t := by
  norm_num [residual,residual0,point,jet,infinityV,wp,weight,ev,dir,monD]
  ring

lemma run_residual (x z d t : ℝ) (f : Form) :
    run t (residual x z d t) f =
      ax t * (scale t ^ 8 * run t (ev x z d) f - run t (point t 8) f) -
      (scale t*x+2*t) * run t (jet t 8) f -
      (residual0 x z d t (8,0,0) / 6561) * run t (infinityV t 8) f := by
  induction f with
  | nil => simp [run]
  | cons p f ih =>
    obtain ⟨a,k,e⟩ := p
    simp only [run, ih]
    rw [residual]
    unfold residual0
    ring

lemma univ_base (i : ℕ) (_hi : i ≤ 4) : Universal (base i) (bound i) := by
  match i with
  | 0 => exact univ0
  | 1 => exact univ1
  | 2 => exact univ2
  | 3 => exact univ3
  | _+4 => exact univ4

def Zeros (x z d t : ℝ) : Prop := ∀ i ≤ 4, phi (base i) x z d t = 0

lemma residual_vanishes {x z d t : ℝ} (h : Zeros x z d t) :
    ∀ f ∈ forms, run t (residual x z d t) f = 0 := by
  intro f hf
  simp only [forms, List.mem_cons, List.mem_map] at hf
  rcases hf with rfl|rfl|rfl|⟨⟨l,e⟩,hl,rfl⟩
  · simp [constant, run, residual_1]
  · simp [firstX, run, residual_X]
  · simp [eighthX, run, residual_top]
  obtain ⟨hi,he⟩ := multiple_bounds (l,e) hl
  obtain ⟨hg,hu⟩ := univ_base l hi
  obtain ⟨hp,hj,hin⟩ := hu t
  change run t (residual x z d t) (translated e (base l)) = 0
  rw [run_residual]
  unfold point jet infinityV
  rw [run_shift _ _ _ _ _ _ (h l hi),
    run_wp _ _ _ _ _ _ _ _ he hg hp,
    run_dir _ _ _ _ _ _ _ _ _ _ _ he hg hp hj,
    run_wp _ _ _ _ _ _ _ _ he hg hin]
  ring

end BianchiZero.Cert
