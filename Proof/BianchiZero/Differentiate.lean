module
public import BianchiZero.Slice

@[expose] public section

/-! # Differentiating a sparse form along the ratio chart -/
noncomputable section
namespace BianchiZero.Cert

def phi (g : Form) (x z d t : ℝ) : ℝ := run t (ev x z d) g

def diffRun (x z d t X Z D T : ℝ) : Form → ℝ
  | [] => 0
  | (a,k,e)::g =>
    a*(monD t T k * ev x z d e + t^k * dir x z d X Z D e) +
    diffRun x z d t X Z D T g

def vt (x z t : ℝ) : ℝ := -(4*t+3)*x - 2*t*z
def vx (x d t : ℝ) : ℝ := 4*t*(1+t)*d*x-3*x^2+16*t^2*d
def vz (x z d t : ℝ) : ℝ :=
  4*t*(1+t)*d*z+12*t-4*t*(x^2+x*z+z^2)-3*x^2-20*t^2*d-18*t*d
def vd (z d t : ℝ) : ℝ := 4*t*(-2+2*(1+t)*d+z)*d
def lie (g : Form) (x z d t : ℝ) : ℝ :=
  diffRun x z d t (vx x d t) (vz x z d t) (vd z d t) (2*t*vt x z t) g

lemma diff_scale (g : Form) (x z d t X Z D T c : ℝ) :
    diffRun x z d t (c*X) (c*Z) (c*D) (c*T) g = c * diffRun x z d t X Z D T g := by
  induction g with
  | nil => simp [diffRun]
  | cons p g ih =>
    obtain ⟨a,k,e⟩ := p
    rw [diffRun, diffRun, ih]
    unfold dir monD
    ring

lemma ev_deriv {x z d : ℝ → ℝ} {X Z D s : ℝ} (hx : HasDerivAt x X s)
    (hz : HasDerivAt z Z s) (hd : HasDerivAt d D s) (e : Exp) :
    HasDerivAt (fun y => ev (x y) (z y) (d y) e)
      (dir (x s) (z s) (d s) X Z D e) s :=
  ((hx.pow e.1).mul (hz.pow e.2.1)).mul (hd.pow e.2.2)

lemma phi_deriv {x z d t : ℝ → ℝ} {X Z D T s : ℝ} (hx : HasDerivAt x X s)
    (hz : HasDerivAt z Z s) (hd : HasDerivAt d D s) (ht : HasDerivAt t T s) (g : Form) :
    HasDerivAt (fun y => phi g (x y) (z y) (d y) (t y))
      (diffRun (x s) (z s) (d s) (t s) X Z D T g) s := by
  induction g with
  | nil => exact hasDerivAt_const s (0 : ℝ)
  | cons p g ih =>
    obtain ⟨a,k,e⟩ := p
    have hh := ((((ht.pow k).mul (ev_deriv hx hz hd e)).const_mul (a : ℝ)).add ih)
    simpa only [phi, run, diffRun, monD, Pi.pow_apply, Pi.mul_apply, Pi.add_apply,
      ← mul_assoc, Pi.mul_def, Pi.add_def, Pi.pow_def] using hh

open Filter Topology
lemma lie_zero {x z d t : ℝ → ℝ} {X Z D s : ℝ} (hx : HasDerivAt x X s)
    (hz : HasDerivAt z Z s) (hd : HasDerivAt d D s)
    (ht : HasDerivAt t (vt (x s) (z s) (t s)) s)
    (ex : vx (x s) (d s) (t s) = 2*t s*X)
    (ez : vz (x s) (z s) (d s) (t s) = 2*t s*Z)
    (ed : vd (z s) (d s) (t s) = 2*t s*D)
    {g : Form} (h : ∀ᶠ y in 𝓝 s, phi g (x y) (z y) (d y) (t y) = 0) :
    lie g (x s) (z s) (d s) (t s) = 0 := by
  have hh := (phi_deriv hx hz hd ht g).unique
    ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq h)
  rw [lie, ex, ez, ed, diff_scale, hh, mul_zero]

end BianchiZero.Cert
