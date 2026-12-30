module
public import BianchiZero.Data
public import BianchiZero.Basic

@[expose] public section

/-! # Evaluation, tangent and leading-weight functionals -/
noncomputable section
namespace BianchiZero.Cert

def ev (x z d : ℝ) (e : Exp) : ℝ := x^e.1 * z^e.2.1 * d^e.2.2
def wp (B : ℕ) (s : ℝ) (M : Exp → ℝ) (e : Exp) : ℝ :=
  s^(B-weight e) * M e
def monD (x X : ℝ) (i : ℕ) : ℝ := i * x^(i-1) * X
def dir (x z d X Z D : ℝ) (e : Exp) : ℝ :=
  (monD x X e.1 * z^e.2.1 + x^e.1 * monD z Z e.2.1) * d^e.2.2 +
  x^e.1 * z^e.2.1 * monD d D e.2.2

def scale (t : ℝ) : ℝ := 2*(1+t)
def ax (t : ℝ) : ℝ := 12*t*(3*t+5)
def az (t : ℝ) : ℝ := 12*(12*t^3+37*t^2+35*t+11)
def ad (t : ℝ) : ℝ := 2*(12*t^2+13*t-11)
def point (t : ℝ) (B : ℕ) := wp B (scale t) (ev (-2*t) (3+4*t) 1)
def jet (t : ℝ) (B : ℕ) := wp B (scale t)
  (dir (-2*t) (3+4*t) 1 (ax t) (az t) (ad t))
def infinityV (t : ℝ) (B : ℕ) := wp B 0 (ev 3 (4*t+3) 0)

lemma ev_shift (x z d : ℝ) (a e : Exp) :
    ev x z d (shift a e) = ev x z d a * ev x z d e := by
  simp only [ev, shift, pow_add]; ring

lemma monD_add (x X : ℝ) (i j : ℕ) :
    monD x X (i+j) = monD x X i * x^j + x^i * monD x X j := by
  cases i <;> cases j <;> simp [monD, pow_succ, Nat.cast_add]; ring

lemma dir_shift (x z d X Z D : ℝ) (a e : Exp) :
    dir x z d X Z D (shift a e) =
      dir x z d X Z D a * ev x z d e + ev x z d a * dir x z d X Z D e := by
  simp only [dir, ev, shift, monD_add, pow_add]; ring

def Fits (B : ℕ) (g : Form) : Prop := ∀ p ∈ g, weight p.2.2 ≤ B

lemma shifteq (a e : Exp) : weight (shift a e) = weight a + weight e := by
  simp only [weight, shift]; omega

lemma lift_run (t : ℝ) (a : Exp) (g : Form) (M N P : Exp → ℝ) (b c : ℝ)
    (h : ∀ q ∈ g, M (shift a q.2.2) = b * N q.2.2 + c * P q.2.2) :
    run t M (translated a g) = b * run t N g + c * run t P g := by
  induction g with
  | nil => simp [run, translated]
  | cons q g ih =>
    obtain ⟨l,j,e⟩ := q
    rw [show translated a ((l,j,e)::g) = (l,j,shift a e)::translated a g from rfl,
      run, run, run, ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]
    have h' : M (shift a e) = b * N e + c * P e := h (l,j,e) (by simp)
    rw [h']; ring

lemma run_shift (t x z d : ℝ) (a : Exp) (g : Form) (h : run t (ev x z d) g = 0) :
    run t (ev x z d) (translated a g) = 0 := by
  let M := ev x z d
  rw [lift_run t a g M M M (M a) 0 (by
    intro q _; simp [M,ev_shift])]
  simp [M,h]

lemma run_wp (t x z d s : ℝ) (a : Exp) (g : Form) (B : ℕ)
    (ha : weight a+B ≤ 8) (hg : Fits B g) (h : run t (wp B s (ev x z d)) g = 0) :
    run t (wp 8 s (ev x z d)) (translated a g) = 0 := by
  let M := wp B s (ev x z d)
  rw [lift_run t a g _ M M (s^(8-weight a-B)*ev x z d a) 0 (by
    intro q hq
    have := hg q hq
    simp only [M,wp,shifteq,ev_shift,zero_mul,add_zero]
    rw [show 8-(weight a+weight q.2.2) = (8-weight a-B)+(B-weight q.2.2) by omega,
      pow_add]; ring)]
  simp [M,h]

lemma run_dir (t x z d X Z D s : ℝ) (a : Exp) (g : Form) (B : ℕ)
    (ha : weight a+B ≤ 8) (hg : Fits B g) (h : run t (wp B s (ev x z d)) g = 0)
    (hj : run t (wp B s (dir x z d X Z D)) g = 0) :
    run t (wp 8 s (dir x z d X Z D)) (translated a g) = 0 := by
  let M := wp B s (ev x z d)
  let N := wp B s (dir x z d X Z D)
  rw [lift_run t a g _ M N (s^(8-weight a-B)*dir x z d X Z D a)
      (s^(8-weight a-B)*ev x z d a) (by
    intro q hq
    have := hg q hq
    simp only [M,N,wp,shifteq,dir_shift]
    rw [show 8-(weight a+weight q.2.2) = (8-weight a-B)+(B-weight q.2.2) by omega,
      pow_add]; ring)]
  simp [M,N,h,hj]

def Universal (g : Form) (B : ℕ) : Prop :=
  Fits B g ∧ ∀ t, run t (point t B) g = 0 ∧ run t (jet t B) g = 0 ∧
    run t (infinityV t B) g = 0

def bound : ℕ → ℕ
  | 0 => 4
  | 1 => 3
  | 2 => 4
  | 3 => 5
  | _ => 6

lemma multiple_bounds : ∀ q ∈ multiples, q.1 ≤ 4 ∧ weight q.2 + bound q.1 ≤ 8 := by
  unfold multiples
  decide +kernel

end BianchiZero.Cert
