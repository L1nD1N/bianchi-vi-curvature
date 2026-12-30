module
public import Mathlib.LinearAlgebra.Matrix.Polynomial
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # A specialization certificate for sparse polynomial equations
The specialization is checked by exact integer images of the coordinate axes.
Only the existence of a nonzero minor polynomial is inferred from this step. -/
namespace BianchiZero.Cert
open Matrix Polynomial

abbrev Ix := Fin 73
abbrev Row := List (ℤ × ℕ × Ix)

def evalZ (y : List ℤ) : Row → ℤ
  | [] => 0
  | (a,k,j)::r => a * 2^k * y.getD j.val 0 + evalZ y r

def axis (j : ℕ) (c : ℤ) : List ℤ :=
  (List.range 73).map fun i => if i = j then c else 0

def Hits (rs : List Row) (j : ℕ) : Prop :=
  ∃ (y : List ℤ) (c : ℤ), c ≠ 0 ∧ rs.map (evalZ y) = axis j c

noncomputable section

def evalR (t : ℝ) (m : Ix → ℝ) : Row → ℝ
  | [] => 0
  | (a,k,j)::r => a * t^k * m j + evalR t m r

def coeff (j : Ix) : Row → ℝ[X]
  | [] => 0
  | (a,k,i)::r => (if i = j then (a : ℝ[X])*X^k else 0) + coeff j r

def mat (rs : List Row) : Matrix Ix Ix ℝ[X] :=
  Matrix.of fun i j => coeff j (rs.getD i.val [])

def atParam (rs : List Row) (t : ℝ) : Matrix Ix Ix ℝ :=
  (evalRingHom t).mapMatrix (mat rs)

lemma evalR_Z (y : List ℤ) (r : Row) :
    evalR 2 (fun i => (y.getD i.val 0 : ℤ)) r = (evalZ y r : ℝ) := by
  induction r with
  | nil => simp [evalZ, evalR]
  | cons h r ih =>
    obtain ⟨a,k,i⟩ := h
    rw [evalZ, evalR, ih]
    push_cast
    rfl

lemma coeff_eq (t : ℝ) (r : Row) (m : Ix → ℝ) :
    (∑ j, (eval t (coeff j r)) * m j) = evalR t m r := by
  induction r with
  | nil => simp [coeff, evalR]
  | cons h r ih =>
    obtain ⟨a,k,i⟩ := h
    simp only [coeff, evalR, eval_add, add_mul, Finset.sum_add_distrib, ih]
    simp [apply_ite (eval t), ite_mul]

lemma apply_at (rs : List Row) (t : ℝ) (m : Ix → ℝ) (i : Ix) :
    (atParam rs t *ᵥ m) i = evalR t m (rs.getD i.val []) :=
  coeff_eq t _ m

lemma getMap {α β : Type} (f : α → β) (l : List α) (i : ℕ) (d : α) :
    (l.map f).getD i (f d) = f (l.getD i d) := by
  simp only [List.getD, List.getElem?_map]
  cases l[i]? <;> rfl

lemma unitImage {rs : List Row} (j : Ix) (h : Hits rs j.val) :
    ∃ b : Ix → ℝ, ∀ i, (atParam rs 2 *ᵥ b) i = if i = j then 1 else 0 := by
  obtain ⟨y,c,hc,he⟩ := h
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  refine ⟨(c : ℝ)⁻¹ • (fun i : Ix => (y.getD i.val 0 : ℤ) : Ix → ℝ), ?_⟩
  intro i
  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, apply_at, evalR_Z,
    ← getMap (evalZ y) rs i.val [], he]
  have hi := i.isLt
  simp [axis, List.getD, Fin.val_inj,
    apply_ite (Int.cast : ℤ → ℝ), hc', mul_ite]

lemma detGood {rs : List Row} (h : ∀ j : Ix, Hits rs j.val) : (mat rs).det ≠ 0 := by
  choose b hb using fun j : Ix => unitImage j (h j)
  let B : Matrix Ix Ix ℝ := Matrix.of fun i j => b j i
  have hB : atParam rs 2 * B = 1 := by
    ext i j
    rw [Matrix.one_apply]
    exact hb j i
  have hn := Matrix.det_ne_zero_of_right_inverse hB
  unfold atParam at hn
  rw [← RingHom.map_det] at hn
  exact fun hz => hn (by rw [hz, map_zero])

lemma eval_good {p : ℝ[X]} {t : ℝ} (h : ¬ p.IsRoot t) :
    (Polynomial.evalRingHom t) p ≠ 0 := h

theorem generic {rs : List Row} (h : ∀ j : Ix, Hits rs j.val) :
    ∃ bad : Set ℝ, bad.Finite ∧ ∀ t ∉ bad, ∀ m : Ix → ℝ,
      (∀ r ∈ rs, evalR t m r = 0) → m = 0 := by
  refine ⟨_, Polynomial.finite_setOfPred_isRoot (detGood h), ?_⟩
  intro t ht m hm
  have hn : (atParam rs t).det ≠ 0 := by
    unfold atParam
    rw [← RingHom.map_det]
    exact eval_good ht
  apply Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn))
  rw [Matrix.mulVec_zero]
  ext i
  rw [apply_at]
  by_cases hi : i.val < rs.length
  · simpa [List.getD, hi] using hm (rs[i.val]) (List.getElem_mem hi)
  · simp [List.getD, List.getElem?_eq_none (Nat.le_of_not_gt hi), evalR]

end
end BianchiZero.Cert
