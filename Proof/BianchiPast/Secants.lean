module
public import BianchiPast.Dichotomy

@[expose] public section

/-! # Exact polynomial differences on the constrained set -/
noncomputable section
namespace BianchiPast
open BianchiZero Set Filter Metric
open scoped Topology NNReal


/- The row j is the linear part of D. The two rows gd and gj vanish on
normalized chords of the constraint set. This works even at L = 0. -/
def j (v : State) : ℝ := -v 1 - v 5
def gd (q u v : State) : ℝ := j v - (D q+D u)*j v/4 -
  (P q+P u)*P v/3 - (M q+M u)*M v - (q 2+u 2)*v 2
def gj (q u v : State) : ℝ := (L q+L u)*L v - (M q+M u)*M v +
  2*(q 5*v 0+u 0*v 5)

def se (q u v : State) : ℝ := 2*((q 4+u 4)*v 4+(q 5+u 5)*v 5)-v 5
def sr (q u v : State) : ℝ := K q*v 2+(se q u v+v 5-v 0-2*v 1)*u 2
def sp (q u v : State) : ℝ := 2*radial q*P v+(se q u v+v 5)*P u -
  6*(L q*M v+L v*M u)+3/2*(q 5*j v+v 5*D u)+3*(q 2+u 2)*v 2
def sm (q u v : State) : ℝ := (2*radial q-D q/2)*M v +
  (se q u v+v 5-j v/2)*M u+(2*P q+D q/2)*L v+(2*P v+j v/2)*L u
def sl (q u v : State) : ℝ := (E q-D q/2)*L v+(se q u v-j v/2)*L u+
  (D q/2+7*q 5+2*P q)*M v+(j v/2+7*v 5+2*P v)*M u
def sa (q u v : State) : ℝ := (E q-D q)*v 5+(se q u v-j v)*u 5

variable {q u v : State} {t : ℝ}

lemma chord (hq : q ∈ space) (hu : u ∈ space) (ht : 0 < t)
    (he : q - u = t • v) : gd q u v = 0 ∧ gj q u v = 0 := by
  have hd := defect hq
  have hc := circle hq
  have hd' := defect hu
  have hc' := circle hu
  rw [sub_eq_iff_eq_add] at he
  subst q
  constructor
  · refine (mul_eq_zero.mp ?_).resolve_left ht.ne'
    simp only [gd,j,D,P,M,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hd hd' ⊢
    linear_combination hd - hd'
  · refine (mul_eq_zero.mp ?_).resolve_left ht.ne'
    simp only [gj,L,M,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hc hc' ⊢
    linear_combination hc - hc'

lemma differences (q u : State) :
    dP q-dP u = sp q u (q-u) ∧ dM q-dM u = sm q u (q-u) ∧
    dA q-dA u = sa q u (q-u) ∧ dL q-dL u = sl q u (q-u) ∧
    K q*q 2-K u*u 2 = sr q u (q-u) := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    simp [dP,dM,dL,dA,sp,sm,sl,sa,sr,se,radial,K,E,D,M,L,P,j] <;> ring

def X (v : State) : ℝ := P v ^ 2 + 3*M v ^ 2
def Y (v : State) : ℝ := v 5 ^ 2 + L v ^ 2 + v 2 ^ 2
def B (c : ℝ) (v : State) : ℝ := X v - c*Y v
def dX (q u v : State) : ℝ := 2*P v*sp q u v+6*M v*sm q u v
def dY (q u v : State) : ℝ := 2*v 5*sa q u v+2*L v*sl q u v+2*v 2*sr q u v
def dB (c : ℝ) (q u v : State) : ℝ := dX q u v-c*dY q u v
def proj (w v : State) : Fin 2 → ℝ :=
  ![v 2,(4*w 5-1)*L v-4*L w*v 5]

lemma B_scaled (c t : ℝ) (v : State) : B c (t • v) = t^2 * B c v := by
  simp [B,X,Y,P,M,L]; ring

lemma dB_scaled (c t : ℝ) (q u v : State) :
    dB c q u (t • v) = t^2 * dB c q u v := by
  have hP : P (t • v) = t*P v := by simp [P]; ring
  have hM : M (t • v) = t*M v := by simp [M]; ring
  have hL : L (t • v) = t*L v := by simp [L]; ring
  have hj : j (t • v) = t*j v := by simp [j]; ring
  have he : se q u (t • v) = t*se q u v := by simp [se]; ring
  have hp : sp q u (t • v) = t*sp q u v := by simp [sp,hP,hM,hL,hj,he]; ring
  have hm : sm q u (t • v) = t*sm q u v := by simp [sm,hP,hM,hL,hj,he]; ring
  have hl : sl q u (t • v) = t*sl q u v := by simp [sl,hP,hM,hL,hj,he]; ring
  have ha : sa q u (t • v) = t*sa q u v := by simp [sa,hj,he]; ring
  have hr : sr q u (t • v) = t*sr q u v := by simp [sr,he]; ring
  simp [dB,dX,dY,hP,hM,hL,hp,hm,hl,ha,hr]; ring

lemma proj_diff (w q u v : State) (t : ℝ) (he : q-u=t • v) :
    proj w q-proj w u=t • proj w v := by
  rw [sub_eq_iff_eq_add] at he
  subst q
  ext i
  fin_cases i <;> simp [proj,L]
  ring

end BianchiPast
