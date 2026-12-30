module
public import BianchiPast.Secants

@[expose] public section

/-! # A two-dimensional expanding plane transverse to the wave curve -/
noncomputable section
namespace BianchiPast
open BianchiZero Set Filter Metric
open scoped Topology NNReal


structure Regular (w : State) : Prop where
  mem : w ∈ space
  wave : Wave w
  pos : 0 < w 5

def dirs (w : State) : Set State :=
  {v | ‖v‖ = 1 ∧ gd w w v = 0 ∧ gj w w v = 0}

variable {w v : State}

lemma Regular.rows (h : Regular w) :
    D w = 0 ∧ P w = 0 ∧ M w = 0 ∧ w 2 = 0 ∧ E w = 0 ∧
    2*radial w = w 5 ∧ w 0 = 2*w 5 - 1 ∧ K w < 0 := by
  obtain ⟨hd,hp,hk,ha,_⟩ := wave_info h.pos.le h.wave
  obtain ⟨_,hm,hr⟩ := zero_defect h.mem hd
  have he : E w = 0 := by rw [reducedE h.mem,hd,hp,hm]; ring
  refine ⟨hd,hp,hm,hr,he,sub_eq_zero.mp he,?_,by linarith⟩
  unfold D at hd
  unfold P at hp
  linarith

lemma Regular.axis (h : Regular w) :
    (4*w 5-1)^2 + 4*(L w)^2 = 1 := by
  have hc := circle h.mem
  obtain ⟨_,_,hm,_,_,_,hx,_⟩ := h.rows
  rw [hm,hx] at hc
  linear_combination 4*hc

lemma Regular.row_j (h : Regular w) (hv : v ∈ dirs w) : j v = 0 := by
  obtain ⟨hd,hp,hm,hr,_⟩ := h.rows
  simpa [gd,hd,hp,hm,hr] using hv.2.1

lemma Regular.expansion (h : Regular w) (hv : v ∈ dirs w) :
    dX w w v = 2*w 5*X v := by
  obtain ⟨hd,hp,hm,hr,_,he,_⟩ := h.rows
  simp only [dX,sp,sm,X,hd,hp,hm,hr,he,h.row_j hv]
  ring

lemma xpos (v : State) : 0 ≤ X v := by unfold X; positivity

lemma x_zero (hx : X v = 0) : P v = 0 ∧ M v = 0 := by
  unfold X at hx
  constructor <;> apply sq_eq_zero_iff.mp <;> nlinarith [sq_nonneg (P v),sq_nonneg (M v)]

lemma Regular.missing (h : Regular w) (hv : v ∈ dirs w) (hx : X v = 0) :
    (4*w 5-1)*v 5+L w*L v = 0 ∧ se w w v = 0 := by
  obtain ⟨_,_,hm,_,_,_,hw,_⟩ := h.rows
  obtain ⟨hp,hm'⟩ := x_zero hx
  have hj := h.row_j hv
  have hc := hv.2.2
  have hxv : v 0 = 2*v 5 := by unfold j at hj; unfold P at hp; linarith
  simp only [gj,hxv,hw,hm] at hc
  have ha : (4*w 5-1)*v 5+L w*L v = 0 := by linear_combination hc/2
  refine ⟨ha,?_⟩
  have hw4 : L w = 2*w 4 := by unfold L; unfold M at hm; linarith
  have hv4 : L v = 2*v 4 := by unfold L; unfold M at hm'; linarith
  rw [hw4,hv4] at ha
  unfold se
  linear_combination ha

lemma Regular.not_null (h : Regular w) (hv : v ∈ dirs w) (hx : X v = 0)
    (ha : v 5 = 0) (hl : L v = 0) (hr : v 2 = 0) : False := by
  obtain ⟨hp,hm⟩ := x_zero hx
  have hj := h.row_j hv
  unfold j at hj
  unfold P at hp
  unfold M at hm
  unfold L at hl
  have hz : v = 0 := by
    ext i
    fin_cases i <;> simp only [Pi.zero_apply,Fin.isValue,Fin.reduceFinMk] <;> linarith
  simpa [hz] using hv.1

lemma Regular.stable (h : Regular w) (hv : v ∈ dirs w) (hx : X v = 0) :
    0 < w 5 * Y v - dY w w v := by
  obtain ⟨hd,hp,hm,hr,he,_,_,hk⟩ := h.rows
  obtain ⟨hp',hm'⟩ := x_zero hx
  have hse := (h.missing hv hx).2
  have hy : 0 < Y v := by
    by_contra! hle
    unfold Y at hle
    apply h.not_null hv hx <;> apply sq_eq_zero_iff.mp <;>
      linarith only [hle,sq_nonneg (v 5),sq_nonneg (L v),sq_nonneg (v 2)]
  have heq : dY w w v = 2*K w*(v 2)^2 := by
    simp only [dY,sa,sl,sr,he,hd,hp,hm,hr,hse,h.row_j hv,hp',hm']
    ring
  rw [heq]
  exact sub_pos.mpr (lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg
    (by linarith : 2*K w ≤ 0) (sq_nonneg _)) (mul_pos h.pos hy))

lemma Regular.projected (h : Regular w) (hv : v ∈ dirs w) (hx : X v = 0) :
    0 < ‖proj w v‖ := by
  apply norm_pos_iff.mpr
  intro heq
  have hr : v 2 = 0 := congrFun heq 0
  have ht : (4*w 5-1)*L v-4*L w*v 5 = 0 := congrFun heq 1
  have ha := (h.missing hv hx).1
  apply h.not_null hv hx _ _ hr
  · linear_combination (4*w 5-1)*ha - L w*ht - v 5*h.axis
  · linear_combination 4*L w*ha + (4*w 5-1)*ht - L v*h.axis

end BianchiPast
