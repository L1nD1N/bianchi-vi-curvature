module
public import BianchiPast.Alternatives

@[expose] public section

/-! # A direct source test at Robinson–Trautman -/
noncomputable section
namespace BianchiPast
open BianchiZero Set Filter Metric
open scoped Topology NNReal


def U (q : State) : ℝ := q 1-2/3
def W (q : State) : ℝ := q 5^2-2/3
def H (q : State) : ℝ := 3*q 3^2+4*q 4^2-4*q 5*q 3*q 4
def I (q : State) : ℝ := 4*U q^2+23*W q^2+12*U q*W q
def hB (q : State) : ℝ := 12*q 4^2+12*q 0+6*q 1
def hN (q : State) : ℝ := 16*q 4^2+32*q 5^2-16*q 0-16
def hC (q : State) : ℝ := -24*q 5^3-24*q 5*q 4^2-8*q 5*q 1+16*q 5
def dH (q : State) : ℝ := hB q*q 3^2 + hN q*q 4^2 + hC q*(q 3*q 4)
def iU (q : State) : ℝ := 16/3 - 16*U q + 16*W q
def iW (q : State) : ℝ := 92/3 + 184*W q
def iC (q : State) : ℝ := 16 + 164*W q
def dI (q : State) : ℝ :=
  (8*U q+12*W q)*field q 1 + (46*W q+12*U q)*(2*q 5*field q 5)

variable {q : State} {f : ℝ → State}

lemma dI_id (hq : q ∈ space) (hx : q 0 = 0) (hb : q 3 = 0) (hn : q 4 = 0) :
    dI q = iU q*U q^2 + iW q*W q^2 + iC q*(U q*W q) := by
  have hg := hq.1
  simp [gauss,hx,hb,hn] at hg
  simp [dI,iU,iW,iC,U,W,field,radial,hx,hn]
  linear_combination 2*(8*(q 1-2/3)+12*(q 5^2-2/3))*hg

lemma Path.H' (h : Path f) (t : ℝ) :
    HasDerivAt (fun s => H (f s)) (dH (f t)) t := by
  have hh := ((((h.at_i t 3).pow 2).const_mul 3).add
    (((h.at_i t 4).pow 2).const_mul 4)).sub
    ((((h.at_i t 5).const_mul 4).mul (h.at_i t 3)).mul (h.at_i t 4))
  convert hh using 1
  · funext y; simp [H]
  · simp [dH,hB,hN,hC,field,radial]; ring

lemma Path.I' (h : Path f) (t : ℝ) :
    HasDerivAt (fun s => I (f s)) (dI (f t)) t := by
  have u := (h.at_i t 1).sub_const (2/3)
  have w := ((h.at_i t 5).pow 2).sub_const (2/3)
  have hh := ((((u.pow 2).const_mul 4).add ((w.pow 2).const_mul 23))).add
    ((u.const_mul 12).mul w)
  convert hh using 1
  · funext y; simp [I,U,W]
  · simp [dI,U,W]; ring

lemma of_small_cross {c d k x y : ℝ} (hc : 3 ≤ c) (hd : 3 ≤ d) (hk : |k| ≤ 5) :
    0 ≤ c*x^2+d*y^2+k*(x*y) := by
  have h := mul_le_mul_of_nonneg_right hk (abs_nonneg (x*y))
  rw [← abs_mul,abs_mul x y] at h
  have hs := sq_nonneg (|x|-|y|)
  rw [sub_sq,sq_abs,sq_abs] at hs
  nlinarith only [hs,(abs_le.mp h).1,mul_le_mul_of_nonneg_right hc (sq_nonneg x),
    mul_le_mul_of_nonneg_right hd (sq_nonneg y),sq_nonneg x,sq_nonneg y]

lemma H_zero (ha : |q 5| ≤ 1) (hh : H q ≤ 0) : q 3 = 0 ∧ q 4 = 0 := by
  have hl := mul_le_mul_of_nonneg_right ha (abs_nonneg (q 3*q 4))
  rw [← abs_mul,abs_mul (q 3) (q 4)] at hl
  have hs := sq_nonneg (|q 3|-|q 4|)
  rw [sub_sq,sq_abs,sq_abs] at hs
  unfold H at hh
  have ht := le_trans (le_abs_self _) hl
  constructor <;> apply sq_eq_zero_iff.mp <;>
    nlinarith only [hs,ht,hh,sq_nonneg (q 3),sq_nonneg (q 4)]

lemma rtInterior {p : State} (h : RobinsonTrautman p) :
    ∀ᶠ q in 𝓝 p, |q 5| ≤ 1 ∧ 0 ≤ dH q ∧
      4 ≤ iU q ∧ 25 ≤ iW q ∧ |iC q| ≤ 18 := by
  obtain ⟨hx,hz,hb,hn,ha,hr⟩ := h
  have h1 : |p 5| < 1 := by rw [abs_lt]; constructor <;> nlinarith
  have h2 : 3 < hB p := by unfold hB; rw [hx,hn]; linarith
  have h3 : 3 < hN p := by unfold hN; rw [hx,hn]; linarith
  have h4 : |hC p| < 5 := by
    have hc : hC p = -16/3*p 5 := by
      unfold hC
      rw [hn]
      linear_combination -8*p 5*ha - 8/3*p 5*hz
    rw [hc,abs_lt]
    constructor <;> nlinarith
  have h5 : 4 < iU p := by unfold iU U W; linarith
  have h6 : 25 < iW p := by unfold iW W; linarith
  have h7 : |iC p| < 18 := by rw [abs_lt]; unfold iC W; constructor <;> linarith
  have hh : IsOpen {q : State | |q 5| < 1 ∧ 3 < hB q ∧ 3 < hN q ∧ |hC q| < 5 ∧
      4 < iU q ∧ 25 < iW q ∧ |iC q| < 18} := by
    unfold hB hN hC iU iW iC W U
    simp only [Set.ofPred_and]
    repeat' first | apply IsOpen.inter | apply isOpen_lt <;> fun_prop
  filter_upwards [hh.mem_nhds (show p ∈ _ from ⟨h1,h2,h3,h4,h5,h6,h7⟩)] with q hq
  obtain ⟨ha,hb,hn,hc,hu,hw,hi⟩ := hq
  exact ⟨ha.le,of_small_cross hb.le hn.le hc.le,hu.le,hw.le,hi.le⟩

lemma source_I (hq : q ∈ space) (hx : q 0 = 0) (hb : q 3 = 0) (hn : q 4 = 0)
    (hu : 4 ≤ iU q) (hw : 25 ≤ iW q) (hc : |iC q| ≤ 18) : 0 ≤ dI q := by
  rw [dI_id hq hx hb hn]
  have h := mul_le_mul_of_nonneg_right hc (abs_nonneg (U q*W q))
  rw [← abs_mul,abs_mul (U q) (W q)] at h
  have hs := sq_nonneg (2*|U q|-5*|W q|)
  rw [sub_sq,mul_pow,mul_pow,sq_abs,sq_abs] at hs
  nlinarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg (U q)),
    mul_le_mul_of_nonneg_right hw (sq_nonneg (W q)),hs,(abs_le.mp h).1,
    mul_nonneg (abs_nonneg (U q)) (abs_nonneg (W q))]

end BianchiPast
