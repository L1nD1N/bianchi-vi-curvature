module
public import BianchiZero.Rank
public import BianchiZero.Rec0
public import BianchiZero.Rec1
public import BianchiZero.Rec2
public import BianchiZero.Rec3

@[expose] public section

/-! # On the open chart the ratio has zero velocity -/
noncomputable section
namespace BianchiZero
open Filter Topology Set Cert

lemma finiteValues {f : ℝ → ℝ} {S : Set ℝ} {s : ℝ} (hc : ContinuousAt f s)
    (hs : S.Finite) (hf : ∀ᶠ y in 𝓝 s, f y ∈ S) :
    ∀ᶠ y in 𝓝 s, f y = f s := by
  have hh : (S \ {f s})ᶜ ∈ 𝓝 (f s) :=
    (hs.sdiff.isClosed.isOpen_compl).mem_nhds (by simp)
  filter_upwards [hf, hc hh] with y hy hn
  by_contra h
  exact hn ⟨hy,h⟩

lemma locallyConst {f : ℝ → ℝ} {s : ℝ} (h : ∀ᶠ y in 𝓝 s, HasDerivAt f 0 y) :
    ∀ᶠ y in 𝓝 s, f y = f s := by
  obtain ⟨a,b,⟨ha,hb⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  have hh : ∀ y ∈ Ioo a b, HasDerivAt f 0 y := fun _ hy => hsub hy
  filter_upwards [Ioo_mem_nhds ha hb] with y hy
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun q hq => (hh q hq).differentiableAt.differentiableWithinAt)
    (fun q hq => (hh q hq).deriv) hy ⟨ha,hb⟩

lemma locallyZero {f : ℝ → ℝ} {s a : ℝ} (h : HasDerivAt f a s)
    (he : ∀ᶠ y in 𝓝 s, f y = f s) : a = 0 :=
  h.unique ((hasDerivAt_const s (f s)).congr_of_eventuallyEq he)

namespace Motion
variable {x z v w d : ℝ → ℝ} (m : Motion x z v w d)
include m

theorem near {s : ℝ} (hw : 0 < w s) (hd : 0 < d s) :
    ∀ᶠ y in 𝓝 s, 0 < w y ∧ 0 < d y :=
  ((m.dw s).continuousAt.eventually (lt_mem_nhds hw)).and
    ((m.dd s).continuousAt.eventually (lt_mem_nhds hd))

lemma ratio {s : ℝ} (hd : 0 < d s) :
    HasDerivAt (w/d) (vt (x s) (z s) ((w/d) s)) s := by
  convert (m.dw s).div (m.dd s) hd.ne' using 1
  simp only [Pi.div_apply, vt, fw, fd]
  field_simp
  ring

lemma vEq {s : ℝ} (hw : 0 < w s) (_hd : 0 < d s) :
    v s = (x s)^2 / (4*((w/d) s)) := by
  rw [Pi.div_apply]
  field_simp
  linarith only [m.rel s]

lemma lie_eq {s : ℝ} (hw : 0 < w s) (hd : 0 < d s)
    {g : Form} (hh : ∀ᶠ y in 𝓝 s, phi g (x y) (z y) (d y) ((w/d) y) = 0) :
    lie g (x s) (z s) (d s) ((w/d) s) = 0 := by
  refine lie_zero (m.dx s) (m.dz s) (m.dd s) (m.ratio hd) ?_ ?_ ?_ hh
  · rw [m.vEq hw hd, Pi.div_apply, vx, fx]
    field_simp; ring
  · rw [m.vEq hw hd, Pi.div_apply, vz, fz, energy]
    field_simp; ring
  · rw [Pi.div_apply, vd, fd]
    field_simp; ring

variable (h : ∀ y, curv (x y) (z y) (v y) (w y) (d y) = 0)
include h
set_option maxHeartbeats 1500000 in
lemma chart_zero {s : ℝ} (hw : 0 < w s) (hd : 0 < d s) :
    phi g0 (x s) (z s) (d s) ((w/d) s) = 0 := by
  have he := h s
  rw [m.vEq hw hd] at he
  rw [← mul_zero (4*((w/d) s)), ← he]
  norm_num [g0, phi, run, ev, curv, Pi.div_apply]
  field_simp
  ring

lemma jet_zeros {s : ℝ} (hw : 0 < w s) (hd : 0 < d s) :
    Zeros (x s) (z s) (d s) ((w/d) s) := by
  have step (g f : Form) (c k : ℝ → ℝ → ℝ → ℝ → ℝ)
      (hs : ∀ x z d t, lie g x z d t = k x z d t * phi g x z d t + c x z d t * phi f x z d t)
      (hc : ∀ x z d t, 0 < d → 0 < t → 0 < c x z d t)
      (hg : ∀ y, 0 < w y → 0 < d y → phi g (x y) (z y) (d y) ((w/d) y) = 0)
      (y : ℝ) (hw' : 0 < w y) (hd' : 0 < d y) :
      phi f (x y) (z y) (d y) ((w/d) y) = 0 := by
    have H := m.lie_eq hw' hd' (g := g)
      ((m.near hw' hd').mono fun u hu => hg u hu.1 hu.2)
    rw [hs, hg y hw' hd', mul_zero, zero_add] at H
    exact (mul_eq_zero.mp H).resolve_left (hc _ _ _ _ hd' (div_pos hw' hd')).ne'
  have h0 := fun y => m.chart_zero h (s := y)
  have h1 := step g0 g1 (fun _ _ d t => 2*t*d) (fun x z d t =>
    16*t*(1+t)*d+2*vt x z t) recurrence0 (by intros; positivity) h0
  have h2 := step g1 g2 (fun _ _ _ t => 4*t) (fun x z d t =>
    20*t*(1+t)*d+2*vt x z t-4*t*(-2+2*(1+t)*d+z)) recurrence1 (by intros; positivity) h1
  have h3 := step g2 g3 (fun _ _ _ _ => 2) (fun x z d t =>
    24*t*(1+t)*d+2*vt x z t-4*t*(-2+2*(1+t)*d+z)) recurrence2 (by intros; positivity) h2
  have h4 := step g3 g4 (fun _ _ _ t => 4*t) (fun x z d t =>
    28*t*(1+t)*d+4*vt x z t-4*t*(-2+2*(1+t)*d+z)) recurrence3 (by intros; positivity) h3
  intro i _
  match i with
  | 0 => exact h0 s hw hd
  | 1 => exact h1 s hw hd
  | 2 => exact h2 s hw hd
  | 3 => exact h3 s hw hd
  | _+4 => exact h4 s hw hd

theorem vt_zero {s : ℝ} (hw : 0 < w s) (hd : 0 < d s) :
    vt (x s) (z s) ((w/d) s) = 0 := by
  obtain ⟨S,hS,H⟩ := finite_vt
  have cr := (m.ratio hd).continuousAt
  have cx := (m.dx s).continuousAt
  have cz := (m.dz s).continuousAt
  have cv : ContinuousAt (fun y => vt (x y) (z y) ((w/d) y)) s := by
    unfold vt
    fun_prop
  by_contra hn
  apply hn
  apply locallyZero (m.ratio hd)
  apply finiteValues cr hS
  filter_upwards [m.near hw hd, cv.eventually_ne hn] with y hy hne
  by_contra ht
  exact hne (H _ ht (div_pos hy.1 hy.2) _ _ _ (m.jet_zeros h hy.1 hy.2))

theorem ratio_const {s : ℝ} (hw : 0 < w s) (hd : 0 < d s) :
    ∀ᶠ y in 𝓝 s, (w/d) y = (w/d) s := by
  apply locallyConst
  filter_upwards [m.near hw hd] with y hy
  rw [← m.vt_zero h hy.1 hy.2]
  exact m.ratio hy.2

end Motion
end BianchiZero
