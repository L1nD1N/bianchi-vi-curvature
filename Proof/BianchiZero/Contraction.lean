module
public import BianchiZero.Block01
public import BianchiZero.Block02
public import BianchiZero.Block03
public import BianchiZero.Block12
public import BianchiZero.Block13
public import BianchiZero.Block23
public import BianchiZero.FrameFacts

@[expose] public section

/-! # Exact four-dimensional contraction modulo the two constraints -/
noncomputable section
namespace BianchiZero.Frame
set_option maxHeartbeats 6000000

theorem contraction_eq (s : ℝ) (hs : s^2=3) {q : State} (hq : q ∈ space) :
    contraction s q = 48 * normalizedK q := by
  obtain ⟨hg,hc⟩ := hq
  unfold gauss at hg
  unfold codazzi at hc
  rw [six_blocks,block01,block02,block03,block12,block13,block23]
  unfold normalizedK curv
  linear_combination
    (4*(-42*(q 5)^2*(q 3)^2 + 66*(q 5)^2*(q 4)^2 + 18*(q 5)^2*(q 2)^2 + 24*(q 5)*(q 3)*(q 4)*(q 0) - 44*(q 5)*(q 3)*(q 4)*(q 1) - 32*(q 5)*(q 3)*(q 4) + 11*(q 3)^4*s^2 - 15*(q 3)^4 - 22*(q 3)^2*(q 4)^2*s^2 - 18*(q 3)^2*(q 4)^2 - 2*(q 3)^2*(q 2)^2*s^2 + 42*(q 3)^2*(q 2)^2 + 6*(q 3)^2*(q 0)^2 + 14*(q 3)^2*(q 0)*(q 1) + 8*(q 3)^2*(q 0) + 10*(q 3)^2*(q 1)^2 + 16*(q 3)^2*(q 1) - 6*(q 3)^2 + 11*(q 4)^4*s^2 + 33*(q 4)^4 + 2*(q 4)^2*(q 2)^2*s^2 + 30*(q 4)^2*(q 2)^2 - 30*(q 4)^2*(q 0)^2 + 2*(q 4)^2*(q 0)*(q 1) + 8*(q 4)^2*(q 0) + 2*(q 4)^2*(q 1)^2 - 2*(q 4)^2 + 11*(q 2)^4*s^2 - 15*(q 2)^4 + 2*(q 2)^2*(q 0)^2 - 2*(q 2)^2*(q 0)*(q 1) + 8*(q 2)^2*(q 0) + 6*(q 2)^2*(q 1)^2 - 8*(q 2)^2*(q 1) - 6*(q 2)^2)) * hs +
    (12*(-5*(q 5)^2 + 3*(q 3)^2 + 7*(q 4)^2 + 3*(q 2)^2 + (q 0)^2 + (q 0)*(q 1) + 4*(q 0) + (q 1)^2 + 1)) * hg +
    (24*(18*(q 5)*(q 0) - 11*(q 5)*(q 1) - 8*(q 5) - 24*(q 3)*(q 4))) * hc

def kretschmann (q : State) : ℝ := contraction (Real.sqrt 3) q

theorem kretschmann_eq {q : State} (h : q ∈ space) :
    kretschmann q = 48 * normalizedK q :=
  contraction_eq _ (Real.sq_sqrt (by norm_num)) h

end BianchiZero.Frame
