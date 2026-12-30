module
public import BianchiZero.Frame

@[expose] public section

noncomputable section
namespace BianchiZero.Frame
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

theorem block23 (s : ℝ) (q : State) :
    block s q 2 3 =
      2*(q 5)^4 - 2*(q 5)^2*(q 3)^2*s^2 + 44*(q 5)^2*(q 4)^2*s^2 - 4*(q 5)^2*(q 2)^2*s^2 - 2*(q 5)^2*(q 0)^2 - 4*(q 5)^2*(q 0)*(q 1) + 4*(q 5)^2*(q 0) - 4*(q 5)^2*(q 1)^2 - 4*(q 5)^2 - 40*(q 5)*(q 3)*(q 4)*s^2*(q 1) - 16*(q 5)*(q 3)*(q 4)*s^2 - 18*(q 3)^2*(q 4)^2*s^4 + 2*(q 3)^2*(q 2)^2*s^4 + 2*(q 3)^2*s^2*(q 1)^2 + 4*(q 3)^2*s^2*(q 1) + 2*(q 3)^2*s^2 + 18*(q 4)^4*s^4 + 12*(q 4)^2*(q 2)^2*s^4 - 18*(q 4)^2*s^2*(q 0)^2 + 12*(q 4)^2*s^2*(q 0)*(q 1) + 12*(q 4)^2*s^2*(q 0) + 12*(q 4)^2*s^2*(q 1)^2 - 12*(q 4)^2*s^2 + 2*(q 2)^4*s^4 + 4*(q 2)^2*s^2*(q 0)*(q 1) + 4*(q 2)^2*s^2*(q 0) + 4*(q 2)^2*s^2*(q 1)^2 - 4*(q 2)^2*s^2 + 2*(q 0)^2*(q 1)^2 + 4*(q 0)^2*(q 1) + 2*(q 0)^2 + 4*(q 0)*(q 1)^3 + 4*(q 0)*(q 1)^2 - 4*(q 0)*(q 1) - 4*(q 0) + 2*(q 1)^4 - 4*(q 1)^2 + 2 := by
  simp only [block, riemann, sum4]
  norm_num [diffGamma, gamma, bracket, half, sign, field, radial]
  ring

end BianchiZero.Frame
