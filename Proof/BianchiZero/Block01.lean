module
public import BianchiZero.Frame

@[expose] public section

noncomputable section
namespace BianchiZero.Frame
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

theorem block01 (s : ℝ) (q : State) :
    block s q 0 1 =
      8*(q 5)^4 - 10*(q 5)^2*(q 3)^2*s^2 + 48*(q 5)^2*(q 3)^2 + 32*(q 5)^2*(q 4)^2*s^2 - 48*(q 5)^2*(q 4)^2 - 8*(q 5)^2*(q 2)^2*s^2 + 16*(q 5)^2*(q 0)*(q 1) - 8*(q 5)^2*(q 0) - 8*(q 5)^2*(q 1)^2 - 16*(q 5)^2 + 20*(q 5)*(q 3)*(q 4)*s^2*(q 0) - 24*(q 5)*(q 3)*(q 4)*s^2*(q 1) - 16*(q 5)*(q 3)*(q 4)*s^2 + 2*(q 3)^4*s^4 - 24*(q 3)^4*s^2 + 72*(q 3)^4 - 2*(q 3)^2*(q 4)^2*s^4 + 24*(q 3)^2*(q 4)^2*s^2 - 144*(q 3)^2*(q 4)^2 + 2*(q 3)^2*(q 2)^2*s^4 - 4*(q 3)^2*s^2*(q 0)^2 + 4*(q 3)^2*s^2*(q 0) + 2*(q 3)^2*s^2*(q 1)^2 + 4*(q 3)^2*s^2*(q 1) + 10*(q 3)^2*s^2 + 24*(q 3)^2*(q 0)^2 - 24*(q 3)^2*(q 0) - 48*(q 3)^2 + 72*(q 4)^4 - 18*(q 4)^2*s^2*(q 0)^2 - 24*(q 4)^2*(q 0)^2 + 24*(q 4)^2*(q 0) + 48*(q 4)^2 + 2*(q 0)^4 - 4*(q 0)^3 - 6*(q 0)^2 + 8*(q 0) + 8 := by
  simp only [block, riemann, sum4]
  norm_num [diffGamma, gamma, bracket, half, sign, field, radial]
  ring

end BianchiZero.Frame
