module
public import BianchiZero.Frame

@[expose] public section

noncomputable section
namespace BianchiZero.Frame
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

theorem block03 (s : ℝ) (q : State) :
    block s q 0 3 =
      50*(q 5)^4 - 18*(q 5)^2*(q 3)^2*s^2 + 120*(q 5)^2*(q 4)^2 + 52*(q 5)^2*(q 2)^2*s^2 - 120*(q 5)^2*(q 2)^2 + 20*(q 5)^2*(q 1)^2 - 20*(q 5)^2*(q 1) - 40*(q 5)^2 + 24*(q 5)*(q 3)*(q 4)*s^2*(q 0) + 12*(q 5)*(q 3)*(q 4)*s^2*(q 1) + 2*(q 3)^2*(q 2)^2*s^4 + 72*(q 4)^4 - 2*(q 4)^2*(q 2)^2*s^4 + 72*(q 4)^2*(q 2)^2*s^2 - 144*(q 4)^2*(q 2)^2 - 8*(q 4)^2*s^2*(q 0)^2 - 8*(q 4)^2*s^2*(q 0)*(q 1) - 2*(q 4)^2*s^2*(q 1)^2 + 24*(q 4)^2*(q 1)^2 - 24*(q 4)^2*(q 1) - 48*(q 4)^2 + 18*(q 2)^4*s^4 - 72*(q 2)^4*s^2 + 72*(q 2)^4 + 2*(q 2)^2*s^2*(q 0)^2 + 4*(q 2)^2*s^2*(q 0) + 12*(q 2)^2*s^2*(q 1)^2 - 12*(q 2)^2*s^2*(q 1) - 22*(q 2)^2*s^2 - 24*(q 2)^2*(q 1)^2 + 24*(q 2)^2*(q 1) + 48*(q 2)^2 + 2*(q 1)^4 - 4*(q 1)^3 - 6*(q 1)^2 + 8*(q 1) + 8 := by
  simp only [block, riemann, sum4]
  norm_num [diffGamma, gamma, bracket, half, sign, field, radial]
  ring

end BianchiZero.Frame
