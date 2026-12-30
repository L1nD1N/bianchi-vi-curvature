module
public import BianchiZero.Differentiate

@[expose] public section

namespace BianchiZero.Cert
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

theorem recurrence3 (x z d t : ℝ) :
    lie g3 x z d t = (28*t*(1+t)*d + 4*vt x z t - 4*t*(-2+2*(1+t)*d+z)) *
      phi g3 x z d t + 4*t * phi g4 x z d t := by
  norm_num [lie, diffRun, phi, run, ev, dir, monD, g3, g4, vx, vz, vd, vt]
  ring

end BianchiZero.Cert
