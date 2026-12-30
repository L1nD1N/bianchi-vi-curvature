module
public import BianchiZero.Differentiate

@[expose] public section

namespace BianchiZero.Cert
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

theorem recurrence0 (x z d t : ℝ) :
    lie g0 x z d t = (16*t*(1+t)*d + 2*vt x z t) *
      phi g0 x z d t + 2*t*d * phi g1 x z d t := by
  norm_num [lie, diffRun, phi, run, ev, dir, monD, g0, g1, vx, vz, vd, vt]
  ring

end BianchiZero.Cert
