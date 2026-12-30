module
public import BianchiZero.Slice

@[expose] public section

namespace BianchiZero.Cert
set_option maxHeartbeats 24000000
set_option maxRecDepth 8192

theorem univ2 : Universal g2 4 := by
  constructor
  · unfold Fits g2; decide +kernel
  intro t
  refine ⟨?_, ?_, ?_⟩
  · norm_num [g2, run, point, wp, weight, ev, scale]
    ring
  · norm_num [g2, run, jet, wp, weight, dir, monD, scale, ax, az, ad]
    ring
  · norm_num [g2, run, infinityV, wp, weight, ev]
    ring

end BianchiZero.Cert
