import SphereWork.M341.Batches.R05B000

namespace Sphere.Work.M341.Far.Fast.Witness
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem root05 : Eliminated (rootBox 5) :=
  (join 1 (12526988) (by decide +kernel) (join 6 (12526988) (by decide +kernel) (join 6 (6263494) (by decide +kernel) (join 9 (0) (by decide +kernel) cut05S0000 cut05S0001) cut05S0002) cut05S0003) cut05S0004)

end Sphere.Work.M341.Far.Fast.Witness
