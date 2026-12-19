import SphereWork.M341.Batches.R06B000

namespace Sphere.Work.M341.Far.Fast.Witness
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem root06 : Eliminated (rootBox 6) :=
  (join 1 (12750685) (by decide +kernel) (join 6 (12750685) (by decide +kernel) (join 9 (0) (by decide +kernel) cut06S0000 cut06S0001) cut06S0002) cut06S0003)

end Sphere.Work.M341.Far.Fast.Witness
