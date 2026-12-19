import SphereWork.M341.Batches.R08B000

namespace Sphere.Work.M341.Far.Fast.Witness
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem root08 : Eliminated (rootBox 8) :=
  (join 2 (23376255) (by decide +kernel) (join 6 (13198077) (by decide +kernel) (join 9 (0) (by decide +kernel) cut08S0000 (join 9 (9898557) (by decide +kernel) (join 6 (6599038) (by decide +kernel) (join 4 (0) (by decide +kernel) cut08S0001 cut08S0002) cut08S0003) cut08S0004)) cut08S0005) cut08S0006)

end Sphere.Work.M341.Far.Fast.Witness
