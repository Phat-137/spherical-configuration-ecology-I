import SphereWork.M341.Batches.R10B000
import SphereWork.M341.Batches.R10B001

namespace Sphere.Work.M341.Far.Fast.Witness
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem root10 : Eliminated (rootBox 10) :=
  (join 1 (13645470) (by decide +kernel) (join 3 (3411367) (by decide +kernel) (join 6 (13645470) (by decide +kernel) (join 9 (0) (by decide +kernel) cut10S0000 (join 9 (10234102) (by decide +kernel) (join 7 (24264249) (by decide +kernel) (join 5 (10557657) (by decide +kernel) cut10S0001 (join 6 (6822735) (by decide +kernel) (join 4 (0) (by decide +kernel) cut10S0002 cut10S0003) cut10S0004)) cut10S0005) cut10S0006)) cut10S0007) cut10S0008) cut10S0009)

end Sphere.Work.M341.Far.Fast.Witness
