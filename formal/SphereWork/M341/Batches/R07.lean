import SphereWork.M341.Batches.R07B000

namespace Sphere.Work.M341.Far.Fast.Witness
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem root07 : Eliminated (rootBox 7) :=
  (join 2 (23264407) (by decide +kernel) (join 6 (12974381) (by decide +kernel) (join 9 (0) (by decide +kernel) cut07S0000 (join 9 (9730785) (by decide +kernel) (join 6 (5281916) (by decide +kernel) cut07S0001 cut07S0002) cut07S0003)) cut07S0004) cut07S0005)

end Sphere.Work.M341.Far.Fast.Witness
