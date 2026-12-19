import SphereWork.M341.Batches.R09B000

namespace Sphere.Work.M341.Far.Fast.Witness
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem root09 : Eliminated (rootBox 9) :=
  (join 1 (13421773) (by decide +kernel) (join 1 (6710886) (by decide +kernel) (join 6 (13421773) (by decide +kernel) (join 9 (0) (by decide +kernel) cut09S0000 (join 10 (14314811) (by decide +kernel) cut09S0001 (join 9 (10066330) (by decide +kernel) (join 6 (6710886) (by decide +kernel) (join 4 (0) (by decide +kernel) cut09S0002 cut09S0003) cut09S0004) cut09S0005))) cut09S0006) cut09S0007) cut09S0008)

end Sphere.Work.M341.Far.Fast.Witness
