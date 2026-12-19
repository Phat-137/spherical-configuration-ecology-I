import SphereWork.M341.Batches.R12B000
import SphereWork.M341.Batches.R12B001
import SphereWork.M341.Batches.R12B002

namespace Sphere.Work.M341.Far.Fast.Witness
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem root12 : Eliminated (rootBox 12) :=
  (join 1 (14092862) (by decide +kernel) (join 4 (0) (by decide +kernel) (join 9 (0) (by decide +kernel) cut12S0000 (join 6 (14092862) (by decide +kernel) (join 9 (10569646) (by decide +kernel) (join 7 (27702352) (by decide +kernel) (join 5 (11349139) (by decide +kernel) cut12S0001 (join 6 (7046431) (by decide +kernel) (join 1 (4685643) (by decide +kernel) cut12S0002 cut12S0003) cut12S0004)) cut12S0005) cut12S0006) cut12S0007)) (join 9 (0) (by decide +kernel) cut12S0008 (join 6 (14092862) (by decide +kernel) (join 5 (11349139) (by decide +kernel) cut12S0009 (join 4 (9828644) (by decide +kernel) (join 9 (10569646) (by decide +kernel) (join 7 (26873991) (by decide +kernel) (join 6 (7046431) (by decide +kernel) (join 1 (5616438) (by decide +kernel) cut12S0010 cut12S0011) (join 1 (5616627) (by decide +kernel) cut12S0012 cut12S0013)) cut12S0014) cut12S0015) cut12S0016)) cut12S0017))) cut12S0018)

end Sphere.Work.M341.Far.Fast.Witness
