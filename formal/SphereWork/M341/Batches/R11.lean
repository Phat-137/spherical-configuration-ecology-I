import SphereWork.M341.Batches.R11B000
import SphereWork.M341.Batches.R11B001

namespace Sphere.Work.M341.Far.Fast.Witness
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem root11 : Eliminated (rootBox 11) :=
  (join 1 (13869166) (by decide +kernel) (join 1 (6934583) (by decide +kernel) (join 6 (13869166) (by decide +kernel) (join 9 (0) (by decide +kernel) (join 9 (-10401874) (by decide +kernel) cut11S0000 (join 4 (0) (by decide +kernel) cut11S0001 cut11S0002)) (join 9 (10401874) (by decide +kernel) (join 7 (26738559) (by decide +kernel) (join 5 (10965679) (by decide +kernel) cut11S0003 (join 4 (0) (by decide +kernel) (join 6 (6934583) (by decide +kernel) cut11S0004 cut11S0005) (join 6 (6934583) (by decide +kernel) cut11S0006 cut11S0007))) cut11S0008) cut11S0009)) cut11S0010) cut11S0011) cut11S0012)

end Sphere.Work.M341.Far.Fast.Witness
