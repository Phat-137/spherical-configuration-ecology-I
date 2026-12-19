import SphereWork.M341.Batches.R13B000
import SphereWork.M341.Batches.R13B001
import SphereWork.M341.Batches.R13B002
import SphereWork.M341.Batches.R13B003

namespace Sphere.Work.M341.Far.Fast.Witness
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem root13 : Eliminated (rootBox 13) :=
  (join 1 (14316558) (by decide +kernel) (join 5 (11710449) (by decide +kernel) cut13S0000 (join 4 (0) (by decide +kernel) (join 9 (0) (by decide +kernel) cut13S0001 (join 6 (14316558) (by decide +kernel) (join 9 (10737418) (by decide +kernel) (join 7 (28140336) (by decide +kernel) (join 1 (5859063) (by decide +kernel) (join 6 (7158279) (by decide +kernel) cut13S0002 (join 9 (5368709) (by decide +kernel) cut13S0003 (join 7 (18400659) (by decide +kernel) cut13S0004 cut13S0005))) cut13S0006) cut13S0007) cut13S0008) cut13S0009)) (join 9 (0) (by decide +kernel) (join 6 (14316558) (by decide +kernel) (join 10 (15491468) (by decide +kernel) cut13S0010 (join 4 (10141546) (by decide +kernel) (join 9 (-10737419) (by decide +kernel) cut13S0011 cut13S0012) cut13S0013)) cut13S0014) (join 6 (14316558) (by decide +kernel) (join 9 (10737418) (by decide +kernel) (join 7 (28140336) (by decide +kernel) (join 4 (10141546) (by decide +kernel) (join 6 (7158279) (by decide +kernel) (join 1 (6434215) (by decide +kernel) (join 9 (5368709) (by decide +kernel) cut13S0015 (join 4 (5070773) (by decide +kernel) cut13S0016 cut13S0017)) cut13S0018) (join 1 (6434215) (by decide +kernel) (join 9 (5368709) (by decide +kernel) cut13S0019 (join 6 (10737418) (by decide +kernel) cut13S0020 cut13S0021)) cut13S0022)) cut13S0023) cut13S0024) cut13S0025) cut13S0026)))) cut13S0027)

end Sphere.Work.M341.Far.Fast.Witness
