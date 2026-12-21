import SphereWork.M875.D5Chain
import SphereWork.M875.D5Eq0
import SphereWork.M875.D5Eq5
import SphereWork.M875.D5Eq9
import SphereWork.M875.D5Eq13
import SphereWork.M875.D5Eq17
import SphereWork.M875.D5Eq20

namespace Sphere.Work.M875

lemma cert5_d5s1_ok : sumStepF d5a1 (certChunk1 cert5) d5a2 = true :=
  chainD5 okD5Eq0 okD5Eq5 okD5Eq9 okD5Eq13 okD5Eq17 okD5Eq20

end Sphere.Work.M875
