import SphereWork.M875.D6Chain
import SphereWork.M875.D6Eq0
import SphereWork.M875.D6Eq5
import SphereWork.M875.D6Eq9
import SphereWork.M875.D6Eq13
import SphereWork.M875.D6Eq17
import SphereWork.M875.D6Eq20

namespace Sphere.Work.M875

lemma cert6_d6s1_ok : sumStepF d6a1 (certChunk1 cert6) d6a2 = true :=
  chainD6 okD6Eq0 okD6Eq5 okD6Eq9 okD6Eq13 okD6Eq17 okD6Eq20

end Sphere.Work.M875
