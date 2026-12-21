import SphereWork.M875.Core
import SphereWork.M875.D5Data
import SphereWork.M875.D5Accs

namespace Sphere.Work.M875

lemma cert5_d5s2_ok : sumStepF d5a2 (certChunk2 cert5) d5a3 = true := by decide +kernel

end Sphere.Work.M875
