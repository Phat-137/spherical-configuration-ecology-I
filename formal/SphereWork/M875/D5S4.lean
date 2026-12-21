import SphereWork.M875.Core
import SphereWork.M875.D5Data
import SphereWork.M875.D5Accs

namespace Sphere.Work.M875

lemma cert5_d5s4_ok : sumStepF d5a4 (certChunk4 cert5) (constRowKF 5 (KValF.ofFQ cert5.diffRhs)) = true := by decide +kernel

end Sphere.Work.M875
