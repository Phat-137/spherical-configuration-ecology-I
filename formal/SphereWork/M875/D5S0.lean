import SphereWork.M875.Core
import SphereWork.M875.D5Data
import SphereWork.M875.D5Accs

namespace Sphere.Work.M875

lemma cert5_d5s0_ok : sumStepF (evalRowZeroF cert5.d) (certChunk0 cert5) d5a1 = true := by decide +kernel

end Sphere.Work.M875
