import SphereWork.M875.Core
import SphereWork.M875.D5Data
import SphereWork.M875.D5Accs

namespace Sphere.Work.M875

lemma cert5_d5s3_ok : sumStepF d5a3 (certChunk3 cert5) d5a4 = true := by decide +kernel

end Sphere.Work.M875
