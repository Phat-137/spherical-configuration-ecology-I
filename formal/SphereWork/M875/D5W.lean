import SphereWork.M875.Core
import SphereWork.M875.D5Data

namespace Sphere.Work.M875

lemma cert5_meta_ok : metaCheckF cert5 = true := by decide +kernel
lemma cert5_w_ok : wDataCheckF 5 cert5.wData = true := by decide +kernel

end Sphere.Work.M875
