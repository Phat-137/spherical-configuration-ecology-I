import SphereWork.M875.Core
import SphereWork.M875.D5Data
import SphereWork.M875.D5Accs
import SphereWork.M875.D5W
import SphereWork.M875.D5S0
import SphereWork.M875.D5S1
import SphereWork.M875.D5S2
import SphereWork.M875.D5S3
import SphereWork.M875.D5S4

namespace Sphere.Work.M875

open Sphere.Tasks

theorem d5_not_cert (h871 : M871) (h872 : M872) (h873 : M873) : ¬ cCertificate 5 (16787 / 2500) :=
  verified_of_certF_split cert5 d5a1 d5a2 d5a3 d5a4
    (by decide) (by decide) (by decide) (by decide)
    cert5_meta_ok cert5_w_ok
    cert5_d5s0_ok cert5_d5s1_ok cert5_d5s2_ok cert5_d5s3_ok cert5_d5s4_ok
    h871 h872 h873 (by decide)

end Sphere.Work.M875
