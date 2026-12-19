import SphereWork.M341.Batches.R24B000
import SphereWork.M341.Batches.R24B001
import SphereWork.M341.Batches.R24B002
import SphereWork.M341.Batches.R24B003
import SphereWork.M341.Batches.R24B004
import SphereWork.M341.Batches.R24B005
import SphereWork.M341.Batches.R24B006
import SphereWork.M341.Batches.R24B007
import SphereWork.M341.Batches.R24B008
import SphereWork.M341.Batches.R24B009

namespace Sphere.Work.M341.Far.Fast.Witness
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem root24 : Eliminated (rootBox 24) :=
  (join 6 (16777216) (by decide +kernel) (join 4 (0) (by decide +kernel) (join 9 (0) (by decide +kernel) (join 1 (16777216) (by decide +kernel) (join 9 (-12582912) (by decide +kernel) (join 4 (-12582912) (by decide +kernel) cut24S0000 cut24S0001) (join 7 (30870904) (by decide +kernel) (join 4 (-12582912) (by decide +kernel) cut24S0002 cut24S0003) cut24S0004)) cut24S0005) (join 1 (16777216) (by decide +kernel) (join 9 (12582912) (by decide +kernel) (join 4 (-12582912) (by decide +kernel) cut24S0006 (join 5 (14626038) (by decide +kernel) cut24S0007 (join 1 (8388608) (by decide +kernel) cut24S0008 cut24S0009))) (join 4 (-12582912) (by decide +kernel) cut24S0010 (join 5 (14626038) (by decide +kernel) cut24S0011 (join 6 (8388608) (by decide +kernel) cut24S0012 (join 1 (8388608) (by decide +kernel) cut24S0013 cut24S0014))))) cut24S0015)) (join 9 (0) (by decide +kernel) (join 1 (16777216) (by decide +kernel) (join 9 (-12582912) (by decide +kernel) (join 4 (12582912) (by decide +kernel) (join 5 (14626038) (by decide +kernel) cut24S0016 (join 6 (8388608) (by decide +kernel) cut24S0017 cut24S0018)) (join 6 (8388608) (by decide +kernel) cut24S0019 cut24S0020)) (join 7 (30870904) (by decide +kernel) (join 4 (12582912) (by decide +kernel) (join 5 (17271490) (by decide +kernel) cut24S0021 (join 1 (8388608) (by decide +kernel) cut24S0022 cut24S0023)) (join 1 (8388608) (by decide +kernel) cut24S0024 cut24S0025)) cut24S0026)) cut24S0027) (join 1 (16777216) (by decide +kernel) (join 9 (12582912) (by decide +kernel) (join 4 (12582912) (by decide +kernel) (join 5 (14626038) (by decide +kernel) cut24S0028 (join 1 (8388608) (by decide +kernel) (join 7 (32870183) (by decide +kernel) (join 6 (8388608) (by decide +kernel) cut24S0029 cut24S0030) cut24S0031) cut24S0032)) (join 1 (8388608) (by decide +kernel) (join 7 (32870183) (by decide +kernel) (join 6 (8388608) (by decide +kernel) cut24S0033 cut24S0034) cut24S0035) cut24S0036)) (join 4 (12582912) (by decide +kernel) (join 5 (14626038) (by decide +kernel) cut24S0037 (join 6 (8388608) (by decide +kernel) cut24S0038 (join 1 (8388608) (by decide +kernel) cut24S0039 cut24S0040))) (join 6 (8388608) (by decide +kernel) cut24S0041 cut24S0042))) cut24S0043))) (join 4 (0) (by decide +kernel) (join 1 (16777216) (by decide +kernel) (join 9 (0) (by decide +kernel) cut24S0044 (join 4 (-12582912) (by decide +kernel) cut24S0045 (join 5 (14626038) (by decide +kernel) cut24S0046 (join 6 (25165824) (by decide +kernel) (join 1 (8388608) (by decide +kernel) cut24S0047 cut24S0048) cut24S0049)))) cut24S0050) (join 1 (16777216) (by decide +kernel) (join 9 (0) (by decide +kernel) (join 4 (12582912) (by decide +kernel) cut24S0051 cut24S0052) (join 4 (12582912) (by decide +kernel) cut24S0053 cut24S0054)) cut24S0055)))

end Sphere.Work.M341.Far.Fast.Witness
