import SphereWork.M729.Chart000
import SphereWork.M729.Chart001
import SphereWork.M729.Chart002
import SphereWork.M729.Chart003
import SphereWork.M729.Chart004
import SphereWork.M729.Chart005
import SphereWork.M729.Chart006
import SphereWork.M729.Chart007
import SphereWork.M729.Chart008
import SphereWork.M729.Chart009
import SphereWork.M729.Chart010
import SphereWork.M729.Chart011
import SphereWork.M729.Chart012
import SphereWork.M729.Chart013
import SphereWork.M729.Chart014
import SphereWork.M729.Chart015
import SphereWork.M729.Chart016
import SphereWork.M729.Chart017
import SphereWork.M729.Chart018
import SphereWork.M729.Chart019
import SphereWork.M729.Chart020
import SphereWork.M729.Chart021
import SphereWork.M729.Chart022
import SphereWork.M729.Chart023
import SphereWork.M729.Chart024
import SphereWork.M729.Chart025
import SphereWork.M729.Chart026
import SphereWork.M729.Chart027
import SphereWork.M729.Chart028
import SphereWork.M729.Chart029
import SphereWork.M729.Chart030
import SphereWork.M729.Chart031
import SphereWork.M729.Chart032
import SphereWork.M729.Chart033
import SphereWork.M729.Chart034
import SphereWork.M729.Chart035
import SphereWork.M729.Chart036
import SphereWork.M729.Chart037
import SphereWork.M729.Chart038
import SphereWork.M729.Chart039
import SphereWork.M729.Chart040
import SphereWork.M729.Chart041
import SphereWork.M729.Chart042
import SphereWork.M729.Chart043
import SphereWork.M729.Chart044
import SphereWork.M729.Chart045
import SphereWork.M729.Chart046
import SphereWork.M729.Chart047
import SphereWork.M729.Chart048
import SphereWork.M729.Chart049
import SphereWork.M729.Chart050
import SphereWork.M729.Chart051
import SphereWork.M729.Chart052
import SphereWork.M729.Chart053
import SphereWork.M729.Chart054
import SphereWork.M729.Chart055
import SphereWork.M729.Chart056
import SphereWork.M729.Chart057
import SphereWork.M729.Chart058
import SphereWork.M729.Chart059
import SphereWork.M729.Chart060
import SphereWork.M729.Chart061
import SphereWork.M729.Chart062
import SphereWork.M729.Chart063
import SphereWork.M729.Chart064
import SphereWork.M729.Chart065
import SphereWork.M729.Chart066

namespace Sphere.Proofs.M729Work

/-! Subtrees of the M729 angular cover. See SphereProofs/M729.lean for the
    source and modifications, and Decode.lean and Tree.lean for the format. -/

set_option maxRecDepth 60000
set_option maxHeartbeats 90000000

theorem atlas : Covered lookup start :=
  (.join 5 (.join 6 (.join 5 tile0000 (.join 6 tile0001 (.join 0 (.join 4 (.join 5 (.join 6 (.join 0 (.join 1 (.join 2 (.join 3 (.join 4 (.join 5 tile0002 (.join 6 tile0003 (.join 0 tile0004 (.join 1 tile0005 (.join 2 (.join 3 (.join 4 (.join 5 (.join 6 (.join 0 tile0006 (.join 1 tile0007 (.join 2 (.join 3 (.join 4 (.join 5 tile0008 (.join 6 tile0009 (.join 0 (.join 1 tile0010 (.join 2 tile0011 (.join 3 tile0012 (.join 4 (.join 5 tile0013 (.join 6 tile0014 (.join 0 tile0015 (.join 1 tile0016 tile0017)))) tile0018)))) (.join 1 tile0019 (.join 2 tile0020 (.join 3 tile0021 (.join 4 (.join 5 tile0022 (.join 6 tile0023 (.join 0 tile0024 tile0025))) tile0026))))))) tile0027) (.join 4 (.join 5 tile0028 (.join 6 tile0029 (.join 0 (.join 1 tile0030 (.join 2 tile0031 (.join 3 (.join 4 (.join 5 tile0032 (.join 6 tile0033 (.join 0 tile0034 (.join 1 tile0035 tile0036)))) tile0037) tile0038))) (.join 1 tile0039 (.join 2 tile0040 (.join 3 (.join 4 (.join 5 tile0041 (.join 6 tile0042 (.join 0 (.join 1 tile0043 tile0044) tile0045))) tile0046) tile0047)))))) tile0048)) (.join 3 (.join 4 (.join 5 tile0049 (.join 6 tile0050 (.join 0 (.join 1 tile0051 (.join 2 (.join 3 tile0052 (.join 4 (.join 5 tile0053 (.join 6 tile0054 tile0055)) tile0056)) tile0057)) (.join 1 tile0058 (.join 2 (.join 3 tile0059 (.join 4 (.join 5 tile0060 (.join 6 tile0061 (.join 0 tile0062 tile0063))) tile0064)) tile0065))))) tile0066) (.join 4 (.join 5 tile0067 (.join 6 tile0068 (.join 0 (.join 1 tile0069 (.join 2 (.join 3 (.join 4 (.join 5 tile0070 tile0071) tile0072) tile0073) tile0074)) (.join 1 (.join 2 (.join 3 (.join 4 (.join 5 tile0075 (.join 6 tile0076 (.join 0 tile0077 tile0078))) tile0079) tile0080) tile0081) (.join 2 (.join 3 (.join 4 (.join 5 (.join 6 (.join 0 tile0082 (.join 1 tile0083 tile0084)) (.join 0 (.join 1 tile0085 tile0086) (.join 1 tile0087 tile0088))) (.join 6 (.join 0 (.join 1 tile0089 (.join 2 tile0090 tile0091)) (.join 1 tile0092 tile0093)) (.join 0 (.join 1 (.join 2 (.join 3 (.join 4 (.join 5 tile0094 tile0095) tile0096) tile0097) tile0098) tile0099) (.join 1 tile0100 tile0101)))) tile0102) tile0103) tile0104))))) tile0105))))) (.join 0 tile0106 (.join 1 tile0107 (.join 2 (.join 3 (.join 4 (.join 5 tile0108 (.join 6 (.join 0 (.join 1 tile0109 (.join 2 tile0110 (.join 3 tile0111 (.join 4 (.join 5 tile0112 (.join 6 (.join 0 tile0113 tile0114) tile0115)) tile0116)))) (.join 1 tile0117 (.join 2 tile0118 (.join 3 tile0119 (.join 4 (.join 5 tile0120 (.join 6 (.join 0 tile0121 tile0122) tile0123)) tile0124))))) tile0125)) tile0126) (.join 4 (.join 5 tile0127 (.join 6 (.join 0 (.join 1 tile0128 (.join 2 tile0129 (.join 3 (.join 4 (.join 5 tile0130 tile0131) tile0132) tile0133))) (.join 1 (.join 2 tile0134 (.join 3 (.join 4 (.join 5 tile0135 tile0136) tile0137) tile0138)) (.join 2 tile0139 (.join 3 (.join 4 (.join 5 tile0140 (.join 6 (.join 0 tile0141 tile0142) tile0143)) tile0144) tile0145)))) tile0146)) tile0147)) (.join 3 (.join 4 (.join 5 tile0148 (.join 6 (.join 0 (.join 1 tile0149 (.join 2 (.join 3 tile0150 (.join 4 tile0151 tile0152)) tile0153)) (.join 1 (.join 2 (.join 3 tile0154 (.join 4 tile0155 tile0156)) tile0157) (.join 2 (.join 3 tile0158 (.join 4 (.join 5 tile0159 (.join 6 tile0160 tile0161)) tile0162)) tile0163))) tile0164)) tile0165) (.join 4 (.join 5 tile0166 (.join 6 (.join 0 tile0167 (.join 1 (.join 2 (.join 3 (.join 4 (.join 5 tile0168 tile0169) tile0170) tile0171) tile0172) (.join 2 (.join 3 (.join 4 (.join 5 tile0173 tile0174) tile0175) tile0176) tile0177))) tile0178)) tile0179)))))) (.join 6 (.join 0 tile0180 (.join 1 tile0181 (.join 2 (.join 3 (.join 4 (.join 5 (.join 6 tile0182 (.join 0 (.join 1 (.join 2 tile0183 (.join 3 tile0184 (.join 4 tile0185 tile0186))) (.join 2 tile0187 (.join 3 tile0188 (.join 4 (.join 5 (.join 6 tile0189 (.join 0 (.join 1 tile0190 tile0191) (.join 1 (.join 2 tile0192 tile0193) tile0194))) (.join 6 tile0195 (.join 0 tile0196 tile0197))) (.join 5 tile0198 tile0199))))) (.join 1 (.join 2 tile0200 (.join 3 tile0201 (.join 4 (.join 5 tile0202 tile0203) tile0204))) (.join 2 tile0205 (.join 3 tile0206 (.join 4 (.join 5 (.join 6 tile0207 (.join 0 (.join 1 tile0208 tile0209) (.join 1 tile0210 tile0211))) tile0212) tile0213)))))) tile0214) tile0215) (.join 4 (.join 5 (.join 6 tile0216 (.join 0 (.join 1 tile0217 (.join 2 tile0218 (.join 3 (.join 4 (.join 5 (.join 6 tile0219 tile0220) tile0221) tile0222) tile0223))) (.join 1 (.join 2 tile0224 (.join 3 (.join 4 (.join 5 (.join 6 tile0225 tile0226) tile0227) tile0228) tile0229)) (.join 2 tile0230 (.join 3 (.join 4 (.join 5 (.join 6 tile0231 (.join 0 tile0232 tile0233)) tile0234) tile0235) tile0236))))) tile0237) tile0238)) (.join 3 (.join 4 (.join 5 (.join 6 tile0239 (.join 0 (.join 1 tile0240 (.join 2 (.join 3 tile0241 (.join 4 (.join 5 tile0242 tile0243) tile0244)) tile0245)) (.join 1 (.join 2 (.join 3 tile0246 (.join 4 (.join 5 tile0247 tile0248) tile0249)) tile0250) (.join 2 (.join 3 tile0251 (.join 4 (.join 5 (.join 6 tile0252 (.join 0 tile0253 tile0254)) tile0255) tile0256)) tile0257)))) tile0258) tile0259) (.join 4 (.join 5 (.join 6 tile0260 (.join 0 (.join 1 tile0261 tile0262) (.join 1 (.join 2 (.join 3 (.join 4 (.join 5 (.join 6 tile0263 (.join 0 tile0264 tile0265)) tile0266) tile0267) tile0268) tile0269) (.join 2 (.join 3 (.join 4 (.join 5 (.join 6 (.join 0 tile0270 tile0271) tile0272) tile0273) tile0274) tile0275) tile0276)))) tile0277) tile0278))))) (.join 0 tile0279 (.join 1 tile0280 (.join 2 (.join 3 (.join 4 (.join 5 (.join 6 (.join 0 (.join 1 (.join 2 tile0281 (.join 3 tile0282 (.join 4 (.join 5 (.join 6 tile0283 tile0284) tile0285) tile0286))) (.join 2 tile0287 (.join 3 tile0288 (.join 4 (.join 5 (.join 6 (.join 0 (.join 1 tile0289 tile0290) (.join 1 tile0291 (.join 2 tile0292 tile0293))) tile0294) (.join 6 tile0295 tile0296)) tile0297)))) (.join 1 (.join 2 tile0298 (.join 3 tile0299 (.join 4 (.join 5 (.join 6 tile0300 tile0301) (.join 6 tile0302 tile0303)) tile0304))) (.join 2 tile0305 (.join 3 tile0306 (.join 4 (.join 5 (.join 6 (.join 0 (.join 1 (.join 2 tile0307 (.join 3 tile0308 (.join 4 (.join 5 tile0309 tile0310) tile0311))) (.join 2 tile0312 (.join 3 tile0313 (.join 4 (.join 5 tile0314 tile0315) tile0316)))) (.join 1 (.join 2 tile0317 tile0318) tile0319)) tile0320) tile0321) tile0322))))) tile0323) tile0324) tile0325) (.join 4 (.join 5 (.join 6 (.join 0 (.join 1 tile0326 tile0327) (.join 1 (.join 2 tile0328 (.join 3 (.join 4 (.join 5 (.join 6 tile0329 tile0330) tile0331) tile0332) tile0333)) (.join 2 tile0334 (.join 3 (.join 4 (.join 5 (.join 6 (.join 0 tile0335 tile0336) tile0337) tile0338) tile0339) tile0340)))) tile0341) tile0342) tile0343)) (.join 3 (.join 4 (.join 5 (.join 6 (.join 0 tile0344 (.join 1 (.join 2 (.join 3 tile0345 (.join 4 (.join 5 tile0346 tile0347) tile0348)) tile0349) (.join 2 (.join 3 tile0350 (.join 4 (.join 5 (.join 6 (.join 0 tile0351 tile0352) tile0353) tile0354) tile0355)) tile0356))) tile0357) tile0358) tile0359) (.join 4 (.join 5 (.join 6 (.join 0 tile0360 (.join 1 (.join 2 (.join 3 (.join 4 (.join 5 (.join 6 tile0361 tile0362) tile0363) tile0364) tile0365) tile0366) tile0367)) tile0368) tile0369) tile0370))))))) tile0371) tile0372) tile0373))))) tile0374) tile0375) tile0376) (.join 2 (.join 3 (.join 4 (.join 5 tile0377 (.join 6 tile0378 (.join 0 tile0379 (.join 1 (.join 2 (.join 3 (.join 4 (.join 5 (.join 6 (.join 0 (.join 1 (.join 2 tile0380 tile0381) tile0382) (.join 1 (.join 2 (.join 3 (.join 4 (.join 5 tile0383 (.join 6 tile0384 (.join 0 tile0385 tile0386))) tile0387) (.join 4 (.join 5 tile0388 (.join 6 tile0389 (.join 0 tile0390 tile0391))) tile0392)) (.join 3 (.join 4 (.join 5 tile0393 (.join 6 tile0394 (.join 0 tile0395 tile0396))) tile0397) (.join 4 (.join 5 tile0398 (.join 6 tile0399 (.join 0 tile0400 (.join 1 (.join 2 (.join 3 (.join 4 (.join 5 tile0401 tile0402) tile0403) tile0404) tile0405) tile0406)))) tile0407))) tile0408)) (.join 0 tile0409 (.join 1 (.join 2 (.join 3 (.join 4 (.join 5 tile0410 (.join 6 (.join 0 tile0411 tile0412) tile0413)) tile0414) tile0415) (.join 3 tile0416 tile0417)) tile0418))) (.join 6 (.join 0 (.join 1 (.join 2 (.join 3 (.join 4 tile0419 tile0420) tile0421) tile0422) tile0423) (.join 1 (.join 2 (.join 3 (.join 4 (.join 5 (.join 6 tile0424 (.join 0 (.join 1 (.join 2 tile0425 (.join 3 tile0426 (.join 4 (.join 5 tile0427 tile0428) tile0429))) tile0430) tile0431)) tile0432) tile0433) (.join 4 (.join 5 (.join 6 tile0434 (.join 0 tile0435 tile0436)) tile0437) tile0438)) (.join 3 (.join 4 (.join 5 (.join 6 tile0439 tile0440) tile0441) tile0442) (.join 4 (.join 5 (.join 6 tile0443 tile0444) tile0445) tile0446))) tile0447)) (.join 0 tile0448 (.join 1 (.join 2 (.join 3 (.join 4 tile0449 tile0450) tile0451) tile0452) tile0453)))) tile0454) tile0455) tile0456) tile0457)))) tile0458) tile0459) tile0460)) (.join 1 (.join 2 (.join 3 (.join 4 (.join 5 tile0461 (.join 6 tile0462 (.join 0 (.join 1 tile0463 (.join 2 (.join 3 (.join 4 (.join 5 (.join 6 (.join 0 (.join 1 tile0464 (.join 2 tile0465 (.join 3 tile0466 (.join 4 (.join 5 tile0467 (.join 6 tile0468 (.join 0 (.join 1 tile0469 (.join 2 (.join 3 (.join 4 (.join 5 tile0470 tile0471) tile0472) tile0473) tile0474)) tile0475))) tile0476)))) tile0477) (.join 0 (.join 1 tile0478 (.join 2 (.join 3 tile0479 tile0480) (.join 3 tile0481 tile0482))) tile0483)) (.join 6 (.join 0 (.join 1 tile0484 (.join 2 (.join 3 tile0485 tile0486) (.join 3 tile0487 (.join 4 tile0488 tile0489)))) tile0490) (.join 0 (.join 1 (.join 2 tile0491 tile0492) (.join 2 (.join 3 tile0493 tile0494) (.join 3 tile0495 tile0496))) tile0497))) tile0498) tile0499) tile0500)) tile0501))) tile0502) tile0503) tile0504) tile0505)) (.join 0 tile0506 tile0507)) (.join 6 (.join 0 (.join 1 tile0508 tile0509) (.join 1 tile0510 tile0511)) tile0512)) tile0513) tile0514))) tile0515) tile0516)

end Sphere.Proofs.M729Work

