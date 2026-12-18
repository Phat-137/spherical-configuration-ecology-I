import SphereWork.M614.LogEdges

/-!
坐标部分改编自 Quan-feng Wu 的 M610（Ident），同仓库 CC BY-NC 4.0。
https://github.com/Phat-137/spherical-configuration-ecology-I/tree/c17ccd4f2afcd0a98ca3e3fa584b050f70ced1eb/formal/SphereWork/M610
此处在 M614 内独立核对，使用负对数势的一、二阶导数。
-/

noncomputable section
open scoped RealInnerProductSpace
namespace Sphere.Proofs.M614Work.Loc
open Sphere Sphere.Tasks

/-- 负对数核的 Fourier 分解。末两项各含一个切片约束因子。 -/
theorem sv_log (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 aN bN aS bS : ℝ) :
    secondVar negLog B (Wloc a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 aN bN aS bS) =
      6 / 5 * (b0 + b1 + b2 + b3 + b4) ^ 2 + 8 / 5 * (a0 + c1 * a1 + c2 * a2 + c2 * a3 +
          c1 * a4) ^ 2 + 2 * (a0 + c1 * a1 + c2 * a2 + c2 * a3 + c1 * a4) * (bN + bS) +
          8 / 5 * (s1 * a1 + s2 * a2 - s2 * a3 - s1 * a4) ^ 2 - 2 * (s1 * a1 + s2 * a2 - s2 * a3 -
          s1 * a4) * (aN + aS) +
      81 / 20 * ((b0 + c1 * b1 + c2 * b2 + c2 * b3 + c1 * b4) ^ 2 + (s1 * b1 + s2 * b2 - s2 * b3 -
          s1 * b4) ^ 2) + 12 / 5 * ((a0 + c2 * a1 + c1 * a2 + c1 * a3 + c2 * a4) ^ 2 + (s2 * a1 -
          s1 * a2 + s1 * a3 - s2 * a4) ^ 2) +
      7 / 4 * ((aN + aS) ^ 2 + (bN + bS) ^ 2) +
      (-5 / 4 * bN + 5 / 4 * bS - 13 / 4 * (s1 * b1 + s2 * b2 - s2 * b3 - s1 * b4)) * (-bN + bS +
          (s1 * b1 + s2 * b2 - s2 * b3 - s1 * b4)) + (5 / 4 * aN - 5 / 4 * aS + 13 / 4 * (b0 +
          c1 * b1 + c2 * b2 + c2 * b3 + c1 * b4)) * (aN - aS - (b0 + c1 * b1 + c2 * b2 + c2 * b3 +
          c1 * b4)) := by
  simp only [secondVar, Finset.sum_filter, Fin.sum_univ_seven, Fin.isValue, Fin.reduceLT,
    ↓reduceIte, ipB_0_1, ipB_0_2, ipB_0_3, ipB_0_4, ipB_0_5, ipB_0_6, ipB_1_2, ipB_1_3, ipB_1_4,
        ipB_1_5, ipB_1_6, ipB_2_3, ipB_2_4, ipB_2_5, ipB_2_6, ipB_3_4, ipB_3_5, ipB_3_6, ipB_4_5,
        ipB_4_6, ipB_5_6]
  simp only [dv_m1, dv_0, dv_c1, dv_c2, d2_m1, d2_0, d2_c1, d2_c2]
  simp only [edgeD, Wloc, B, pt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    inner_xyz, norm_xyz_sq]
  simp only [c1, c2, s2]
  linear_combination (9*a0^2/40 - 9*a0*a2/40 - 9*a0*a3/40 - 3*a1^2/128 + 219*a1*a2/640 - 93*a1*a3/640 - 3*a1*a4/20 +
      183*a2^2/640 - 87*a2*a3/160 - 93*a2*a4/640 + 183*a3^2/640 + 219*a3*a4/640 - 3*a4^2/128 +
      aN^2/4 + aS^2/4 - b0^2/5 - b1^2/4 + b1*b3/5 - b1*b4/10 - 13*b2^2/40 + b2*b3/20 + b2*b4/5 -
      13*b3^2/40 - b4^2/4 + 3*bN^2/16 + 3*bS^2/16 + r5^4*(-a1*a2/640 + a1*a3/640 + a2^2/320 -
      a2*a3/160 + a2*a4/640 + a3^2/320 - a3*a4/640) + r5^3*(7*a1^2/640 - a1*a2/80 - 3*a1*a3/320 +
      19*a2^2/640 - a2*a3/20 - 3*a2*a4/320 + 19*a3^2/640 - a3*a4/80 + 7*a4^2/640) + r5^2*(-a0^2/40 +
      a0*a2/40 + a0*a3/40 + 3*a1^2/640 - 13*a1*a2/320 - 3*a1*a3/160 + a1*a4/40 + 27*a2^2/640 -
      a2*a3/8 - 3*a2*a4/160 + 27*a3^2/640 - 13*a3*a4/320 + 3*a4^2/640) + r5*(-67*a1^2/640 -
      11*a1*a2/80 + 79*a1*a3/320 + a1*a4/8 + 17*a2^2/640 - a2*a3/8 + 79*a2*a4/320 + 17*a3^2/640 -
      11*a3*a4/80 - 67*a4^2/640 - b2^2/40 + b2*b3/20 - b3^2/40 + bN^2/16 + bS^2/16)) * r5_sq + (-a0^2*r5^3/5 + a0^2*r5^2 - 3*a0^2*r5/5 + 3*a0^2 - 4*a0*a1*r5/5 - 12*a0*a1/5 + a0*a2*r5^3/5 -
      a0*a2*r5^2 + 7*a0*a2*r5/5 - 3*a0*a2/5 + a0*a3*r5^3/5 - a0*a3*r5^2 + 7*a0*a3*r5/5 - 3*a0*a3/5 -
      4*a0*a4*r5/5 - 12*a0*a4/5 + 7*a1^2*r5^4/80 - 3*a1^2*r5^3/10 + a1^2*r5^2/40 + 11*a1^2*r5/10 +
      39*a1^2/80 - a1*a2*r5^5/80 - 3*a1*a2*r5^4/80 - 3*a1*a2*r5^3/40 - a1*a2*r5^2/40 +
      119*a1*a2*r5/80 - 171*a1*a2/80 + a1*a3*r5^5/80 - 11*a1*a3*r5^4/80 + 19*a1*a3*r5^3/40 -
      9*a1*a3*r5^2/40 - 183*a1*a3*r5/80 + 141*a1*a3/80 + a1*a4*r5^3/5 + a1*a4*r5^2/5 - 3*a1*a4*r5/5
      + 9*a1*a4/5 + a2^2*r5^5/40 + 9*a2^2*r5^4/80 - a2^2*r5^3/4 + 19*a2^2*r5^2/40 - 7*a2^2*r5/40 -
      159*a2^2/80 - a2*a3*r5^5/20 - 3*a2*a3*r5^4/20 + 4*a2*a3*r5^2/5 - 3*a2*a3*r5/4 + 99*a2*a3/20 +
      a2*a4*r5^5/80 - 11*a2*a4*r5^4/80 + 19*a2*a4*r5^3/40 - 9*a2*a4*r5^2/40 - 183*a2*a4*r5/80 +
      141*a2*a4/80 + a3^2*r5^5/40 + 9*a3^2*r5^4/80 - a3^2*r5^3/4 + 19*a3^2*r5^2/40 - 7*a3^2*r5/40 -
      159*a3^2/80 - a3*a4*r5^5/80 - 3*a3*a4*r5^4/80 - 3*a3*a4*r5^3/40 - a3*a4*r5^2/40 +
      119*a3*a4*r5/80 - 171*a3*a4/80 + 7*a4^2*r5^4/80 - 3*a4^2*r5^3/10 + a4^2*r5^2/40 +
      11*a4^2*r5/10 + 39*a4^2/80 - 4*b1^2/5 - 4*b1*b2*r5/5 + 4*b1*b2/5 + 4*b1*b3*r5/5 - 4*b1*b3/5 +
      8*b1*b4/5 - b2^2*r5^2/5 + 2*b2^2*r5/5 - b2^2/5 + 2*b2*b3*r5^2/5 - 4*b2*b3*r5/5 + 2*b2*b3/5 +
      4*b2*b4*r5/5 - 4*b2*b4/5 - b3^2*r5^2/5 + 2*b3^2*r5/5 - b3^2/5 - 4*b3*b4*r5/5 + 4*b3*b4/5 -
      4*b4^2/5 + bN^2*r5^2/2 - bN^2*r5 + 5*bN^2/2 + bS^2*r5^2/2 - bS^2*r5 + 5*bS^2/2) * s1_sq
end Sphere.Proofs.M614Work.Loc
