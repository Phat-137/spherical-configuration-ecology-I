import SphereWork.M721.OutsideExclusions
import SphereWork.M721.MiddleRadialSound
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! An actual point in either original domain can never follow an
exclusion mark. A failed numeric guard remains different from a proof
of exclusion: that branch has no successful checker result. -/
noncomputable section
namespace Sphere.Proofs.M721Work.TickForce
open Sphere.Tasks

theorem outer_actual_not_excluded {B : CubeBox} {a b u v x y z : ℝ}
    (hb : B.Contains (outerPoint a b u v)) (h : fourLarge a b u v x y z) :
    HintedCover.isExcluded true B=false := by
  obtain ⟨g1,g2,g3,g4,g5⟩ := outer_prune_guards_sound hb h
  unfold HintedCover.isExcluded outsideSeed
  simp only [if_true,g1,g2,g3,g4,g5,Bool.or_false,Bool.false_or,Bool.false_eq_true,if_false]
  cases gx : cosB (c 35) <;> cases gy : cosB (c 55) <;> cases gz : cosB (c 130) <;>
    simp [gx,gy,gz]

theorem middle_actual_not_excluded {B : CubeBox} {a b u v x y z : ℝ}
    (hB : B.Contains (middlePoint a b u v)) (hb : 0<b) (hab : b<a)
    (hM : fourMiddle a b u v x y z)
    (hxp : |x|<Real.pi/2) (hyp : |y|<Real.pi/2) (hzp : |z|<Real.pi/2) :
    HintedCover.isExcluded false B=false := by
  let d2 := sq (B 0)
  let dx := c 200*d2
  let dy := c 250*d2
  let dz := c 440*d2
  have hd2 : d2.encloses ((radialGap a b)^2) :=
    Dyadic.squareInterval_sound (hB 0)
  have hxI : dx.encloses ((0.20:ℝ)*(radialGap a b)^2) := by
    have hc : (c 200).encloses (0.20:ℝ) := by convert decimal_sound 200 using 1 <;> norm_num
    exact Dyadic.mul_sound hc hd2
  have hyI : dy.encloses ((0.25:ℝ)*(radialGap a b)^2) := by
    have hc : (c 250).encloses (0.25:ℝ) := by convert decimal_sound 250 using 1 <;> norm_num
    exact Dyadic.mul_sound hc hd2
  have hzI : dz.encloses ((0.44:ℝ)*(radialGap a b)^2) := by
    have hc : (c 440).encloses (0.44:ℝ) := by convert decimal_sound 440 using 1 <;> norm_num
    exact Dyadic.mul_sound hc hd2
  have hd : 0≤radialGap a b := sub_nonneg.mpr hab.le
  have hsu : radialGap a b≤(0.40:ℝ) := hM.2.1
  have hdmax : (radialGap a b)^2≤(0.40:ℝ)^2 :=
    (sq_le_sq₀ hd (by norm_num)).mpr hsu
  have hx1 : (0.20:ℝ)*(radialGap a b)^2≤1 := by nlinarith only [hdmax]
  have hy1 : (0.25:ℝ)*(radialGap a b)^2≤1 := by nlinarith only [hdmax]
  have hz1 : (0.44:ℝ)*(radialGap a b)^2≤1 := by nlinarith only [hdmax]
  have hM0 := hM
  obtain ⟨_,_,_,_,_,_,hx,_,hH,hy,hz,_⟩ := hM0
  have raw : ((B 2-B 3)*d2).encloses (a-v+u-b) := by
    have hu : (B 2).encloses (radialU a b u) := hB 2
    have hv : (B 3).encloses (radialV a b v) := hB 3
    rw [normalized_horizontal_no_angles hab]
    exact Dyadic.mul_sound (Dyadic.sub_sound hu hv) hd2
  have hClip : (sym dy).encloses (horizontalH a b u v x y z) :=
    sym_bound_sound hyI hH
  cases hm : root (middleSquareTick B) with
  | none =>
    have hm' : root ((1:I).div 3+(sq (B 0)*(B 1-c 500)).div 2)=none := hm
    simp [HintedCover.isExcluded,outsideSeed,hm']
  | some m =>
    have hm' : root ((1:I).div 3+(sq (B 0)*(B 1-c 500)).div 2)=some m := hm
    obtain ⟨ha',hb',hu',hv'⟩ := middle_radii_sound hB hb hab hm
    have hr := middle_second_band_sound hB hM ha' hb' hu' hv'
    have denEq : Dyadic.point 2=(2:I) := rfl
    rw [denEq] at hr
    cases hxc : cosB (c 200*sq (B 0)) with
    | none => simp [HintedCover.isExcluded,outsideSeed,hm',hr,hxc]
    | some cx =>
      cases hyc : cosB (c 250*sq (B 0)) with
      | none => simp [HintedCover.isExcluded,outsideSeed,hm',hr,hxc,hyc]
      | some cy =>
        cases hzc : cosB (c 440*sq (B 0)) with
        | none => simp [HintedCover.isExcluded,outsideSeed,hm',hr,hxc,hyc,hzc]
        | some cz =>
          have hc := corrected_H_covered raw hu' hv' hb' hxI hyI hzI hxc hyc hzc hx hy hz
            hx1 hy1 hz1 hxp hyp hzp
          have hg := sound_not_disjoint hc hClip
          change disjoint
            ((B 2-B 3)*sq (B 0)-(m-(B 0).div 2+B 2*sq (B 0))*rel (1-cx)+
              (m+(B 0).div 2+B 3*sq (B 0))*rel (1-cy)+
              (m-(B 0).div 2)*rel (1-cz)) (sym (c 250*sq (B 0)))=false at hg
          simp [HintedCover.isExcluded,outsideSeed,hm',hr,hxc,hyc,hzc,hg]

end Sphere.Proofs.M721Work.TickForce
