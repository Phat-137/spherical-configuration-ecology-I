import SphereWork.M721.TickSoundCore
import SphereWork.M721.RegionRoots
import SphereWork.M721.RadialExpr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Real bounds used to justify the middle and outer interval rejections.
Every rejection is incompatible with the original theorem hypotheses;
clipping the cosine correction and the H sign does not remove a
permitted parameter choice. -/
noncomputable section
namespace Sphere.Proofs.M721Work.TickForce
open Sphere.Tasks

lemma sound_not_disjoint {A B : I} {x : ℝ} (hI : A.encloses x) (hJ : B.encloses x) :
    disjoint A B=false := by
  cases h : disjoint A B with
  | false => rfl
  | true => exact False.elim (interval_exclusion h hI hJ)

theorem outer_prune_guards_sound {B : CubeBox} {a b u v x y z : ℝ}
    (hB : B.Contains (outerPoint a b u v)) (G : fourLarge a b u v x y z) :
    disjoint (B 0-B 3) (band1000 (-35) 35)=false ∧
    disjoint (B 1-B 2) (band1000 (-35) 35)=false ∧
    disjoint (B 0-B 3+B 2-B 1) (band1000 (-45) 45)=false ∧
    disjoint (sq (B 0)+sq (B 1)) (band1000 700 790)=false ∧
    disjoint (sq (B 2)+sq (B 3)) (band1000 700 790)=false := by
  obtain ⟨_,_,_,_,hAB,hUV,hu,hv,hp,_⟩ := G
  have h0 : (B 0).encloses a := hB 0
  have h1 : (B 1).encloses b := hB 1
  have h2 : (B 2).encloses u := hB 2
  have h3 : (B 3).encloses v := hB 3
  have hav : |a-v|≤(0.035:ℝ) := by rwa [abs_sub_comm]
  have hbu : |b-u|≤(0.035:ℝ) := by rwa [abs_sub_comm]
  have hd := Dyadic.sub_sound (Dyadic.add_sound (Dyadic.sub_sound h0 h3) h2) h1
  refine ⟨sound_not_disjoint (Dyadic.sub_sound h0 h3) (band_sound ?_ ?_),
    sound_not_disjoint (Dyadic.sub_sound h1 h2) (band_sound ?_ ?_),
    sound_not_disjoint hd (band_sound ?_ ?_),
    sound_not_disjoint (Dyadic.add_sound (Dyadic.squareInterval_sound h0)
      (Dyadic.squareInterval_sound h1)) (band_sound ?_ ?_),
    sound_not_disjoint (Dyadic.add_sound (Dyadic.squareInterval_sound h2)
      (Dyadic.squareInterval_sound h3)) (band_sound ?_ ?_)⟩
  · norm_num; linarith only [(abs_le.mp hav).1]
  · norm_num; linarith only [(abs_le.mp hav).2]
  · norm_num; linarith only [(abs_le.mp hbu).1]
  · norm_num; linarith only [(abs_le.mp hbu).2]
  · norm_num; linarith only [(abs_le.mp hp).1]
  · norm_num; linarith only [(abs_le.mp hp).2]
  · norm_num; linarith only [hAB.1]
  · norm_num; linarith only [hAB.2]
  · norm_num; linarith only [hUV.1]
  · norm_num; linarith only [hUV.2]

theorem outer_raw_H_covered {B : CubeBox} {a b u v x y z : ℝ}
    (hB : B.Contains (outerPoint a b u v)) (h : fourLarge a b u v x y z) :
    ((B 0-B 3+B 2-B 1).meet (band1000 (-45) 45)).encloses (a-v+u-b) := by
  have h0 : (B 0).encloses a := hB 0
  have h1 : (B 1).encloses b := hB 1
  have h2 : (B 2).encloses u := hB 2
  have h3 : (B 3).encloses v := hB 3
  obtain ⟨_,_,_,_,_,_,_,_,hv,_⟩ := h
  refine Dyadic.meet_sound (Dyadic.sub_sound (Dyadic.add_sound (Dyadic.sub_sound h0 h3) h2) h1)
    (band_sound ?_ ?_)
  · norm_num; linarith only [(abs_le.mp hv).1]
  · norm_num; linarith only [(abs_le.mp hv).2]

theorem corrected_H_covered {H U V B xb yb zb xc yc zc : I} {a b u v x y z X Y Z : ℝ}
    (hH : H.encloses (a-v+u-b)) (hu : U.encloses u) (hv : V.encloses v) (hb : B.encloses b)
    (hx : xb.encloses X) (hy : yb.encloses Y) (hz : zb.encloses Z)
    (hxc : cosB xb=some xc) (hyc : cosB yb=some yc) (hzc : cosB zb=some zc)
    (hXa : |Real.sin x|≤X) (hYa : |Real.sin y|≤Y) (hZa : |Real.sin z|≤Z)
    (hX1 : X≤1) (hY1 : Y≤1) (hZ1 : Z≤1)
    (hx' : |x|<Real.pi/2) (hy' : |y|<Real.pi/2) (hz' : |z|<Real.pi/2) :
    (H-U*rel (1-xc)+V*rel (1-yc)+B*rel (1-zc)).encloses (horizontalH a b u v x y z) := by
  rw [horizontal_correction]
  exact Dyadic.add_sound (Dyadic.add_sound (Dyadic.sub_sound hH
    (Dyadic.mul_sound hu (cosine_deficit_sound hxc hx hX1 hXa (principal_cos_pos hx').le)))
    (Dyadic.mul_sound hv (cosine_deficit_sound hyc hy hY1 hYa (principal_cos_pos hy').le)))
    (Dyadic.mul_sound hb (cosine_deficit_sound hzc hz hZ1 hZa (principal_cos_pos hz').le))

lemma sine_add_abs (x y : ℝ) : |Real.sin (x+y)|≤|Real.sin x|+|Real.sin y| := by
  rw [Real.sin_add]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have h1 := mul_le_of_le_one_right (abs_nonneg (Real.sin x)) (Real.abs_cos_le_one y)
  have h2 := mul_le_of_le_one_left (abs_nonneg (Real.sin y)) (Real.abs_cos_le_one x)
  exact add_le_add h1 h2

end Sphere.Proofs.M721Work.TickForce
