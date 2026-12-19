import SphereWork.M721.OutsideGeometry

/-! Real interpretation of the normalized middle box reconstruction.
The upper cosine bounds and pruning are handled separately; here only
the four radii and the independently restricted second square sum enter. -/
noncomputable section
namespace Sphere.Proofs.M721Work.TickForce
open Sphere.Tasks

lemma decimal_sound (n : ℤ) : (c n).encloses ((n:ℝ)/1000) := by
  exact Dyadic.div_sound (by decide) (Dyadic.exact_sound n) (Dyadic.exact_sound 1000)

def middleSquareTick (B : CubeBox) : I :=
  ((Dyadic.point 1).div (Dyadic.point 3)).add
    (((B 0).squareInterval.mul ((B 1).sub (c 500))).div (Dyadic.point 2))

lemma middle_square_tick_sound {B : CubeBox} {a b u v : ℝ}
    (hB : B.Contains (middlePoint a b u v)) (hab : b<a) :
    (middleSquareTick B).encloses (((a+b)/2)^2) := by
  have h0 : (B 0).encloses (radialGap a b) := hB 0
  have h1 : (B 1).encloses (radialD0 a b) := hB 1
  have hc : (c 500).encloses (1/2:ℝ) := by
    convert decimal_sound 500 using 1 <;> norm_num
  have he := Dyadic.add_sound (Dyadic.div_sound (by decide) (Dyadic.exact_sound 1)
    (Dyadic.exact_sound 3)) (Dyadic.div_sound (by decide)
      (Dyadic.mul_sound (Dyadic.squareInterval_sound h0) (Dyadic.sub_sound h1 hc))
      (Dyadic.exact_sound 2))
  have heq : (1:ℝ)/3+(radialGap a b)^2*(radialD0 a b-1/2)/2=((a+b)/2)^2 := by
    have hd := radial_base_square hab
    linarith only [hd,mul_comm ((radialGap a b)^2) (radialD0 a b-1/2)]
  rw [← heq]
  simpa only [middleSquareTick,Int.cast_one,Int.cast_ofNat] using he

theorem middle_radii_sound {B : CubeBox} {m : I} {a b u v : ℝ}
    (hB : B.Contains (middlePoint a b u v)) (hb : 0<b) (hab : b<a)
    (hm : root (middleSquareTick B)=some m) :
    let ta := m+(B 0).div (Dyadic.point 2)
    let tb := m-(B 0).div (Dyadic.point 2)
    let tu := tb+B 2*sq (B 0)
    let tv := ta+B 3*sq (B 0)
    ta.encloses a ∧ tb.encloses b ∧ tu.encloses u ∧ tv.encloses v := by
  have h0 : (B 0).encloses (radialGap a b) := hB 0
  have h2 : (B 2).encloses (radialU a b u) := hB 2
  have h3 : (B 3).encloses (radialV a b v) := hB 3
  have hmp := root_sound hm (middle_square_tick_sound hB hab) (sq_nonneg _)
  have hz : 0≤(a+b)/2 := by linarith only [hb,hab]
  rw [Real.sqrt_sq hz] at hmp
  have hgap : ((B 0).div (Dyadic.point 2)).encloses (radialGap a b/2) := by
    simpa only [Int.cast_ofNat] using
      (Dyadic.div_sound (by decide) h0 (Dyadic.exact_sound 2))
  have ha' : (a+b)/2+radialGap a b/2=a := by unfold radialGap; ring
  have hb' : (a+b)/2-radialGap a b/2=b := by unfold radialGap; ring
  have ha := Dyadic.add_sound hmp hgap
  have hbb := Dyadic.sub_sound hmp hgap
  rw [ha'] at ha
  rw [hb'] at hbb
  obtain ⟨hu,hv⟩ := other_radii_from_normalized (u:=u) (v:=v) hab
  dsimp only
  refine ⟨ha,hbb,?_,?_⟩
  · rw [hu]
    exact Dyadic.add_sound hbb (Dyadic.mul_sound h2 (Dyadic.squareInterval_sound h0))
  · rw [hv]
    exact Dyadic.add_sound ha (Dyadic.mul_sound h3 (Dyadic.squareInterval_sound h0))

theorem middle_second_band_sound {B : CubeBox} {ta tb tu tv : I} {a b u v x y z : ℝ}
    (hB : B.Contains (middlePoint a b u v)) (hM : fourMiddle a b u v x y z)
    (ha : ta.encloses a) (hb : tb.encloses b) (hu : tu.encloses u) (hv : tv.encloses v) :
    disjoint (B 1+B 2*(tu+tb)+B 3*(tv+ta)) (band1000 250 750)=false := by
  have hgap : 0<radialGap a b := (show (0:ℝ)<0.10 by norm_num).trans_le hM.1
  have hab := sub_pos.mp hgap
  have hd : 0<(radialGap a b)^2 := sq_pos_of_pos hgap
  have he := other_square_band (u:=u) (v:=v) hab
  have hlo : (250:ℝ)/1000≤(u^2+v^2-2/3)/(radialGap a b)^2 := by
    apply (le_div_iff₀ hd).mpr
    simpa only [show (250:ℝ)/1000=0.25 by norm_num,radialGap] using hM.2.2.2.1.1
  have hhi : (u^2+v^2-2/3)/(radialGap a b)^2≤(750:ℝ)/1000 := by
    apply (div_le_iff₀ hd).mpr
    simpa only [show (750:ℝ)/1000=0.75 by norm_num,radialGap] using hM.2.2.2.1.2
  have ht :=
    Dyadic.add_sound
      (Dyadic.add_sound (hB 1) (Dyadic.mul_sound (hB 2) (Dyadic.add_sound hu hb)))
      (Dyadic.mul_sound (hB 3) (Dyadic.add_sound hv ha))
  change (B 1+B 2*(tu+tb)+B 3*(tv+ta)).encloses
    (radialD0 a b+radialU a b u*(u+b)+radialV a b v*(v+a)) at ht
  rw [← he] at ht
  exact sound_not_disjoint ht (band_sound hlo hhi)

end Sphere.Proofs.M721Work.TickForce
