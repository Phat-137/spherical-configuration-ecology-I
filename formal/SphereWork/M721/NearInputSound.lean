import SphereWork.M721.MiddleRadialSound

/-! The first-degree near checker starts from normalized d and the
first square residual. Every genuine configuration in the root
is enclosed by the same reconstructed four radii and signed bands. -/
noncomputable section
namespace Sphere.Proofs.M721Work.TickForce
open Sphere.Tasks

def nearSquareInput (D : I) : I :=
  ((Dyadic.point 1).div (Dyadic.point 3)).add
    ((D.squareInterval.mul ((band1000 (-900) 900).sub (c 500))).div (Dyadic.point 2))

def nearDeviation (D : I) : I := c 500*sq D

structure NearInputContains (D : I) (a b u v x y z : ℝ) : Prop where
  ha : ((nearSquareInput D).sqrtInterval+D.div (Dyadic.point 2)).encloses a
  hb : ((nearSquareInput D).sqrtInterval-D.div (Dyadic.point 2)).encloses b
  hu : ((nearSquareInput D).sqrtInterval-D.div (Dyadic.point 2)+(nearDeviation D).symmetric).encloses u
  hv : ((nearSquareInput D).sqrtInterval+D.div (Dyadic.point 2)+(nearDeviation D).symmetric).encloses v
  hH : (nearDeviation D).symmetric.encloses (horizontalH a b u v x y z)
  hx : (nearDeviation D).symmetric.encloses (Real.sin x)
  hy : (nearDeviation D).symmetric.encloses (Real.sin y)
  hz : (nearDeviation D).symmetric.encloses (Real.sin z)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 9000000 in
theorem near_square_root_guards : ∀ i : Fin 20,
    Dyadic.sqrtCheck (nearSquareInput (nearRoot i)) (nearSquareInput (nearRoot i)).sqrtInterval := by
  decide +kernel

theorem near_input_sound {a b u v x y z : ℝ} {i : Fin 20}
    (hb : 0<b) (hN : fourSmall a b u v x y z)
    (hD : (nearRoot i).encloses (radialGap a b))
    (hD0 : (band1000 (-900) 900).encloses (radialD0 a b)) :
    NearInputContains (nearRoot i) a b u v x y z := by
  let D := nearRoot i
  have hd : 0<radialGap a b := hN.1
  have hab : b<a := sub_pos.mp hd
  have hc : (c 500).encloses (1/2:ℝ) := by
    convert decimal_sound 500 using 1 <;> norm_num
  have hd2 := Dyadic.squareInterval_sound hD
  have hs : (nearSquareInput D).encloses (((a+b)/2)^2) := by
    have he := Dyadic.add_sound (Dyadic.div_sound (by decide) (Dyadic.exact_sound 1)
        (Dyadic.exact_sound 3)) (Dyadic.div_sound (by decide)
          (Dyadic.mul_sound hd2 (Dyadic.sub_sound hD0 hc)) (Dyadic.exact_sound 2))
    have hm : (1:ℝ)/3+(radialGap a b)^2*(radialD0 a b-1/2)/2=((a+b)/2)^2 := by
      have hr := radial_base_square hab
      linarith only [hr,mul_comm ((radialGap a b)^2) (radialD0 a b-1/2)]
    rw [← hm]
    simpa only [nearSquareInput,D,Int.cast_one,Int.cast_ofNat] using he
  have hmid : (nearSquareInput D).sqrtInterval.encloses ((a+b)/2) := by
    have hr := Dyadic.sqrtInterval_sound (near_square_root_guards i) hs (sq_nonneg _)
    rwa [Real.sqrt_sq (by linarith only [hb,hab] : 0≤(a+b)/2)] at hr
  have hhalf : (D.div (Dyadic.point 2)).encloses (radialGap a b/2) := by
    simpa only [D,Int.cast_ofNat] using (Dyadic.div_sound (by decide) hD (Dyadic.exact_sound 2))
  have hA := Dyadic.add_sound hmid hhalf
  have hB := Dyadic.sub_sound hmid hhalf
  rw [show (a+b)/2+radialGap a b/2=a by unfold radialGap; ring] at hA
  rw [show (a+b)/2-radialGap a b/2=b by unfold radialGap; ring] at hB
  have hδ : (nearDeviation D).encloses ((1/2:ℝ)*(radialGap a b)^2) :=
    Dyadic.mul_sound hc hd2
  have hbnd (t : ℝ) (ht : t ∈ ({u-b,v-a,horizontalH a b u v x y z,
      Real.sin x,Real.sin y,Real.sin z} : Set ℝ)) : |t|≤(1/2:ℝ)*(radialGap a b)^2 := by
    have hh := hN.2.2.2.2 t ht
    simpa only [show (0.5:ℝ)=1/2 by norm_num,radialGap] using hh
  have huv : (nearDeviation D).symmetric.encloses (u-b) :=
    sym_bound_sound hδ (hbnd (u-b) (by simp))
  have hvv : (nearDeviation D).symmetric.encloses (v-a) :=
    sym_bound_sound hδ (hbnd (v-a) (by simp))
  have hu := Dyadic.add_sound hB huv
  have hv := Dyadic.add_sound hA hvv
  rw [show b+(u-b)=u by ring] at hu
  rw [show a+(v-a)=v by ring] at hv
  refine ⟨hA,hB,hu,hv,?_,?_,?_,?_⟩
  · exact sym_bound_sound hδ (hbnd (horizontalH a b u v x y z) (by simp))
  · exact sym_bound_sound hδ (hbnd (Real.sin x) (by simp))
  · exact sym_bound_sound hδ (hbnd (Real.sin y) (by simp))
  · exact sym_bound_sound hδ (hbnd (Real.sin z) (by simp))

end Sphere.Proofs.M721Work.TickForce
