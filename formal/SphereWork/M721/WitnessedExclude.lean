import SphereWork.M721.OutsidePruneSound
import SphereWork.M721.ProofCoverSound

/-! Witnessed exclusion checks avoiding kernel `Nat.sqrt`. Every square root
is supplied externally and verified by two integer squarings (`Dyadic.sqrtCheck`). -/
namespace Sphere.Proofs.M721Work.TickForce
open Sphere.Tasks

structure MidExclWitness where
  m : I
  cx : I
  cy : I
  cz : I

def checkRootW (x w : I) : Bool :=
  decide (0 ≤ x.hi ∧ Dyadic.sqrtCheck x w)

def checkCosW (s w : I) : Bool :=
  checkRootW ((1 : I) - sq s) w

def outerExcludedW (B : CubeBox) : Bool :=
  let h := B 0 - B 3 + B 2 - B 1
  let dc := band1000 (-35) 35
  let hc := band1000 (-45) 45
  let rg := band1000 700 790
  disjoint (B 0 - B 3) dc || disjoint (B 1 - B 2) dc || disjoint h hc ||
    disjoint (sq (B 0) + sq (B 1)) rg || disjoint (sq (B 2) + sq (B 3)) rg

def middleExcludedW (B : CubeBox) (w : MidExclWitness) : Bool :=
  let d := B 0
  let d2 := sq d
  if !checkRootW (middleSquareTick B) w.m then false
  else
    let a := w.m + d.div (Dyadic.point 2)
    let b := w.m - d.div (Dyadic.point 2)
    let u := b + B 2 * d2
    let v := a + B 3 * d2
    let d1 := B 1 + B 2 * (u + b) + B 3 * (v + a)
    if disjoint d1 (band1000 250 750) then true
    else
      let x := c 200 * d2
      let y := c 250 * d2
      let z := c 440 * d2
      if !checkCosW x w.cx || !checkCosW y w.cy || !checkCosW z w.cz then false
      else
        let H := (B 2 - B 3) * d2 - u * rel (1 - w.cx) + v * rel (1 - w.cy) + b * rel (1 - w.cz)
        disjoint H (sym y)

theorem outerExcludedW_sound {B : CubeBox} {a b u v x y z : ℝ}
    (hB : B.Contains (outerPoint a b u v)) (hG : fourLarge a b u v x y z)
    (he : outerExcludedW B = true) : False := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := outer_prune_guards_sound hB hG
  simp [outerExcludedW, g1, g2, g3, g4, g5] at he

theorem checkRootW_sound {x w : I} {r : ℝ} (h : checkRootW x w = true)
    (hx : x.encloses r) (hr : 0 ≤ r) : w.encloses (Real.sqrt r) :=
  Dyadic.sqrt_sound (of_decide_eq_true h).2 hx hr

theorem checkCosW_sound {s w : I} {t : ℝ} (h : checkCosW s w = true)
    (hs : s.encloses t) (ht : t ^ 2 ≤ 1) : w.encloses (Real.sqrt (1 - t ^ 2)) := by
  have h1 : ((1 : I) - sq s).encloses (1 - t ^ 2) :=
    Dyadic.sub_sound (Dyadic.exact_sound 1) (Dyadic.squareInterval_sound hs)
  exact checkRootW_sound h h1 (by linarith)

theorem checkCosDeficitW_sound {s w : I} {t T : ℝ}
    (hw : checkCosW s w = true) (hs : s.encloses T) (hT1 : T ≤ 1)
    (ht : |Real.sin t| ≤ T) (hcos : 0 ≤ Real.cos t) :
    (rel (1 - w)).encloses (1 - Real.cos t) := by
  have hT0 : 0 ≤ T := (abs_nonneg _).trans ht
  have hsq : Real.sin t ^ 2 ≤ T ^ 2 := by
    have := (sq_le_sq₀ (abs_nonneg _) hT0).mpr ht
    rwa [sq_abs] at this
  have hTsq : T ^ 2 ≤ 1 := by nlinarith
  have hcW := checkCosW_sound hw hs hTsq
  have hsub := Dyadic.sub_sound (Dyadic.exact_sound 1) hcW
  have hlo : 0 ≤ 1 - Real.cos t := by linarith [Real.cos_le_one t]
  have hhi : 1 - Real.cos t ≤ 1 - Real.sqrt (1 - T ^ 2) := by
    have : Real.sqrt (1 - T ^ 2) ≤ Real.cos t := by
      have : Real.cos t = Real.sqrt (1 - Real.sin t ^ 2) := by
        rw [show 1 - Real.sin t ^ 2 = Real.cos t ^ 2 by linarith [Real.sin_sq_add_cos_sq t], Real.sqrt_sq hcos]
      rw [this]
      exact Real.sqrt_le_sqrt (by linarith)
    linarith
  exact ⟨(mul_nonneg Dyadic.scale_pos.le hlo),
    (mul_le_mul_of_nonneg_left hhi Dyadic.scale_pos.le).trans hsub.2⟩

theorem middleExcludedW_sound {B : CubeBox} {w : MidExclWitness}
    {a b u v x y z : ℝ}
    (hB : B.Contains (middlePoint a b u v)) (hb : 0 < b) (hab : b < a)
    (hM : fourMiddle a b u v x y z)
    (hxp : |x| < Real.pi / 2) (hyp : |y| < Real.pi / 2) (hzp : |z| < Real.pi / 2)
    (he : middleExcludedW B w = true) : False := by
  unfold middleExcludedW at he
  dsimp only at he
  cases hm_ok : checkRootW (middleSquareTick B) w.m with
  | false => simp [hm_ok] at he
  | true =>
    have hmp := checkRootW_sound hm_ok (middle_square_tick_sound hB hab) (sq_nonneg _)
    rw [Real.sqrt_sq (by linarith only [hb, hab] : 0 ≤ (a + b) / 2)] at hmp
    have h0 : (B 0).encloses (radialGap a b) := hB 0
    have h2 : (B 2).encloses (radialU a b u) := hB 2
    have h3 : (B 3).encloses (radialV a b v) := hB 3
    have hd2 : (sq (B 0)).encloses ((radialGap a b) ^ 2) := Dyadic.squareInterval_sound h0
    have hgap : ((B 0).div (Dyadic.point 2)).encloses (radialGap a b / 2) := by
      simpa only [Int.cast_ofNat] using Dyadic.div_sound (by decide) h0 (Dyadic.exact_sound 2)
    have ha' := Dyadic.add_sound hmp hgap
    rw [show (a + b) / 2 + radialGap a b / 2 = a by unfold radialGap; ring] at ha'
    have hb' := Dyadic.sub_sound hmp hgap
    rw [show (a + b) / 2 - radialGap a b / 2 = b by unfold radialGap; ring] at hb'
    obtain ⟨hu_eq, hv_eq⟩ := other_radii_from_normalized (u := u) (v := v) hab
    have hu' : (w.m - (B 0).div (Dyadic.point 2) + B 2 * sq (B 0)).encloses u := by
      rw [hu_eq]; exact Dyadic.add_sound hb' (Dyadic.mul_sound h2 hd2)
    have hv' : (w.m + (B 0).div (Dyadic.point 2) + B 3 * sq (B 0)).encloses v := by
      rw [hv_eq]; exact Dyadic.add_sound ha' (Dyadic.mul_sound h3 hd2)
    have hg1 : disjoint (B 1 + B 2 * (w.m - (B 0).div (Dyadic.point 2) + B 2 * sq (B 0) + (w.m - (B 0).div (Dyadic.point 2))) +
        B 3 * (w.m + (B 0).div (Dyadic.point 2) + B 3 * sq (B 0) + (w.m + (B 0).div (Dyadic.point 2))))
        (band1000 250 750) = false :=
      middle_second_band_sound hB hM ha' hb' hu' hv'
    simp only [hm_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hg1] at he
    cases hcx_ok : checkCosW (c 200 * sq (B 0)) w.cx with
    | false => simp [hcx_ok] at he
    | true =>
      cases hcy_ok : checkCosW (c 250 * sq (B 0)) w.cy with
      | false => simp [hcx_ok, hcy_ok] at he
      | true =>
        cases hcz_ok : checkCosW (c 440 * sq (B 0)) w.cz with
        | false => simp [hcx_ok, hcy_ok, hcz_ok] at he
        | true =>
          simp only [hcx_ok, hcy_ok, hcz_ok, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at he
          have hxI : (c 200 * sq (B 0)).encloses ((0.20 : ℝ) * (radialGap a b) ^ 2) := by
            have hc : (c 200).encloses (0.20 : ℝ) := by convert decimal_sound 200 using 1 <;> norm_num
            exact Dyadic.mul_sound hc hd2
          have hyI : (c 250 * sq (B 0)).encloses ((0.25 : ℝ) * (radialGap a b) ^ 2) := by
            have hc : (c 250).encloses (0.25 : ℝ) := by convert decimal_sound 250 using 1 <;> norm_num
            exact Dyadic.mul_sound hc hd2
          have hzI : (c 440 * sq (B 0)).encloses ((0.44 : ℝ) * (radialGap a b) ^ 2) := by
            have hc : (c 440).encloses (0.44 : ℝ) := by convert decimal_sound 440 using 1 <;> norm_num
            exact Dyadic.mul_sound hc hd2
          have hd : 0 ≤ radialGap a b := sub_nonneg.mpr hab.le
          have hdmax : (radialGap a b) ^ 2 ≤ (0.40 : ℝ) ^ 2 :=
            (sq_le_sq₀ hd (by norm_num)).mpr hM.2.1
          have hx1 : (0.20 : ℝ) * (radialGap a b) ^ 2 ≤ 1 := by nlinarith only [hdmax]
          have hy1 : (0.25 : ℝ) * (radialGap a b) ^ 2 ≤ 1 := by nlinarith only [hdmax]
          have hz1 : (0.44 : ℝ) * (radialGap a b) ^ 2 ≤ 1 := by nlinarith only [hdmax]
          obtain ⟨_, _, _, _, _, _, hx, _, hH, hy, hz, _⟩ := hM
          have raw : ((B 2 - B 3) * sq (B 0)).encloses (a - v + u - b) := by
            rw [normalized_horizontal_no_angles hab]
            exact Dyadic.mul_sound (Dyadic.sub_sound h2 h3) hd2
          have hc : ((B 2 - B 3) * sq (B 0) -
              (w.m - (B 0).div (Dyadic.point 2) + B 2 * sq (B 0)) * rel (1 - w.cx) +
              (w.m + (B 0).div (Dyadic.point 2) + B 3 * sq (B 0)) * rel (1 - w.cy) +
              (w.m - (B 0).div (Dyadic.point 2)) * rel (1 - w.cz)).encloses (horizontalH a b u v x y z) := by
            rw [horizontal_correction]
            exact Dyadic.add_sound (Dyadic.add_sound (Dyadic.sub_sound raw
              (Dyadic.mul_sound hu' (checkCosDeficitW_sound hcx_ok hxI hx1 hx (principal_cos_pos hxp).le)))
              (Dyadic.mul_sound hv' (checkCosDeficitW_sound hcy_ok hyI hy1 hy (principal_cos_pos hyp).le)))
              (Dyadic.mul_sound hb' (checkCosDeficitW_sound hcz_ok hzI hz1 hz (principal_cos_pos hzp).le))
          have hClip := sym_bound_sound hyI hH
          have hg := sound_not_disjoint hc hClip
          rw [hg] at he
          exact absurd he Bool.false_ne_true

end Sphere.Proofs.M721Work.TickForce
