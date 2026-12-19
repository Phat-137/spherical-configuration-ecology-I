-- Adapted by inertia42 from rofmulc18k, #875, CC BY-NC 4.0.
-- Source at c252f461427af084ff1fab56f4d4961810c2d68f
-- formal/SphereWork/M342/Canon/PhaseBodySound.lean
-- Far-domain version with independent modules and declarations. See LICENSE and NOTICE.md.
import SphereWork.M341.Core.PhaseOuterSound

set_option maxHeartbeats 4000000

namespace Sphere.Work.M341.Far.Phase
open Sphere.Work.M341.Far.Interval

/-! ## phaseBody and phaseF soundness -/

noncomputable def bodyCrR (xR yR : PhaseLayR) (H : ℝ) : ℝ :=
  2 * H - (xR.U + yR.U) / 2

noncomputable def bodyZR (x y : PhaseLayI) (xR yR : PhaseLayR) (H : I) (Hr : ℝ) : ℝ :=
  bodyCrR xR yR Hr + (ab (div (mul x.b y.b) H) : ℝ) / 67108864

noncomputable def bodyCmR (x y : PhaseLayI) (xR yR : PhaseLayR) (BRx BRy : BasisR)
    (H : I) (Hr : ℝ) : ℝ :=
  bodyZR x y xR yR H Hr / (BRx.X0 * BRy.X0)

lemma basisInitF_X0_ge {LI : PhaseLayI} {BI : BasisI}
    (h : basisInitF LI = some BI) : Interval.D0 / 128 ≤ BI.X0.l := by
  unfold basisInitF at h
  by_cases h1 : (bX0 LI).l < Interval.D0 / 128
  · simp [h1] at h
  · rw [if_neg h1] at h
    by_cases h2 : (bY1 LI).l < Interval.D0 / 128
    · simp [h2] at h
    · rw [if_neg h2] at h
      simp only [Option.pure_def, Option.some.injEq] at h
      subst h
      exact le_of_not_gt h1

lemma mul_l_pos_of_ge {A B : I} (hAl : Interval.D0 / 128 ≤ A.l)
    (hAr : Interval.D0 / 128 ≤ A.r) (hBl : Interval.D0 / 128 ≤ B.l)
    (hBr : Interval.D0 / 128 ≤ B.r) : 0 < (mul A B).l := by
  unfold mul down Interval.D0
  dsimp only
  have hAl' : (524288 : ℤ) ≤ A.l := by
    have : (Interval.D0 / 128 : ℤ) = 524288 := by decide
    omega
  have hAr' : (524288 : ℤ) ≤ A.r := by
    have : (Interval.D0 / 128 : ℤ) = 524288 := by decide
    omega
  have hBl' : (524288 : ℤ) ≤ B.l := by
    have : (Interval.D0 / 128 : ℤ) = 524288 := by decide
    omega
  have hBr' : (524288 : ℤ) ≤ B.r := by
    have : (Interval.D0 / 128 : ℤ) = 524288 := by decide
    omega
  have hp1 : (524288 : ℤ) * 524288 ≤ A.l * B.l := by nlinarith
  have hp2 : (524288 : ℤ) * 524288 ≤ A.l * B.r := by nlinarith
  have hp3 : (524288 : ℤ) * 524288 ≤ A.r * B.l := by nlinarith
  have hp4 : (524288 : ℤ) * 524288 ≤ A.r * B.r := by nlinarith
  have hmin : (524288 : ℤ) * 524288 ≤
      min (min (A.l * B.l) (A.l * B.r)) (min (A.r * B.l) (A.r * B.r)) := by
    apply le_min
    · apply le_min <;> assumption
    · apply le_min <;> assumption
  have hconst : (524288 : ℤ) * 524288 = 274877906944 := by norm_num
  rw [hconst] at hmin
  have hmin' : (274877906944 : ℤ) ≤
      min (min (A.l * B.l) (A.l * B.r)) (min (A.r * B.l) (A.r * B.r)) := hmin
  omega

lemma bodyCr_mem (br : PhaseBranch x y H BRx BRy xR yR) :
    Interval.Mem (bodyCr x y H) (bodyCrR xR yR br.H) := by
  unfold bodyCr bodyCrR
  have h2 : Interval.Mem (point 2) (2 : ℝ) := by simpa using point_mem 2
  have h := Interval.sub_mem (Interval.mul_mem h2 br.hH)
    (Interval.mul_mem halfI_mem (Interval.add_mem br.hx.U br.hy.U))
  convert h using 2 <;> ring

lemma bodyZ_mem (br : PhaseBranch x y H BRx BRy xR yR) :
    Interval.Mem (bodyZ x y H) (bodyZR x y xR yR H br.H) := by
  unfold bodyZ bodyZR
  have h := Interval.add_mem (bodyCr_mem br)
    (by
      have hp : Interval.Mem (pt (ab (div (mul x.b y.b) H)))
          ((ab (div (mul x.b y.b) H) : ℝ) / 67108864) := by
        apply pt_mem
        field_simp
      exact hp)
  simpa using h

lemma bodyCm_mem (br : PhaseBranch x y H BRx BRy xR yR)
    (ha : BasisMem BIa BRx) (hb : BasisMem BIb BRy)
    (hdenpos : 0 < (mul BIa.X0 BIb.X0).l) :
    Interval.Mem (bodyCm x y H BIa BIb) (bodyCmR x y xR yR BRx BRy H br.H) := by
  unfold bodyCm bodyCmR
  exact Interval.div_mem (bodyZ_mem br) (Interval.mul_mem ha.X0 hb.X0) hdenpos

set_option maxHeartbeats 4000000 in
lemma phaseBody_sound (br : PhaseBranch x y H BRx BRy xR yR)
    (ha : BasisMem BIa BRx) (hb : BasisMem BIb BRy)
    (haxl : Interval.D0 / 128 ≤ BIa.X0.l)
    (hbxl : Interval.D0 / 128 ≤ BIb.X0.l) :
    phaseBody x y H BIa BIb = true := by
  have hcr_mem := bodyCr_mem br
  have hcrr : 0 ≤ (bodyCr x y H).r := by
    have hup : 67108864 * bodyCrR xR yR br.H ≤ ((bodyCr x y H).r : ℝ) := by
      simpa [Interval.Mem, Interval.D0R] using hcr_mem.2
    have hnonneg : 0 ≤ 67108864 * bodyCrR xR yR br.H :=
      mul_nonneg (by norm_num) br.hcr
    have : (0 : ℝ) ≤ ((bodyCr x y H).r : ℝ) := le_trans hnonneg hup
    exact_mod_cast this
  have hZ_mem := bodyZ_mem br
  have hdiv_mem : Interval.Mem (div (mul x.b y.b) H) (xR.b * yR.b / br.H) :=
    Interval.div_mem (Interval.mul_mem br.hx.b br.hy.b) br.hH br.hHl
  have habs_b := ab_div_bound br.hx.b br.hy.b br.hH br.hHl
  have hab_nonneg : (0 : ℝ) ≤ (ab (div (mul x.b y.b) H) : ℝ) := by
    have h := Interval.abs_le_ab hdiv_mem
    have hnn : 0 ≤ |Interval.D0R * (xR.b * yR.b / br.H)| := abs_nonneg _
    exact le_trans hnn (by simpa using h)
  have hZ_nonneg : 0 ≤ bodyZR x y xR yR H br.H := by
    unfold bodyZR bodyCrR
    exact add_nonneg br.hcr (div_nonneg hab_nonneg (by norm_num))
  have haxlZ : (524288 : ℤ) ≤ BIa.X0.l := by
    have hD : Interval.D0 / 128 = (524288 : ℤ) := by decide
    omega
  have hbxlZ : (524288 : ℤ) ≤ BIb.X0.l := by
    have hD : Interval.D0 / 128 = (524288 : ℤ) := by decide
    omega
  have haX0r : (524288 : ℤ) ≤ BIa.X0.r := by
    have hmem := ha.X0
    have h1 : (524288 : ℝ) ≤ (BIa.X0.l : ℝ) := by exact_mod_cast haxlZ
    have h2 : (BIa.X0.l : ℝ) ≤ Interval.D0R * BRx.X0 := by simpa [Interval.Mem] using hmem.1
    have h3 : Interval.D0R * BRx.X0 ≤ (BIa.X0.r : ℝ) := by simpa [Interval.Mem] using hmem.2
    have h4 : (524288 : ℝ) ≤ (BIa.X0.r : ℝ) := le_trans h1 (le_trans h2 h3)
    exact_mod_cast h4
  have hbX0r : (524288 : ℤ) ≤ BIb.X0.r := by
    have hmem := hb.X0
    have h1 : (524288 : ℝ) ≤ (BIb.X0.l : ℝ) := by exact_mod_cast hbxlZ
    have h2 : (BIb.X0.l : ℝ) ≤ Interval.D0R * BRy.X0 := by simpa [Interval.Mem] using hmem.1
    have h3 : Interval.D0R * BRy.X0 ≤ (BIb.X0.r : ℝ) := by simpa [Interval.Mem] using hmem.2
    have h4 : (524288 : ℝ) ≤ (BIb.X0.r : ℝ) := le_trans h1 (le_trans h2 h3)
    exact_mod_cast h4
  have hdenpos : 0 < (mul BIa.X0 BIb.X0).l := by
    have haxl' : Interval.D0 / 128 ≤ BIa.X0.l := by
      rw [show Interval.D0 / 128 = (524288 : ℤ) by decide]; exact haxlZ
    have hbxl' : Interval.D0 / 128 ≤ BIb.X0.l := by
      rw [show Interval.D0 / 128 = (524288 : ℤ) by decide]; exact hbxlZ
    have haX0r' : Interval.D0 / 128 ≤ BIa.X0.r := by
      rw [show Interval.D0 / 128 = (524288 : ℤ) by decide]; exact haX0r
    have hbX0r' : Interval.D0 / 128 ≤ BIb.X0.r := by
      rw [show Interval.D0 / 128 = (524288 : ℤ) by decide]; exact hbX0r
    exact mul_l_pos_of_ge haxl' haX0r' hbxl' hbX0r'
  have hcm_mem := bodyCm_mem br ha hb hdenpos
  have hX0prodpos : 0 < BRx.X0 * BRy.X0 := mul_pos br.hX0pos br.hX0pos'
  have hcm_val_nonneg : 0 ≤ bodyCmR x y xR yR BRx BRy H br.H :=
    div_nonneg hZ_nonneg hX0prodpos.le
  have hcmr : 0 ≤ (bodyCm x y H BIa BIb).r := by
    have hup : 67108864 * bodyCmR x y xR yR BRx BRy H br.H ≤
        ((bodyCm x y H BIa BIb).r : ℝ) := by
      simpa [Interval.Mem, Interval.D0R] using hcm_mem.2
    have hnonneg : 0 ≤ 67108864 * bodyCmR x y xR yR BRx BRy H br.H :=
      mul_nonneg (by norm_num) hcm_val_nonneg
    have : (0 : ℝ) ≤ ((bodyCm x y H BIa BIb).r : ℝ) := le_trans hnonneg hup
    exact_mod_cast this
  have hCeq : br.C = |br.C0| := by
    rw [br.hC0def]
    have hsgnk : |(br.sgn : ℝ) * (br.k : ℝ)| = 1 := by
      rcases br.hsgn with h | h <;> rcases br.hk with hk | hk <;> simp [h, hk]
    rw [abs_mul, hsgnk, one_mul, abs_of_nonneg br.hC]
  have hnum_le : bodyCrR xR yR br.H + |xR.b * yR.b / br.H| ≤ bodyZR x y xR yR H br.H := by
    unfold bodyZR
    linarith [habs_b]
  have hCle : br.C ≤ bodyCmR x y xR yR BRx BRy H br.H := by
    rw [hCeq]
    refine le_trans br.hcm ?_
    exact div_le_div_of_nonneg_right hnum_le hX0prodpos.le
  have hD0C_le_cmr : (67108864 : ℝ) * br.C ≤ ((bodyCm x y H BIa BIb).r : ℝ) := by
    have hup : Interval.D0R * bodyCmR x y xR yR BRx BRy H br.H ≤
        ((bodyCm x y H BIa BIb).r : ℝ) := by
      simpa [Interval.Mem] using hcm_mem.2
    have hmul : Interval.D0R * br.C ≤ Interval.D0R * bodyCmR x y xR yR BRx BRy H br.H :=
      mul_le_mul_of_nonneg_left hCle Interval.D0_posR.le
    exact le_trans hmul (by simpa [Interval.D0R] using hup)
  have hC_le_D0 : (67108864 : ℝ) * br.C ≤ 67108864 := by
    have hC1 : br.C ≤ 1 := by nlinarith [br.hC, br.hS, br.hCS]
    nlinarith
  have hCcmr : Interval.D0R * br.C ≤
      ((min (bodyCm x y H BIa BIb).r Interval.D0 : ℤ) : ℝ) := by
    rw [Int.cast_min]
    apply le_min
    · simpa [Interval.D0R] using hD0C_le_cmr
    · simpa [Interval.D0, Interval.D0R] using hC_le_D0
  unfold phaseBody
  dsimp only
  rw [if_neg (not_lt.mpr hcrr)]
  rw [if_neg (not_lt.mpr hcmr)]
  exact phaseEs_sound br ha hb (min (bodyCm x y H BIa BIb).r Interval.D0) hCcmr


set_option maxHeartbeats 4000000 in
theorem phaseF_sound (br : PhaseBranch x y H BRx BRy xR yR) :
    phaseF x y H = true := by
  unfold phaseF
  cases hx : basisInitF x with
  | none => rfl
  | some a =>
      cases hy : basisInitF y with
      | none => rfl
      | some b =>
          dsimp only
          exact phaseBody_sound br (br.hBx a hx) (br.hBy b hy)
            (basisInitF_X0_ge hx) (basisInitF_X0_ge hy)

end Sphere.Work.M341.Far.Phase
