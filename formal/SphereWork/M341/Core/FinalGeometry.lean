-- Adapted by inertia42 from rofmulc18k, #875, CC BY-NC 4.0.
-- Source at c252f461427af084ff1fab56f4d4961810c2d68f
-- formal/SphereWork/M342/Canon/FinalGeometry.lean
-- Far-domain version with independent modules and declarations. See LICENSE and NOTICE.md.
import SphereWork.M341.Core.FinalRules

set_option maxHeartbeats 4000000

namespace Sphere.Work.M341.Far.FinalSound
open Sphere.Work.M341.Far
open Sphere.Work.M341.Far.Cert
open Sphere.Work.M341.Far.ChkSound
open Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

noncomputable def mkLayY (h : ℝ) (Y : Points 4) : LayR :=
  mkLayR (1 - h) h (M341FarInterface.lU Y) (M341FarInterface.lV Y) (M341FarInterface.lW Y)
    (M341FarInterface.lb Y) (M341FarInterface.lc Y) (M341FarInterface.la Y)

lemma cmomReal_eq_mdev (h : ℝ) (Y Z : Points 4) :
    cmomReal (1 - h) (mkLayY h Y) (mkLayY h Z) =
      M341FarInterface.cmomG h +
        (41 / 5 - 4 * (1 - h)) *
          (M341FarInterface.mdevE Y h + M341FarInterface.mdevE Z h) -
        8 * (M341FarInterface.mdevC Y h + M341FarInterface.mdevC Z h) := by
  unfold cmomReal cmomRealE cmomRealC mkLayY
  unfold M341FarInterface.cmomG M341FarInterface.mdevE M341FarInterface.mdevC
    M341FarInterface.mdevZ M341FarInterface.mdevR
  simp only [mkLayR_f, mkLayR_g, mkLayR_W, M341FarInterface.lU, M341FarInterface.lV,
    M341FarInterface.lW, M341FarInterface.lF, M341FarInterface.lG]
  ring

lemma blockEIntReal_eq_qval (h : ℝ) (Y Z : Points 4)
    (hsum : M341FarInterface.lU Y + M341FarInterface.lV Y + M341FarInterface.lW Y = 2 + (1 - h))
    (hLs : M341FarInterface.lb Y ^ 2 + M341FarInterface.lc Y ^ 2 + M341FarInterface.la Y ^ 2 =
      M341FarInterface.lL Y) :
    blockEIntReal h (mkLayY h Y) (mkLayY h Z) =
      M341FarInterface.qval0 Y + M341FarInterface.qval1 Y - M341FarInterface.qval2 Z := by
  have hq := M341FarInterface.qsum12 Y h hsum hLs
  have hq2 : M341FarInterface.qval2 Z =
      2 * M341FarInterface.lW Z - M341FarInterface.lW Z ^ 2 - M341FarInterface.lL Z -
        M341FarInterface.la Z ^ 2 := rfl
  rw [hq2, hq]
  unfold blockEIntReal mkLayY
  simp only [mkLayR_W, mkLayR_f, mkLayR_g, mkLayR_L, mkLayR_a, mkLayR_q2]
  unfold M341FarInterface.lU M341FarInterface.lV M341FarInterface.lW M341FarInterface.lF
    M341FarInterface.lG M341FarInterface.la M341FarInterface.lb M341FarInterface.lc
    M341FarInterface.lL betaSum
  simp only [Fin.sum_univ_three]
  simp only [M341FarInterface.lU, M341FarInterface.lV]
  ring

lemma blockUpReal_eq (h : ℝ) (Y Z : Points 4) :
    blockUpReal h (mkLayY h Y) (mkLayY h Z) =
      4 * (2 * h - 1 - (2 * (1 - h) - M341FarInterface.lW Y - M341FarInterface.lW Z) / 4) ^ 2
        + ((M341FarInterface.lF (1 - h) Y - M341FarInterface.lG (1 - h) Y) ^ 2 +
            (M341FarInterface.lF (1 - h) Z - M341FarInterface.lG (1 - h) Z) ^ 2) / 4 := by
  unfold blockUpReal mkLayY
  simp only [mkLayR_W, mkLayR_f, mkLayR_g]
  unfold M341FarInterface.lF M341FarInterface.lG M341FarInterface.lU M341FarInterface.lV
    M341FarInterface.lW
  ring

theorem cmomAux_of_M339 (hM337 : M337) (hM339 : M339)
    {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hbest : bestLayers X Y Z h)
    (B : Cert.Box)
    (hB : BoxMem B (1 - h) (mkLayY h Y) (mkLayY h Z)) :
    cmomAux B = true := by
  apply cmomAux_sound B.d B.x B.y (1 - h) (mkLayY h Y) (mkLayY h Z) hB.d hB.x hB.y
  rw [cmomReal_eq_mdev]
  have hUY := M341FarInterface.sum_lU_of_M337 hM337 hbest
  have hUZ := M341FarInterface.sum_lU_of_M337_Z hM337 hbest
  exact M341FarInterface.cmom_of_M339 hM339 hbest hUY hUZ

theorem blockAux_of_M338 (hM337 : M337) (hM338 : M338)
    {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hbest : bestLayers X Y Z h)
    (B : Cert.Box) (HI : Cert.I)
    (hH : MemC HI h)
    (hB : BoxMem B (1 - h) (mkLayY h Y) (mkLayY h Z)) :
    blockAux B.x B.y HI = true := by
  have hsumY := M341FarInterface.sum_lU_of_M337 hM337 hbest
  have hsumZ := M341FarInterface.sum_lU_of_M337_Z hM337 hbest
  have hLsY : M341FarInterface.lb Y ^ 2 + M341FarInterface.lc Y ^ 2 + M341FarInterface.la Y ^ 2 =
      M341FarInterface.lL Y := by
    simp [M341FarInterface.lb, M341FarInterface.lc, M341FarInterface.la, M341FarInterface.lL,
      betaSum, Fin.sum_univ_three]
  have hLsZ : M341FarInterface.lb Z ^ 2 + M341FarInterface.lc Z ^ 2 + M341FarInterface.la Z ^ 2 =
      M341FarInterface.lL Z := by
    simp [M341FarInterface.lb, M341FarInterface.lc, M341FarInterface.la, M341FarInterface.lL,
      betaSum, Fin.sum_univ_three]
  apply blockAux_sound B.x B.y HI h (mkLayY h Y) (mkLayY h Z) hH hB.x hB.y
  · have h338 := hM338 X Y Z h hbest
    have hcross := h338.2.2.1 0 0
    have hnn : 0 ≤ abs (⟪axis4 Y 0, axis4 Z 0⟫ : ℝ) := abs_nonneg _
    have h2 : 0 ≤ 2 * h - (M341FarInterface.lU Y + M341FarInterface.lU Z) / 2 := by
      have := le_trans hnn hcross
      simpa [M341FarInterface.lU, aLen] using this
    exact h2
  · rw [blockEIntReal_eq_qval h Y Z hsumY hLsY, blockUpReal_eq h Y Z]
    exact M341FarInterface.blockE_le_up hM337 hM338 hbest
  · have hbest' := M341FarInterface.bestLayers_exchange hbest
    have hsumY' := M341FarInterface.sum_lU_of_M337 hM337 hbest'
    have hsumZ' := M341FarInterface.sum_lU_of_M337_Z hM337 hbest'
    have hLsY' : M341FarInterface.lb Z ^ 2 + M341FarInterface.lc Z ^ 2 + M341FarInterface.la Z ^ 2 =
        M341FarInterface.lL Z := hLsZ
    have hLE : blockEIntReal h (mkLayY h Z) (mkLayY h Y) =
        M341FarInterface.qval0 Z + M341FarInterface.qval1 Z - M341FarInterface.qval2 Y :=
      blockEIntReal_eq_qval h Z Y hsumY' hLsY'
    have hUP1 : 4 * (2 * h - 1 - (2 * (1 - h) - M341FarInterface.lW Z - M341FarInterface.lW Y) / 4) ^ 2
        + ((M341FarInterface.lF (1 - h) Z - M341FarInterface.lG (1 - h) Z) ^ 2 +
            (M341FarInterface.lF (1 - h) Y - M341FarInterface.lG (1 - h) Y) ^ 2) / 4
        = blockUpReal h (mkLayY h Y) (mkLayY h Z) := by
      rw [blockUpReal_eq h Y Z]; ring
    rw [hLE, ← hUP1]
    exact M341FarInterface.blockE_le_up hM337 hM338 hbest'

theorem finalGuard_of_M338 (hM338 : M338)
    {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hbest : bestLayers X Y Z h)
    (dI HI : Cert.I) (B : Cert.Box)
    (hH : MemC HI h)
    (hB : BoxMem B (1 - h) (mkLayY h Y) (mkLayY h Z)) :
    finalGuard dI HI B = true := by
  apply finalGuard_sound dI HI B (1 - h) h (mkLayY h Y) (mkLayY h Z) hH hB.x hB.y
  have hb0Y : 0 ≤ M341FarInterface.lb Y := (hbest.2.2.2.1).2.1
  have ha0Y : 0 ≤ M341FarInterface.la Y := (hbest.2.2.2.1).2.2
  have hb0Z : 0 ≤ M341FarInterface.lb Z := (hbest.2.2.2.2).2.1
  have ha0Z : 0 ≤ M341FarInterface.la Z := (hbest.2.2.2.2).2.2
  have hdx : dxReal (mkLayY h Y) ≤ M341FarInterface.ell Y := by
    unfold dxReal mkLayY
    simp only [mkLayR_a, mkLayR_b, mkLayR_c]
    unfold M341FarInterface.la M341FarInterface.lb M341FarInterface.lc
    apply max_le
    · apply max_le
      · exact M341FarInterface.ell_ge_a Y
      · exact M341FarInterface.ell_ge_b Y
    · apply max_le
      · exact M341FarInterface.ell_ge_abs_c Y hb0Y ha0Y
      · exact M341FarInterface.ell_ge_a_add_b_sub_c Y
  have hdy : dxReal (mkLayY h Z) ≤ M341FarInterface.ell Z := by
    unfold dxReal mkLayY
    simp only [mkLayR_a, mkLayR_b, mkLayR_c]
    unfold M341FarInterface.la M341FarInterface.lb M341FarInterface.lc
    apply max_le
    · apply max_le
      · exact M341FarInterface.ell_ge_a Z
      · exact M341FarInterface.ell_ge_b Z
    · apply max_le
      · exact M341FarInterface.ell_ge_abs_c Z hb0Z ha0Z
      · exact M341FarInterface.ell_ge_a_add_b_sub_c Z
  have hswap := M341FarInterface.swap_bound hM338 hbest
  linarith

end Sphere.Work.M341.Far.FinalSound
