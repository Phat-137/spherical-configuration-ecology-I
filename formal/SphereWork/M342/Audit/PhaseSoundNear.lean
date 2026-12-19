import SphereWork.M342.Canon.PhaseBranchMain
import SphereWork.M342.Canon.PhaseCertBridge
import SphereWork.M342.Canon.StageAll
import SphereWork.M342.Audit.Defs

noncomputable section
set_option maxHeartbeats 2000000
open scoped RealInnerProductSpace BigOperators

namespace Sphere.Work.M342.Audit

open Sphere Sphere.Tasks
open Sphere.Work.M341
open Sphere.Work.M341.Phase
open Sphere.Work.M341.Interval
open Sphere.Work.M341.ChkSound
open Sphere.Work.M341.Cert
open Sphere.Work.M341.Cover
open Sphere.Work.M341.Assembly
open Sphere.Work.M341.Stage
open Sphere.Work.M341.CertBridge
open Sphere.Work.M341.PhaseGeom
open Sphere.Proofs.M341Interface

/-- Real layer data of the checker as a `PhaseLayR`. -/
def toPhaseLayR (LR : ChkSound.LayR) : PhaseLayR :=
  { U := LR.U, b := LR.b, c := LR.c, a := LR.a,
    R00 := LR.R00, R01 := LR.R01, R02 := LR.R02,
    R11 := LR.R11, R12 := LR.R12, Aiso := LR.Aiso, p0 := LR.p0,
    rv0 := LR.rv0, rv1 := LR.rv1, rv2 := LR.rv2,
    A0 := LR.A0, A1 := LR.A1, A2 := LR.A2 }

lemma phaseLayMem_toLay (LI : Cert.Lay) (LR : ChkSound.LayR)
    (h : ChkSound.LayMem LI LR) :
    PhaseLayMem (toLay LI) (toPhaseLayR LR) := by
  rcases h with ⟨hb, hd⟩
  exact ⟨hb.U, hb.b, hb.c, hb.a, hd.R00, hd.R01, hd.R02, hd.R11, hd.R12,
    hd.Aiso, hd.p0, hd.rv0, hd.rv1, hd.rv2, hd.A0, hd.A1, hd.A2⟩

private lemma PhaseLayR_ext' {a b : PhaseLayR}
    (h1 : a.U = b.U) (h2 : a.b = b.b) (h3 : a.c = b.c) (h4 : a.a = b.a)
    (h5 : a.R00 = b.R00) (h6 : a.R01 = b.R01) (h7 : a.R02 = b.R02)
    (h8 : a.R11 = b.R11) (h9 : a.R12 = b.R12) (h10 : a.Aiso = b.Aiso)
    (h11 : a.p0 = b.p0) (h12 : a.rv0 = b.rv0) (h13 : a.rv1 = b.rv1)
    (h14 : a.rv2 = b.rv2) (h15 : a.A0 = b.A0) (h16 : a.A1 = b.A1)
    (h17 : a.A2 = b.A2) : a = b := by
  cases a; cases b
  simp_all

lemma toPhaseLayR_mkLayR_eq_layR_of_Y (h : ℝ) (Y : Points 4) :
    toPhaseLayR (mkLayR (1 - h) h (aLen Y 0) (aLen Y 1) (aLen Y 2)
      (beta4 Y 0) (beta4 Y 1) (beta4 Y 2)) = layR_of_Y h Y := by
  refine PhaseLayR_ext' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (simp [toPhaseLayR, mkLayR, layR_of_Y, R00, R01, R02, R11, R12, R22, Aisoval, pval0,
      deltaval, lU, lV, lW, lb, lc, la, lL, lG, lF, betaSum, Fin.sum_univ_three];
     try ring; try simp)

/-- Near-domain variant of canonical `PhaseSound`: only the upper bound on the
deficit and the near range are used; the lower far bound 1/20 is not needed. -/
theorem phaseSound_near
    (hM338 : M338) (hM340 : M340)
    (B : Cert.Box) (z : Fin 13 → ℝ)
    (hBgood : BoxHiGood B)
    (hfeas : FeasibleNear z)
    (hfull : Sphere.Work.M341.Stage.BoxFullRel B z) :
    Cert.phaseCheck B.x B.y (Cert.isub (Cert.cI 1) B.d) = true := by
  obtain ⟨X, h, Y, Z, hcap, hbh, hbest, hle, hz, hm⟩ := hfull
  obtain ⟨hfeas', hd0, hd1⟩ := hfeas
  have hz0 : z 0 = 1 - h := by rw [hz]; rfl
  have hd1' : 1 / 100 ≤ 1 - h := by rw [← hz0]; exact hd0
  have hd2' : 1 - h ≤ 1 / 20 := by rw [← hz0]; exact hd1
  have hpos : 0 < h := by linarith
  have hnorm := hbest.2.2.1
  have hh : ‖center4 Y‖ ^ 2 = h := hnorm.2.1
  have hneg : center4 Z = -center4 Y := hnorm.2.2
  have hhZ : ‖center4 Z‖ ^ 2 = h := by rw [hneg, norm_neg, hh]
  have hnY : ∀ i : Fin 4, ‖Y i‖ ^ 2 = 3 := Y_norm_sq_eq_three hcap hnorm
  have hnZ : ∀ i : Fin 4, ‖Z i‖ ^ 2 = 3 := Z_norm_sq_eq_three hcap hnorm
  let LRx := mkLayR (1 - h) h (aLen Y 0) (aLen Y 1) (aLen Y 2)
    (beta4 Y 0) (beta4 Y 1) (beta4 Y 2)
  let LRy := mkLayR (1 - h) h (aLen Z 0) (aLen Z 1) (aLen Z 2)
    (beta4 Z 0) (beta4 Z 1) (beta4 Z 2)
  have hx : PhaseLayMem (toLay B.x) (toPhaseLayR LRx) := phaseLayMem_toLay B.x LRx hm.x
  have hy : PhaseLayMem (toLay B.y) (toPhaseLayR LRy) := phaseLayMem_toLay B.y LRy hm.y
  have hxR : toPhaseLayR LRx = layR_of_Y h Y := toPhaseLayR_mkLayR_eq_layR_of_Y h Y
  have hyR : toPhaseLayR LRy = layR_of_Y h Z := toPhaseLayR_mkLayR_eq_layR_of_Y h Z
  have hx' : PhaseLayMem (toLay B.x) (layR_of_Y h Y) := by rw [← hxR]; exact hx
  have hy' : PhaseLayMem (toLay B.y) (layR_of_Y h Z) := by rw [← hyR]; exact hy
  have hmd : Interval.Mem (CertBridge.toI B.d) (1 - h) := hm.d
  have hHmem : Interval.Mem (CertBridge.toI (Cert.isub (Cert.cI 1) B.d)) h := by
    have hp1 : Interval.Mem (point 1) (1 : ℝ) := Interval.point_mem 1
    have hs := Interval.sub_mem (A := point 1) (B := CertBridge.toI B.d) hp1 hmd
    have heq : (1 : ℝ) - (1 - h) = h := by ring
    rw [heq] at hs
    simpa [toI_isub, toI_cI] using hs
  have hHl : 0 < (CertBridge.toI (Cert.isub (Cert.cI 1) B.d)).l := by
    have hb2 : B.d.r ≤ 16777216 := by
      have h : B.d.r ≤ (Cert.D0 * 25 + 99) / 100 := hBgood
      have hc : (Cert.D0 * 25 + 99) / 100 = 16777216 := by decide
      rwa [hc] at h
    have hl : (CertBridge.toI (Cert.isub (Cert.cI 1) B.d)).l = 67108864 - B.d.r := rfl
    rw [hl]
    exact Int.sub_pos.mpr (lt_of_le_of_lt hb2 (by decide))
  rw [CertBridge.phaseCheck_trans B.x B.y (Cert.isub (Cert.cI 1) B.d)]
  cases ha : basisInitF (toLay B.x) with
  | none => simp [phaseF, ha]
  | some a =>
    cases hb : basisInitF (toLay B.y) with
    | none => simp [phaseF, ha, hb]
    | some b =>
      have hR00Y : 0 < R00 h Y := by
        have h' := (R00_pos_of_basisInit ha hx').1
        simpa [layR_of_Y_R00] using h'
      have hsubY : 0 < R11 h Y - R01 h Y ^ 2 / R00 h Y := by
        have h' := R11_sub_pos_of_basisInit ha hx'
        simpa [layR_of_Y_R11, layR_of_Y_R01, layR_of_Y_R00] using h'
      have hR00Z : 0 < R00 h Z := by
        have h' := (R00_pos_of_basisInit hb hy').1
        simpa [layR_of_Y_R00] using h'
      have hsubZ : 0 < R11 h Z - R01 h Z ^ 2 / R00 h Z := by
        have h' := R11_sub_pos_of_basisInit hb hy'
        simpa [layR_of_Y_R11, layR_of_Y_R01, layR_of_Y_R00] using h'
      obtain ⟨e1, e2, hAY⟩ := exists_layerAdapted hh hpos hnY hR00Y hsubY
      obtain ⟨f1, f2, hAZ⟩ := exists_layerAdapted hhZ hpos hnZ hR00Z hsubZ
      have hbr := phaseBranch_of_geom hM338 hM340 hbest hpos hxR hyR hHmem hHl
        hx hy a ha b hb e1 e2 f1 f2 hAY hAZ
      obtain ⟨br⟩ := hbr
      exact phaseF_sound br

end Sphere.Work.M342.Audit
