import SphereWork.M528.M526.TaylorCoeffs
import SphereWork.M528.M526.PlaneJets
import Mathlib.Analysis.Calculus.FDeriv.Analytic

noncomputable section
open scoped Topology
namespace Sphere.Proofs.M528Work

open Sphere Sphere.Tasks Sphere.Proofs.M526Work Filter

/-- Joint analyticity of `softExp` in the exponent parameter and the argument. -/
lemma softExp_analytic_joint {s0 t0 : ℝ} (hs : s0 ≠ 0) :
    AnalyticAt ℝ (fun q : ℝ × ℝ => softExp q.1 q.2) (s0, t0) := by
  have hfst : AnalyticAt ℝ (fun q : ℝ × ℝ => q.1) (s0, t0) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt (s0, t0)
  have hsnd : AnalyticAt ℝ (fun q : ℝ × ℝ => q.2) (s0, t0) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt (s0, t0)
  have hlin : AnalyticAt ℝ (fun q : ℝ × ℝ => q.1 * q.2) (s0, t0) := hfst.mul hsnd
  have hexp : AnalyticAt ℝ (fun q : ℝ × ℝ => Real.exp (q.1 * q.2)) (s0, t0) :=
    (Real.contDiff_exp.contDiffAt (x := s0 * t0)).analyticAt.comp_of_eq hlin rfl
  have hnum : AnalyticAt ℝ (fun q : ℝ × ℝ => Real.exp (q.1 * q.2) - 1) (s0, t0) :=
    hexp.sub analyticAt_const
  exact hnum.div hfst hs

/-- Ambient parameter space for joint analyticity: `(s, M, z)`. -/
abbrev Q3 := ℝ × (ℝ × Vec 3)

private def qS (q : Q3) : ℝ := q.1
private def qM (q : Q3) : ℝ := q.2.1
private def qZ (q : Q3) (i : Fin 3) : ℝ := q.2.2 i

private lemma qS_analytic (q0 : Q3) : AnalyticAt ℝ qS q0 :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × Vec 3)).analyticAt q0

private lemma qM_analytic (q0 : Q3) : AnalyticAt ℝ qM q0 :=
  ((ContinuousLinearMap.fst ℝ ℝ (Vec 3)).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × Vec 3))).analyticAt q0

private lemma qZ_analytic (q0 : Q3) (i : Fin 3) : AnalyticAt ℝ (fun q => qZ q i) q0 :=
  (((ContinuousLinearMap.proj i).comp
    (ContinuousLinearMap.snd ℝ ℝ (Vec 3))).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × Vec 3))).analyticAt q0

private lemma qPair_analytic (q0 : Q3) (i : Fin 3) :
    AnalyticAt ℝ (fun q : Q3 => (qM q, qZ q i)) q0 := by
  let A : Q3 →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (Vec 3)).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × Vec 3))
  let B : Q3 →L[ℝ] ℝ :=
    ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (Vec 3))).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × Vec 3))
  exact (A.prod B).analyticAt q0

private lemma qDep_analytic {s0 m : ℝ} (hm : 0 < m) (hm' : m < 1/4) (i : Fin 3) :
    AnalyticAt ℝ (fun q : Q3 => sectorDepth q.2.1 (q.2.2 i)) (s0, m, 0) := by
  have h := (sectorDepth_analytic m hm hm').comp_of_eq (qPair_analytic (s0, m, 0) i)
    (by simp [qM, qZ])
  simpa [Function.comp_def, qM, qZ] using h

private lemma qLowRad_analytic {s0 m : ℝ} (hm : 0 < m) (hm' : m < 1/4) (i : Fin 3) :
    AnalyticAt ℝ (fun q : Q3 => sectorRadius q.2.1 (q.2.2 i)) (s0, m, 0) := by
  have h := (sectorRadius_analytic m hm hm').comp_of_eq (qPair_analytic (s0, m, 0) i)
    (by simp [qM, qZ])
  simpa [Function.comp_def, qM, qZ] using h

private lemma qRad_analytic {s0 m : ℝ} (hm : 0 < m) (hm' : m < 1/4) :
    AnalyticAt ℝ (fun q : Q3 => upperRadius q.2.1) (s0, m, 0) := by
  have hm2 : 0 < 1 - m^2 := by nlinarith [hm, hm']
  have hsq : AnalyticAt ℝ (fun q : Q3 => q.2.1 ^ 2) (s0, m, 0) :=
    (qM_analytic (s0, m, 0)).pow 2
  have hlin : AnalyticAt ℝ (fun q : Q3 => 1 - q.2.1 ^ 2) (s0, m, 0) :=
    analyticAt_const.sub hsq
  have hsqrt : AnalyticAt ℝ Real.sqrt (1 - m^2) :=
    (Real.contDiffAt_sqrt hm2.ne').analyticAt
  have h := hsqrt.comp_of_eq hlin (by simp)
  simpa [Function.comp_def, upperRadius] using h

private lemma qTheta_analytic (q0 : Q3) (i : Fin 3) :
    AnalyticAt ℝ (fun q : Q3 => sectorAngle (q.2.2 i)) q0 := by
  unfold sectorAngle
  exact analyticAt_const.add (qZ_analytic q0 i)

private lemma qCos_analytic {q0 : Q3} {g : Q3 → ℝ} (h : AnalyticAt ℝ g q0) :
    AnalyticAt ℝ (fun q : Q3 => Real.cos (g q)) q0 := by
  have hc : AnalyticAt ℝ Real.cos (g q0) := Real.analyticAt_cos
  exact hc.comp h

private lemma qHalf_analytic {q0 : Q3} {g : Q3 → ℝ} (h : AnalyticAt ℝ g q0) :
    AnalyticAt ℝ (fun q : Q3 => g q / 2) q0 := by
  have he : (fun q : Q3 => g q / 2) = fun q => (1/2 : ℝ) * g q := by
    funext q; ring
  rw [he]
  exact analyticAt_const.mul h

private lemma qUp_analytic {s0 m : ℝ} (hm : 0 < m) (hm' : m < 1/4) (i : Fin 3) :
    AnalyticAt ℝ (fun q : Q3 => sectorUp q.2.1 (q.2.2 i)) (s0, m, 0) := by
  unfold sectorUp
  have hr := qRad_analytic (s0 := s0) hm hm'
  have hc := qCos_analytic (qTheta_analytic (s0, m, 0) i)
  exact ((hr.mul hr).mul hc).add ((qM_analytic (s0, m, 0)).mul (qM_analytic (s0, m, 0)))

private lemma qNear_analytic {s0 m : ℝ} (hm : 0 < m) (hm' : m < 1/4) (i : Fin 3) :
    AnalyticAt ℝ (fun q : Q3 => sectorNear q.2.1 (q.2.2 i)) (s0, m, 0) := by
  unfold sectorNear
  have hc := qCos_analytic (qHalf_analytic (qTheta_analytic (s0, m, 0) i))
  have hr := qRad_analytic (s0 := s0) hm hm'
  have hl := qLowRad_analytic (s0 := s0) hm hm' i
  have hd := qDep_analytic (s0 := s0) hm hm' i
  exact (((hr.mul hl).mul hc).sub ((qM_analytic (s0, m, 0)).mul hd))

private lemma qLower_analytic {s0 m : ℝ} (hm : 0 < m) (hm' : m < 1/4) (i j k : Fin 3) :
    AnalyticAt ℝ (fun q : Q3 => sectorLower q.2.1 (q.2.2 i) (q.2.2 j) (q.2.2 k))
      (s0, m, 0) := by
  unfold sectorLower
  have hc := qCos_analytic (qHalf_analytic (qTheta_analytic (s0, m, 0) i))
  have hj := qDep_analytic (s0 := s0) hm hm' j
  have hk := qDep_analytic (s0 := s0) hm hm' k
  have hrj := qLowRad_analytic (s0 := s0) hm hm' j
  have hrk := qLowRad_analytic (s0 := s0) hm hm' k
  exact ((hj.mul hk).sub (((hrj.mul hrk)).mul hc))

private lemma qFar_analytic {s0 m : ℝ} (hm : 0 < m) (hm' : m < 1/4) (i j k : Fin 3) :
    AnalyticAt ℝ (fun q : Q3 => sectorFar q.2.1 (q.2.2 i) (q.2.2 j) (q.2.2 k))
      (s0, m, 0) := by
  unfold sectorFar
  have hθ := (qTheta_analytic (s0, m, 0) j).sub (qTheta_analytic (s0, m, 0) k)
  have hc := qCos_analytic (qHalf_analytic hθ)
  have hr := qRad_analytic (s0 := s0) hm hm'
  have hl := qLowRad_analytic (s0 := s0) hm hm' i
  have hd := qDep_analytic (s0 := s0) hm hm' i
  exact ((((hr.mul hl).mul hc).neg).sub ((qM_analytic (s0, m, 0)).mul hd))

private lemma qSoft_analytic {q0 : Q3} (hs : q0.1 ≠ 0) {g : Q3 → ℝ}
    (hg : AnalyticAt ℝ g q0) :
    AnalyticAt ℝ (fun q : Q3 => softExp q.1 (g q)) q0 := by
  exact (softExp_analytic_joint (s0 := q0.1) (t0 := g q0) hs).comp₂ (qS_analytic q0) hg

private lemma qSector_analytic {s0 m : ℝ} (hs : s0 ≠ 0) (hm : 0 < m) (hm' : m < 1/4)
    (i j k : Fin 3) :
    AnalyticAt ℝ (fun q : Q3 => sector (softExp q.1) q.2.1 (q.2.2 i) (q.2.2 j) (q.2.2 k))
      (s0, m, 0) := by
  have hs0 : ((s0, m, (0 : Vec 3)) : Q3).1 ≠ 0 := hs
  unfold sector
  have h0 := qSoft_analytic (q0 := (s0, m, 0)) hs0 (qDep_analytic (s0 := s0) hm hm' i).neg
  have h1 := qSoft_analytic (q0 := (s0, m, 0)) hs0 (qUp_analytic (s0 := s0) hm hm' i)
  have h2 := qSoft_analytic (q0 := (s0, m, 0)) hs0 (qNear_analytic (s0 := s0) hm hm' i)
  have h3 := qSoft_analytic (q0 := (s0, m, 0)) hs0 (qLower_analytic (s0 := s0) hm hm' i j k)
  have h4 := qSoft_analytic (q0 := (s0, m, 0)) hs0 (qFar_analytic (s0 := s0) hm hm' i j k)
  exact ((((h0.add h1).add (analyticAt_const.mul h2)).add h3).add h4)

/-- Joint analyticity of the gap-family energy in `(s, M, z)`. -/
lemma reducedEnergy_analytic_joint {s0 m : ℝ} (hs : s0 ≠ 0) (hm : 0 < m) (hm' : m < 1/4) :
    AnalyticAt ℝ (fun q : Q3 => reducedEnergy q.1 (q.2.1, q.2.2)) (s0, m, 0) := by
  have hM := qM_analytic (s0, m, 0)
  have h0 : AnalyticAt ℝ (fun q : Q3 => 3 * softExp q.1 q.2.1) (s0, m, 0) :=
    analyticAt_const.mul (qSoft_analytic (q0 := (s0, m, 0)) hs hM)
  let part (i j k : Fin 3) : Q3 → ℝ :=
    fun q => sector (softExp q.1) q.2.1 (q.2.2 i) (q.2.2 j) (q.2.2 k)
  have h01 := qSector_analytic (s0 := s0) hs hm hm' 0 1 2
  have h12 := qSector_analytic (s0 := s0) hs hm hm' 1 2 0
  have h20 := qSector_analytic (s0 := s0) hs hm hm' 2 0 1
  have he : (fun q : Q3 => reducedEnergy q.1 (q.2.1, q.2.2)) =
      (fun q : Q3 => 3 * softExp q.1 q.2.1) + part 0 1 2 + part 1 2 0 + part 2 0 1 := rfl
  rw [he]
  exact ((h0.add h01).add h12).add h20

/-- Parameter space `(s, M)` for the Taylor coefficients. -/
abbrev P2 := ℝ × ℝ

/-- The function `(s, M) ↦ reducedEnergy s (M, t • planePoint 2 (-1))` in `((s,M), t)`. -/
private def lineG (p : P2 × ℝ) : ℝ :=
  reducedEnergy p.1.1 (p.1.2, p.2 • planePoint 2 (-1))

private lemma lineG_analytic {s0 : ℝ} (hs : s0 ≠ 0) {m : ℝ} (hm : 0 < m) (hm' : m < 1/4) :
    AnalyticAt ℝ lineG ((s0, m), 0) := by
  have hred := reducedEnergy_analytic_joint (s0 := s0) (m := m) hs hm hm'
  let L : P2 × ℝ →L[ℝ] Q3 :=
    { toFun := fun p => (p.1.1, p.1.2, p.2 • planePoint 2 (-1))
      map_add' := by intro p q; simp [Prod.mk_add_mk, add_smul]
      map_smul' := by intro c p; simp [Prod.smul_mk, smul_smul] }
  have hL : AnalyticAt ℝ L ((s0, m), 0) := L.analyticAt _
  have hcomp := hred.comp_of_eq hL (by simp [L])
  have heq : (fun q : Q3 => reducedEnergy q.1 (q.2.1, q.2.2)) ∘ L = lineG := by
    funext p
    simp [lineG, L]
  rw [← heq]
  exact hcomp

/-- Iterated derivative in the gap direction `t ↦ (s,m) + t • ((0,0),(1))`. -/
private def lineDn : ℕ → (P2 × ℝ → ℝ)
  | 0 => lineG
  | n + 1 => fun p => fderiv ℝ (lineDn n) p ((0 : P2), (1 : ℝ))

private lemma lineDn_analytic (n : ℕ) {p : P2 × ℝ} (h : AnalyticAt ℝ lineG p) :
    AnalyticAt ℝ (lineDn n) p := by
  induction n generalizing p with
  | zero => simpa [lineDn] using h
  | succ n ih =>
    have h1 : AnalyticAt ℝ (fderiv ℝ (lineDn n)) p := (ih h).fderiv
    let ev : (P2 × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ ((0 : P2), (1 : ℝ))
    exact ev.analyticAt _ |>.comp h1

private lemma lineDn_succ_eq (n : ℕ) (p : P2 × ℝ) :
    lineDn (n + 1) p = fderiv ℝ (lineDn n) p ((0 : P2), (1 : ℝ)) := rfl

/-- The iterated derivative in the gap direction is the ordinary iterated
derivative of the slice `t ↦ lineG (p.1, t)`. -/
private lemma lineDn_eq_iterated (n : ℕ) {p : P2 × ℝ}
    (h : ∀ᶠ q in 𝓝 p, AnalyticAt ℝ lineG q) :
    lineDn n p = iteratedDeriv n (fun t : ℝ => lineG (p.1, t)) p.2 := by
  induction n generalizing p with
  | zero => simp [lineDn]
  | succ n ih =>
    let c : ℝ → P2 × ℝ := fun t => (p.1, t)
    have hc : HasDerivAt c ((0 : P2), (1 : ℝ)) p.2 := by
      dsimp [c]
      exact (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    have hc_t (t : ℝ) : HasDerivAt c ((0 : P2), (1 : ℝ)) t := by
      dsimp [c]
      exact (hasDerivAt_const t p.1).prodMk (hasDerivAt_id t)
    have hG_nhds : ∀ᶠ t in 𝓝 p.2, AnalyticAt ℝ lineG (p.1, t) := by
      have hcont : Continuous c := continuous_const.prodMk continuous_id
      exact hcont.continuousAt.eventually h
    have hDn_an : ∀ᶠ t in 𝓝 p.2, AnalyticAt ℝ (lineDn n) (p.1, t) :=
      hG_nhds.mono fun t ht => lineDn_analytic n ht
    have hev : (fun t : ℝ => lineDn n (p.1, t)) =ᶠ[𝓝 p.2]
        (fun t : ℝ => iteratedDeriv n (fun u : ℝ => lineG (p.1, u)) t) := by
      filter_upwards [hG_nhds] with t ht
      exact ih ht.eventually_analyticAt
    have hderivn : HasDerivAt (fun t : ℝ => lineDn n (p.1, t)) (lineDn (n + 1) p) p.2 := by
      have hdiff : DifferentiableAt ℝ (lineDn n) p := (lineDn_analytic n h.self_of_nhds).differentiableAt
      have := hdiff.hasFDerivAt.comp_hasDerivAt p.2 hc
      simpa [c, lineDn_succ_eq, Function.comp_def] using this
    have hderivn' : HasDerivAt (fun t : ℝ => iteratedDeriv n (fun u : ℝ => lineG (p.1, u)) t)
        (lineDn (n + 1) p) p.2 := hderivn.congr_of_eventuallyEq hev.symm
    rw [iteratedDeriv_succ]
    exact hderivn'.deriv.symm

/-- Joint analyticity of the Taylor coefficients `sevenCoef n` in `(s, M)`. -/
lemma sevenCoef_joint_analytic (n : ℕ) {s0 : ℝ} (hs : s0 ≠ 0) :
    AnalyticAt ℝ (fun q : P2 => sevenCoef n q.1 q.2) (s0, codeM) := by
  let p0 : P2 × ℝ := ((s0, codeM), 0)
  have hG : AnalyticAt ℝ lineG p0 := lineG_analytic hs codeM_pos codeM_quarter
  have hDn : AnalyticAt ℝ (lineDn n) p0 := lineDn_analytic n hG
  let L : P2 →L[ℝ] P2 × ℝ :=
    { toFun := fun q => (q, 0)
      map_add' := by intro p q; simp
      map_smul' := by intro c p; simp }
  have hcomp : AnalyticAt ℝ (fun q : P2 => lineDn n (q, 0)) (s0, codeM) := by
    have h := hDn.comp_of_eq (L.analyticAt (s0, codeM)) (by simp [L, p0])
    simpa [L, Function.comp_def] using h
  have hdiv : AnalyticAt ℝ (fun q : P2 => lineDn n (q, 0) / (n.factorial : ℝ)) (s0, codeM) := by
    have he : (fun q : P2 => lineDn n (q, 0) / (n.factorial : ℝ)) =
        fun q => (n.factorial : ℝ)⁻¹ * lineDn n (q, 0) := by
      funext q; simp [div_eq_mul_inv, mul_comm]
    rw [he]
    exact analyticAt_const.mul hcomp
  refine hdiv.congr ?_
  have h1 : ∀ᶠ q : P2 in 𝓝 (s0, codeM), q.1 ≠ 0 :=
    continuous_fst.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hs)
  have h2 : ∀ᶠ q : P2 in 𝓝 (s0, codeM), 0 < q.2 ∧ q.2 < 1/4 :=
    continuous_snd.continuousAt.preimage_mem_nhds (Ioo_mem_nhds codeM_pos codeM_quarter)
  filter_upwards [h1, h2] with q hq hq'
  have hs' : q.1 ≠ 0 := hq
  have hline : planeLine q.1 q.2 2 (-1) = fun t : ℝ => lineG (q, t) := by
    funext t
    rfl
  rw [← planeCoef_match n q.1 q.2]
  unfold planeCoef
  rw [hline]
  have hgd : ∀ᶠ x in 𝓝 ((q : P2), (0 : ℝ)), AnalyticAt ℝ lineG x :=
    (lineG_analytic (s0 := q.1) hs' hq'.1 hq'.2).eventually_analyticAt
  rw [← lineDn_eq_iterated n hgd]

/-- Joint differentiability of `sevenCoef n` at `(s0, codeM)`. -/
lemma sevenCoef_joint_hasFDerivAt (n : ℕ) {s0 : ℝ} (hs : s0 ≠ 0) :
    HasFDerivAt (fun q : P2 => sevenCoef n q.1 q.2)
      (fderiv ℝ (fun q : P2 => sevenCoef n q.1 q.2) (s0, codeM)) (s0, codeM) :=
  (sevenCoef_joint_analytic n hs).differentiableAt.hasFDerivAt

end Sphere.Proofs.M528Work
