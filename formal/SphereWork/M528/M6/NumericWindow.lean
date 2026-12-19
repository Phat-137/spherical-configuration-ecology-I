import SphereWork.M528.M2CriticalWindow
import SphereWork.M528.M529reuse.Numeric.M523.Tree
import SphereWork.M528.M529reuse.Numeric.M517
import SphereWork.M528.M529reuse.Numeric.M524Proof
import SphereWork.M528.M526.Center
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Numeric bounds for the critical window

We prove that the critical quadratic coefficient `sevenK ± sevenAs` remains
positive on the window endpoints, using kernel-checked interval arithmetic.
-/

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set

namespace Sphere.Proofs.M528Work.M6

open Sphere Sphere.Tasks Sphere.Proofs.M526Work

lemma codeM_isRoot' : isCodeRoot codeM := Sphere.Proofs.M526Work.codeM_isRoot

lemma sevenAs_eq_exp_C2normDeriv (hM523 : M523) :
    sevenAs = Real.exp (codeM * sevenThreshold) *
      Sphere.Work.M523.C2normDeriv codeM sevenThreshold := by
  have hs7pos : 0 < sevenThreshold := sevenThreshold_pos hM523
  have hroot := codeM_isRoot'
  have hm0 : 0 < codeM := by linarith [hroot.1]
  have hm1 : codeM < 1 / 2 := by linarith [hroot.2.1]
  have heq : (fun s : ℝ => sevenCoef 2 s codeM) =ᶠ[𝓝 sevenThreshold]
      fun s => Real.exp (codeM * s) * Sphere.Work.M523.C2norm codeM s := by
    filter_upwards [isOpen_Ioi.mem_nhds (x := sevenThreshold)
      (show sevenThreshold ∈ Set.Ioi (0:ℝ) from hs7pos)] with s hs
    have hs0 : 0 < s := hs
    rw [(Sphere.Work.M523.sevenCoef_eq codeM hm0 hm1 hroot.2.2 s hs0.ne').1,
      Sphere.Work.M523.C2formula_eq_mul_C2norm]
    simp [Sphere.Work.M523.g0_0]
  have hdC := Sphere.Work.M523.hasDerivAt_C2norm codeM sevenThreshold
  have hd_exp : HasDerivAt (fun s : ℝ => Real.exp (codeM * s))
      (codeM * Real.exp (codeM * sevenThreshold)) sevenThreshold := by
    simpa [mul_comm] using ((hasDerivAt_id sevenThreshold).const_mul codeM).exp
  have hd_prod : HasDerivAt (fun s : ℝ => Real.exp (codeM * s) *
        Sphere.Work.M523.C2norm codeM s)
      (codeM * Real.exp (codeM * sevenThreshold) *
          Sphere.Work.M523.C2norm codeM sevenThreshold +
        Real.exp (codeM * sevenThreshold) *
          Sphere.Work.M523.C2normDeriv codeM sevenThreshold) sevenThreshold :=
    hd_exp.fun_mul hdC
  have hd_eq := hd_prod.congr_of_eventuallyEq heq
  have hC2zero : Sphere.Work.M523.C2norm codeM sevenThreshold = 0 := by
    have h := (Sphere.Work.M523.sevenCoef_eq codeM hm0 hm1 hroot.2.2
      sevenThreshold hs7pos.ne').1
    rw [sevenCoef_two_threshold_zero hM523,
      Sphere.Work.M523.C2formula_eq_mul_C2norm] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (Real.exp_ne_zero _)
  unfold sevenAs
  rw [hd_eq.deriv, hC2zero]
  ring

lemma exp_codeM_sevenThreshold_lt_three (hM523 : M523) :
    Real.exp (codeM * sevenThreshold) < 3 := by
  have hroot := codeM_isRoot'
  have hm : codeM < 0.2102 := by linarith [hroot.2.1]
  have hs : sevenThreshold < 3.602 := by linarith [hM523.2.1]
  have hs0 : 0 < sevenThreshold := sevenThreshold_pos hM523
  have hm0 : 0 < codeM := by linarith [hroot.1]
  have hprod : codeM * sevenThreshold < 1 := by nlinarith
  calc Real.exp (codeM * sevenThreshold) ≤ Real.exp 1 := Real.exp_le_exp.mpr hprod.le
    _ < 3 := Real.exp_one_lt_three

lemma sevenAs_lt_three (hM523 : M523) : sevenAs < 3 := by
  have hlo : (3.6015637 : ℝ) ≤ sevenThreshold := by linarith [hM523.1]
  have hhi : sevenThreshold ≤ 3.6015639 := by linarith [hM523.2.1]
  have hpos : 0 < Sphere.Work.M523.C2normDeriv codeM sevenThreshold :=
    Sphere.Work.M523.c2normDeriv_pos_on_win
      Sphere.Proofs.M529Work.Numeric.M517_proved hlo hhi
  have hle : Sphere.Work.M523.C2normDeriv codeM sevenThreshold ≤ 9 / 10 :=
    Sphere.Work.M523.c2normDeriv_le_nine_tenths
      Sphere.Proofs.M529Work.Numeric.M517_proved hlo hhi
  rw [sevenAs_eq_exp_C2normDeriv hM523]
  have hexp := exp_codeM_sevenThreshold_lt_three hM523
  have hexp0 : 0 ≤ Real.exp (codeM * sevenThreshold) := (Real.exp_pos _).le
  nlinarith

lemma sevenAs_pos' (hM523 : M523) : 0 < sevenAs := sevenAs_pos hM523

/-- Kernel interval arithmetic setup for `∂_M sevenCoef 2` at the threshold. -/
private def boxM' : Sphere.Work.M524.Reused.IV :=
  (Sphere.Work.M524.Reused.idivDn (21013831273060308 * Sphere.Work.M524.Reused.S_val)
      100000000000000000,
    Sphere.Work.M524.Reused.idivUp (21013831273060309 * Sphere.Work.M524.Reused.S_val)
      100000000000000000)

private def win' : Sphere.Work.M524.Reused.IV :=
  (Sphere.Work.M524.Reused.idivDn (36015637 * Sphere.Work.M524.Reused.S_val) 10000000,
    Sphere.Work.M524.Reused.idivUp (36015639 * Sphere.Work.M524.Reused.S_val) 10000000)

private lemma code_box' : Sphere.Work.M524.Reused.InIV boxM' codeM := by
  have h := codeM_isRoot'
  unfold isCodeRoot at h
  rw [show (0.21013831273060308 : ℝ) =
      ((21013831273060308 : ℤ) : ℝ) / ((100000000000000000 : ℕ) : ℝ) by norm_num,
    show (0.21013831273060309 : ℝ) =
      ((21013831273060309 : ℤ) : ℝ) / ((100000000000000000 : ℕ) : ℝ) by norm_num] at h
  exact Sphere.Work.M524.Reused.inIV_bounds
    (by decide : 0 < (100000000000000000 : ℕ)) h.1.le h.2.1.le

private lemma win_mem' (hM523 : M523) : Sphere.Work.M524.Reused.InIV win' sevenThreshold := by
  have ha := hM523.1.le
  have hb := hM523.2.1.le
  rw [show (3.6015637 : ℝ) = ((36015637 : ℤ) : ℝ) / ((10000000 : ℕ) : ℝ) by norm_num] at ha
  rw [show (3.6015639 : ℝ) = ((36015639 : ℤ) : ℝ) / ((10000000 : ℕ) : ℝ) by norm_num] at hb
  exact Sphere.Work.M524.Reused.inIV_bounds (by decide : 0 < (10000000 : ℕ)) ha hb

private lemma interval_rat_lt' {I : Sphere.Work.M524.Reused.IV} {x : ℝ} {p : ℤ} {q : ℕ}
    (h : Sphere.Work.M524.Reused.InIV I x) (hq : 0 < q)
    (hb : p * Sphere.Work.M524.Reused.S_val < (q : ℤ) * I.1) : (p : ℝ) / q < x := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hR : (p : ℝ) * (Sphere.Work.M524.Reused.S_nat : ℝ) < (q : ℝ) * (I.1 : ℝ) := by
    have hbR : (p : ℝ) * (Sphere.Work.M524.Reused.S_val : ℝ) < (q : ℝ) * (I.1 : ℝ) := by
      exact_mod_cast hb
    simpa [Sphere.Work.M524.Reused.S_val_eq] using hbR
  apply Sphere.Work.M524.lt_of_iv_lo h
  rw [show (Sphere.Work.M524.Reused.S_nat : ℝ) * ((p : ℝ) / q) =
      ((p : ℝ) * (Sphere.Work.M524.Reused.S_nat : ℝ)) / (q : ℝ) by ring]
  rw [div_lt_iff₀ hqR]
  nlinarith [hR]

private lemma interval_lt_rat' {I : Sphere.Work.M524.Reused.IV} {x : ℝ} {p : ℤ} {q : ℕ}
    (h : Sphere.Work.M524.Reused.InIV I x) (hq : 0 < q)
    (hb : (q : ℤ) * I.2 < p * Sphere.Work.M524.Reused.S_val) : x < (p : ℝ) / q := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hR : (q : ℝ) * (I.2 : ℝ) < (p : ℝ) * (Sphere.Work.M524.Reused.S_nat : ℝ) := by
    have hbR : (q : ℝ) * (I.2 : ℝ) < (p : ℝ) * (Sphere.Work.M524.Reused.S_val : ℝ) := by
      exact_mod_cast hb
    simpa [Sphere.Work.M524.Reused.S_val_eq] using hbR
  apply Sphere.Work.M524.lt_of_iv_hi h
  rw [show (Sphere.Work.M524.Reused.S_nat : ℝ) * ((p : ℝ) / q) =
      ((p : ℝ) * (Sphere.Work.M524.Reused.S_nat : ℝ)) / (q : ℝ) by ring]
  rw [lt_div_iff₀ hqR]
  nlinarith [hR]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
lemma sevenK_gt_134 (hM523 : M523) : (134 : ℝ) < sevenK := by
  have hs7pos : 0 < sevenThreshold := sevenThreshold_pos hM523
  have hs7ne : sevenThreshold ≠ 0 := hs7pos.ne'
  have hA := win_mem' hM523
  have hgood : Sphere.Work.M524.Expr.good Sphere.Work.M524.c2E boxM' win' = true := by
    decide +kernel
  obtain ⟨d, hd, -, hdiff⟩ := Sphere.Work.M524.Expr.sound
    (e := Sphere.Work.M524.c2E) (M := boxM') (S := win')
    (m := codeM) (s := sevenThreshold) code_box' hA hgood
  have hderiv_eq : deriv (fun x : ℝ => Sphere.Work.M524.Expr.eval
        Sphere.Work.M524.c2E x sevenThreshold) codeM = d := hd.deriv
  have hK_eq : sevenK = d := by
    unfold sevenK
    have hroot := codeM_isRoot'
    have hev : (fun m : ℝ => sevenCoef 2 sevenThreshold m) =ᶠ[𝓝 codeM]
        fun m => Sphere.Work.M524.Expr.eval Sphere.Work.M524.c2E m sevenThreshold := by
      filter_upwards [Ioo_mem_nhds (a := (0:ℝ)) (b := (1:ℝ))
        (by linarith [hroot.1]) (by linarith [hroot.2.1])] with m hm
      rw [Sphere.Work.M524.c2E_eq]
      exact Sphere.Work.M524.second_coeff_generic m sevenThreshold hm.1 hm.2 hs7ne
    have hd' := hd.congr_of_eventuallyEq hev
    simpa [sevenK] using hd'.deriv
  rw [hK_eq]
  have hlo := interval_rat_lt' (p := 134) (q := 1) hdiff (by decide)
    (by decide +kernel : (134 : ℤ) * Sphere.Work.M524.Reused.S_val <
      (1 : ℤ) * (Sphere.Work.M524.Expr.diff Sphere.Work.M524.c2E
        boxM' win').1)
  simpa using hlo

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
lemma sevenXi_lt_46 (hM523 : M523) : sevenXi sevenThreshold < 46 := by
  have hxi := (Sphere.Work.M524.threshold_bound hM523).2
  have hxi_pos := sevenXi_pos hM523 (Sphere.Proofs.M529Work.Numeric.M524_proved)
  have hroot := codeM_isRoot'
  have hs7pos : 0 < sevenThreshold := sevenThreshold_pos hM523
  have hs7lt : sevenThreshold < 3.602 := by linarith [hM523.2.1]
  have hm_lt : codeM < 0.2102 := by linarith [hroot.2.1]
  have hm_pos : 0 < codeM := by linarith [hroot.1]
  have hprod : codeM * sevenThreshold < 1 := by nlinarith
  have hexp_lt : Real.exp (codeM * sevenThreshold) < 3 :=
    exp_codeM_sevenThreshold_lt_three hM523
  have hexp_pos : 0 < Real.exp (codeM * sevenThreshold) := Real.exp_pos _
  have he_inv : (1 / 3 : ℝ) < Real.exp (-(codeM * sevenThreshold)) := by
    rw [Real.exp_neg]
    rw [show (1 / 3 : ℝ) = (3 : ℝ)⁻¹ by norm_num]
    exact (inv_lt_inv₀ (by norm_num) hexp_pos).mpr hexp_lt
  have hprod_xi : (1 / 3) * sevenXi sevenThreshold ≤
      Real.exp (-codeM * sevenThreshold) * sevenXi sevenThreshold := by
    have := mul_le_mul_of_nonneg_right he_inv.le hxi_pos.le
    simpa [mul_comm, mul_left_comm, mul_assoc] using this
  have hrew : Real.exp (-codeM * sevenThreshold) = Real.exp (-(codeM * sevenThreshold)) := by
    rw [neg_mul]
  rw [hrew] at hxi
  nlinarith

lemma two_sevenAs_lt_LB0 (hM523 : M523) (hM524 : M524) :
    2 * sevenAs < sevenL * sevenCoef 3 sevenThreshold codeM := by
  have hK := sevenK_gt_134 hM523
  have hXi := sevenXi_lt_46 hM523
  have hAs := sevenAs_lt_three hM523
  have hspec := sevenRho0_spec hM523 hM524
  have hXi_eq : sevenXi sevenThreshold =
      sevenK - sevenL * sevenCoef 3 sevenThreshold codeM := rfl
  linarith

lemma center_window_hpos (hM523 : M523) (hM524 : M524) :
    0 < sevenK + (sevenRho0 hM523 hM524 - 1) * sevenAs := by
  have hspec := sevenRho0_spec hM523 hM524
  have hXi_eq : sevenXi sevenThreshold =
      sevenK - sevenL * sevenCoef 3 sevenThreshold codeM := rfl
  have h2 := two_sevenAs_lt_LB0 hM523 hM524
  have hAs := sevenAs_pos hM523
  nlinarith

lemma vertex_plus_window_hU2 (hM523 : M523) (hM524 : M524) :
    2 * (sevenK + (sevenRho0 hM523 hM524 + 1) * sevenAs) <
      3 * sevenL * sevenCoef 3 sevenThreshold codeM := by
  have hspec := sevenRho0_spec hM523 hM524
  have hXi_eq : sevenXi sevenThreshold =
      sevenK - sevenL * sevenCoef 3 sevenThreshold codeM := rfl
  have h2 := two_sevenAs_lt_LB0 hM523 hM524
  have hAs := sevenAs_pos hM523
  nlinarith

end Sphere.Proofs.M528Work.M6
