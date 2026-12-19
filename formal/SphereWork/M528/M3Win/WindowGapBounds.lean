import SphereWork.M528.M3Win.WindowCenterContact

/-!
# Uniform bounds for the gap derivative near the centre

Joint `C^2` smoothness of `(M, z) ↦ gapPoints M z` on `0 < M < 1/4`
yields a uniform operator norm bound for `gapDeriv M` on a compact
`M`-interval.
-/

set_option maxHeartbeats 1200000

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set

namespace Sphere.Proofs.M528Work.M3Win

open Sphere Sphere.Tasks Sphere.Work.M529
open Sphere.Proofs.M529Work.Geo Sphere.Proofs.M529Work.M3

private lemma contDiffAt_polar_gap_gen {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {f g : α → ℝ} {x : α}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (hpos : 0 < 1 - f x ^ 2) :
    ContDiffAt ℝ 2 (fun p : α => polar (f p) (g p)) x := by
  rw [contDiffAt_piLp]
  intro k
  have hsqrt : ContDiffAt ℝ 2 (fun p : α => Real.sqrt (1 - f p ^ 2)) x := by
    apply ContDiffAt.sqrt (n := 2)
    · exact contDiffAt_const.sub (hf.pow 2)
    · simpa using hpos.ne'
  fin_cases k <;> simp [polar, xyz]
  · exact hsqrt.mul (hg.cos)
  · exact hsqrt.mul (hg.sin)
  · exact hf

private lemma contDiffAt_gapDepth_joint (m : ℝ) (hm0 : 0 < m) (hm1 : m < 1 / 4) (a : Fin 3) :
    ContDiffAt ℝ 2 (fun p : ℝ × Vec 3 => gapDepth p.1 (2 * Real.pi / 3 + p.2 a))
      (m, 0) := by
  simp only [gapDepth]
  let f : ℝ × Vec 3 → ℝ := fun p =>
    (1 - p.1 ^ 2) * Real.cos ((2 * Real.pi / 3 + p.2 a) / 2) ^ 2
  change ContDiffAt ℝ 2 (fun p => (f p - p.1 ^ 2) / (f p + p.1 ^ 2)) (m, 0)
  have hf : ContDiffAt ℝ 2 f (m, 0) := by dsimp [f]; fun_prop
  have hnum : ContDiffAt ℝ 2 (fun p => f p - p.1 ^ 2) (m, 0) :=
    hf.sub (by fun_prop)
  have hden : ContDiffAt ℝ 2 (fun p => f p + p.1 ^ 2) (m, 0) :=
    hf.add (by fun_prop)
  have hf0 : f (m, 0) = (1 - m ^ 2) * (1 / 4) := by
    dsimp [f]
    have hc : Real.cos (2 * Real.pi / 3 / 2) = 1 / 2 := by
      rw [show 2 * Real.pi / 3 / 2 = Real.pi / 3 by ring, Real.cos_pi_div_three]
    simp only [Pi.zero_apply, add_zero]
    rw [hc]
    ring
  have hden0 : f (m, 0) + m ^ 2 ≠ 0 := by
    rw [hf0]
    nlinarith [sq_nonneg m]
  exact ContDiffAt.div hnum hden hden0

lemma contDiffAt_gapPoints_joint (m : ℝ) (hm0 : 0 < m) (hm1 : m < 1 / 4) :
    ContDiffAt ℝ 2 (fun p : ℝ × Vec 3 => gapPoints p.1 p.2) (m, 0) := by
  rw [contDiffAt_pi]
  intro i
  rw [contDiffAt_piLp]
  intro k
  have hdepth0 : 0 < 1 - (-gapDepth m (2 * Real.pi / 3 + (0 : Vec 3) 0)) ^ 2 := by
    have hd0 : 0 < gapDepth m (2 * Real.pi / 3) := by
      simpa [Sphere.Proofs.M529Work.Geo526.depth] using
        Sphere.Proofs.M529Work.Geo526.depth_pos (m := m) hm0 hm1
    have hd1 : gapDepth m (2 * Real.pi / 3) < 1 := by
      simpa [Sphere.Proofs.M529Work.Geo526.depth] using
        Sphere.Proofs.M529Work.Geo526.depth_lt_one (m := m) hm0
    simp only [Pi.zero_apply, add_zero, neg_sq]
    nlinarith
  have hposM : 0 < 1 - m ^ 2 := by nlinarith
  fin_cases i
  · change ContDiffAt ℝ 2 (fun p : ℝ × Vec 3 => xyz 0 0 1 k) (m, 0)
    fin_cases k <;> simp [xyz] <;> fun_prop
  · change ContDiffAt ℝ 2 (fun p : ℝ × Vec 3 => polar p.1 0 k) (m, 0)
    have h := contDiffAt_polar_gap_gen
      (x := (m, 0)) (f := fun p : ℝ × Vec 3 => p.1) (g := fun _ : ℝ × Vec 3 => (0 : ℝ))
      (by fun_prop) contDiffAt_const (by simpa using hposM)
    exact ((contDiffAt_piLp (p := 2)).mp h) k
  · change ContDiffAt ℝ 2 (fun p : ℝ × Vec 3 =>
      polar (-gapDepth p.1 (2 * Real.pi / 3 + p.2 0)) ((2 * Real.pi / 3 + p.2 0) / 2) k)
      (m, 0)
    have h := contDiffAt_polar_gap_gen
      (x := (m, 0)) (f := fun p : ℝ × Vec 3 => -gapDepth p.1 (2 * Real.pi / 3 + p.2 0))
      (g := fun p : ℝ × Vec 3 => (2 * Real.pi / 3 + p.2 0) / 2)
      ((contDiffAt_gapDepth_joint m hm0 hm1 0).neg) (by fun_prop) hdepth0
    exact ((contDiffAt_piLp (p := 2)).mp h) k
  · change ContDiffAt ℝ 2 (fun p : ℝ × Vec 3 =>
      polar p.1 (2 * Real.pi / 3 + p.2 0) k) (m, 0)
    have h := contDiffAt_polar_gap_gen
      (x := (m, 0)) (f := fun p : ℝ × Vec 3 => p.1)
      (g := fun p : ℝ × Vec 3 => 2 * Real.pi / 3 + p.2 0)
      (by fun_prop) (by fun_prop) (by simpa using hposM)
    exact ((contDiffAt_piLp (p := 2)).mp h) k
  · change ContDiffAt ℝ 2 (fun p : ℝ × Vec 3 =>
      polar (-gapDepth p.1 (2 * Real.pi / 3 + p.2 1))
        ((2 * Real.pi / 3 + p.2 0) + (2 * Real.pi / 3 + p.2 1) / 2) k) (m, 0)
    have h := contDiffAt_polar_gap_gen
      (x := (m, 0)) (f := fun p : ℝ × Vec 3 => -gapDepth p.1 (2 * Real.pi / 3 + p.2 1))
      (g := fun p : ℝ × Vec 3 =>
        (2 * Real.pi / 3 + p.2 0) + (2 * Real.pi / 3 + p.2 1) / 2)
      ((contDiffAt_gapDepth_joint m hm0 hm1 1).neg) (by fun_prop) hdepth0
    exact ((contDiffAt_piLp (p := 2)).mp h) k
  · change ContDiffAt ℝ 2 (fun p : ℝ × Vec 3 =>
      polar p.1 ((2 * Real.pi / 3 + p.2 0) + (2 * Real.pi / 3 + p.2 1)) k) (m, 0)
    have h := contDiffAt_polar_gap_gen
      (x := (m, 0)) (f := fun p : ℝ × Vec 3 => p.1)
      (g := fun p : ℝ × Vec 3 => (2 * Real.pi / 3 + p.2 0) + (2 * Real.pi / 3 + p.2 1))
      (by fun_prop) (by fun_prop) (by simpa using hposM)
    exact ((contDiffAt_piLp (p := 2)).mp h) k
  · change ContDiffAt ℝ 2 (fun p : ℝ × Vec 3 =>
      polar (-gapDepth p.1 (2 * Real.pi / 3 + p.2 2))
        ((2 * Real.pi / 3 + p.2 0) + (2 * Real.pi / 3 + p.2 1) +
          (2 * Real.pi / 3 + p.2 2) / 2) k) (m, 0)
    have h := contDiffAt_polar_gap_gen
      (x := (m, 0)) (f := fun p : ℝ × Vec 3 => -gapDepth p.1 (2 * Real.pi / 3 + p.2 2))
      (g := fun p : ℝ × Vec 3 =>
        (2 * Real.pi / 3 + p.2 0) + (2 * Real.pi / 3 + p.2 1) +
          (2 * Real.pi / 3 + p.2 2) / 2)
      ((contDiffAt_gapDepth_joint m hm0 hm1 2).neg) (by fun_prop) hdepth0
    exact ((contDiffAt_piLp (p := 2)).mp h) k

/-- Continuity of `M ↦ fderiv (gapPoints M) 0` on `(0, 1/4)`. -/
lemma continuousAt_gapDerivMap (m : ℝ) (hm0 : 0 < m) (hm1 : m < 1 / 4) :
    ContinuousAt (fun M : ℝ => fderiv ℝ (fun z : Vec 3 => gapPoints M z) 0) m := by
  have hF : ContDiffAt ℝ 2 (fun q : ℝ × Vec 3 => gapPoints q.1 q.2) (m, 0) :=
    contDiffAt_gapPoints_joint m hm0 hm1
  have h1 := ContDiffAt.fderiv (𝕜 := ℝ)
    (f := fun (M : ℝ) (z : Vec 3) => gapPoints M z)
    (g := fun _ : ℝ => (0 : Vec 3)) hF (by fun_prop) (m := 0) (by norm_num)
  simpa [Function.comp_def] using h1.continuousAt

/-- Uniform operator bound for `gapDeriv M` on a compact right neighbourhood of `codeM`. -/
theorem gapDeriv_norm_bound :
    ∃ C > 0, ∃ ε > 0, ∀ M : ℝ, codeM ≤ M → M ≤ codeM + ε → ∀ z : Vec 3,
      ‖gapDeriv M z‖ ≤ C * ‖z‖ := by
  have hlt : codeM < 1 / 4 := codeM_quarter_local
  let ε : ℝ := (1 / 4 - codeM) / 2
  have hεpos : 0 < ε := by dsimp [ε]; linarith
  have hmem : ∀ M ∈ Set.Icc codeM (codeM + ε), 0 < M ∧ M < 1 / 4 := by
    intro M hM
    constructor
    · exact lt_of_lt_of_le codeM_pos_local hM.1
    · have := hM.2
      dsimp [ε] at this
      linarith
  -- continuity of the operator norm on the compact interval
  let g : ℝ → ℝ := fun M => ‖fderiv ℝ (fun z : Vec 3 => gapPoints M z) 0‖
  have hgcont : ContinuousOn g (Set.Icc codeM (codeM + ε)) := by
    intro M hM
    obtain ⟨hM0, hM1⟩ := hmem M hM
    have hc := continuousAt_gapDerivMap M hM0 hM1
    exact (continuous_norm.continuousAt.comp hc).continuousWithinAt
  obtain ⟨C, hCbound⟩ := isCompact_Icc.exists_bound_of_continuousOn hgcont
  -- `C ≥ 0`; strengthen to positive
  let C' : ℝ := C + 1
  have hC'pos : 0 < C' := by
    have hCnonneg : 0 ≤ C := by
      have hmem0 : codeM ∈ Set.Icc codeM (codeM + ε) := ⟨le_rfl, by linarith⟩
      have hb0 := hCbound codeM hmem0
      have hb0' : |g codeM| ≤ C := by simpa [Real.norm_eq_abs] using hb0
      exact le_trans (abs_nonneg (g codeM)) hb0'
    dsimp [C']; linarith
  refine ⟨C', hC'pos, ε, hεpos, ?_⟩
  intro M hMle hMle' z
  have hMmem : M ∈ Set.Icc codeM (codeM + ε) := ⟨hMle, hMle'⟩
  have hb := hCbound M hMmem
  have hb' : ‖fderiv ℝ (fun z : Vec 3 => gapPoints M z) 0‖ ≤ C' := by
    have hb1 : |g M| ≤ C := by simpa [Real.norm_eq_abs] using hb
    have hb2 : g M ≤ C := le_trans (le_abs_self (g M)) hb1
    dsimp [g] at hb2
    dsimp [C']; linarith
  have hlin : gapDeriv M z = (fderiv ℝ (fun z : Vec 3 => gapPoints M z) 0) z := rfl
  rw [hlin]
  calc ‖(fderiv ℝ (fun z : Vec 3 => gapPoints M z) 0) z‖
      ≤ ‖fderiv ℝ (fun z : Vec 3 => gapPoints M z) 0‖ * ‖z‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ C' * ‖z‖ := mul_le_mul_of_nonneg_right hb' (norm_nonneg z)

end Sphere.Proofs.M528Work.M3Win
