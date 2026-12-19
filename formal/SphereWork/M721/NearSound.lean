import SphereWork.M721.NearHigherSound
import SphereWork.M721.NearQ1Sound
import SphereWork.M721.NearConstantForce
import SphereWork.M721.NearRealization
import SphereWork.M721.PrescribedForce
import SphereWork.M721.RegionRoots

/-! Full force certificate for the near region (`fourSmall`), uniting:
- `n = 0`: `near_compensation_exact` + `near_constant_force_ge_sq`
- `n = 1`: `NearQ1Sound.near_Q1_positive` (`NearQ1Ticks.all_near_Q1_integer_positive`)
- `n ≥ 2`: `NearHigherSound.near_higher_sound` (`TickForce.allNearHigherChecked`). -/
noncomputable section
namespace Sphere.Proofs.M721Work
open Sphere.Tasks

set_option maxHeartbeats 800000 in
theorem near_sound {ra rb ru rv x y z : ℝ}
    (hQ : Configuration (fourFixed ra rb ru rv x y z))
    (hreg : fourCriticalRegion ra rb ru rv x y z)
    (hN : fourSmall ra rb ru rv x y z)
    (hne : ¬ (x = 0 ∧ y = 0 ∧ z = 0)) :
    ∃ P N db : ℝ,
      let Q := fourFixed ra rb ru rv x y z
      let V := prescribedSpeed ra rb ru rv x y z P N db
      (∀ n, 0 ≤ edgePowerD Q V n) ∧ 0 < edgePowerD Q V 1 := by
  obtain ⟨i, hi_d, hi_d0⟩ := tiny_theorem_in_roots hN
  obtain ⟨D, _⟩ := near_comp_exists hreg hN hi_d hi_d0
  have ⟨hb0, hba, ha1, hu0, hu1, hv0, hv1, hx, hy, hz, _⟩ := hreg
  have ha0 : 0 < ra := hb0.trans hba
  have hb_sq : rb ^ 2 < 1 := by nlinarith only [hb0, hba, ha1]
  have hu_sq : ru ^ 2 < 1 := by nlinarith only [hu0, hu1]
  have hv_sq : rv ^ 2 < 1 := by nlinarith only [hv0, hv1]
  have hcx_pos := principal_cos_pos hx
  have hcy_pos := principal_cos_pos hy
  have hcz_pos := principal_cos_pos hz
  let X := Real.sin x / Real.cos x
  let Y := Real.sin y / Real.cos y
  let Z := Real.sin z / Real.cos z
  let W := Y - Z
  let D_ := X - Y
  let P := D.Pmat.eval X W D_
  let N := D.Nmat.eval X W D_
  let Bv := D.Bmat.eval X W D_
  have hQ1 : 0 < edgePowerD (fourFixed ra rb ru rv x y z)
      (prescribedSpeed ra rb ru rv x y z P N Bv) 1 :=
    near_Q1_positive hreg hN hi_d hi_d0 D hne
  refine ⟨P, N, Bv, ?_, hQ1⟩
  intro n
  cases n with
  | zero =>
    let p := ru * Real.cos x; let q := rv * Real.cos y; let r := rb * Real.cos z
    let k := (q + r - p) / r; let l := (q + r) / r
    let m := q * r / (q + r) + 15 / 100
    let H := horizontalH ra rb ru rv x y z
    have hBv_eq : Bv = -((X ^ 2 + W ^ 2 + D_ ^ 2) / 100) := by
      change D.Bmat.eval X W D_ = _
      rw [D.Bdef]; unfold Mat6.eval quad3; dsimp only; ring
    have hz0 := prescribed_force_zero ra rb ru rv x y z P N Bv ha0.ne' hx hy hz hb_sq hu_sq hv_sq
    dsimp only at hz0
    have hex := near_compensation_exact (p := p) (q := q) (r := r) (X := X) (W := W) (D := D_)
      (H := H) (φ := D.phiR) (db := Bv) (cz := Real.cos z) D.r_pos.ne' D.qr_pos.ne'
    dsimp only at hex
    have hP_eval : P = (p * (1 - p / (q + r)) - m * k ^ 2) * X ^ 2 + m * k * l * X * D_ +
        ((35 : ℝ) / 1000 * (X ^ 2 + W ^ 2) + (23 : ℝ) / 100 * D_ ^ 2) +
        max H 0 * D.phiR * (X ^ 2 + D_ ^ 2) := by
      change D.Pmat.eval X W D_ = _
      rw [D.Pdef]; unfold Mat6.eval quad3; dsimp only; ring
    have hN_eval : N = -(15 : ℝ) / 100 * W ^ 2 - m * l * W * D_ +
        ((35 : ℝ) / 1000 * (X ^ 2 + W ^ 2) + (23 : ℝ) / 100 * D_ ^ 2) +
        max (-H) 0 * D.phiR * (X ^ 2 + D_ ^ 2) - Bv * Real.cos z := by
      change D.Nmat.eval X W D_ = _
      rw [D.Ndef, hBv_eq]; unfold Mat6.eval quad3; dsimp only; ring
    have hdH_eq : P - N - Bv * Real.cos z - ru * Real.cos x * X ^ 2 + rv * Real.cos y * Y ^ 2 + rb * Real.cos z * Z ^ 2 =
        (p * X - q * (X - D_) - r * (X - D_ - W)) *
          ((2 * m * k / r - 2 * p / (q + r)) * X + (-m * l / r) * D_ +
            (m / r ^ 2 + 1 / (q + r)) * (p * X - q * (X - D_) - r * (X - D_ - W))) +
          H * D.phiR * (X ^ 2 + D_ ^ 2) := by
      rw [hP_eval, hN_eval, show X - D_ - W = X - W - D_ by ring,
        show Y = X - D_ by dsimp [D_]; ring, show Z = X - W - D_ by dsimp [W, D_]; ring]
      exact hex
    have hK_eq2 : ru * Real.sin x - rv * Real.sin y - rb * Real.sin z = p * X - q * (X - D_) - r * (X - D_ - W) := by
      have hx' : Real.sin x = Real.cos x * X := by dsimp [X]; rw [mul_comm, div_mul_cancel₀ _ hcx_pos.ne']
      have hy' : Real.sin y = Real.cos y * Y := by dsimp [Y]; rw [mul_comm, div_mul_cancel₀ _ hcy_pos.ne']
      have hz' : Real.sin z = Real.cos z * Z := by dsimp [Z]; rw [mul_comm, div_mul_cancel₀ _ hcz_pos.ne']
      rw [hx', hy', hz']; dsimp [p, q, r, W, D_]; ring
    have hQ0_eq : edgePowerD (fourFixed ra rb ru rv x y z) (prescribedSpeed ra rb ru rv x y z P N Bv) 0 / 2 =
        2 * (H * (P - N - Bv * Real.cos z - ru * Real.cos x * X ^ 2 + rv * Real.cos y * Y ^ 2 + rb * Real.cos z * Z ^ 2) +
          (p * X - q * (X - D_) - r * (X - D_ - W)) ^ 2) := by
      rw [hz0, ← hK_eq2]; dsimp [H, horizontalH]; ring
    have hge := near_constant_force_ge_sq D.phi_ge.1 D.phi_ge.2 hdH_eq hQ0_eq
    linarith only [sq_nonneg (p * X - q * (X - D_) - r * (X - D_ - W)), hge]
  | succ k =>
    cases k with
    | zero => exact hQ1.le
    | succ m => exact TickForce.near_higher_sound hQ hreg hN hi_d hi_d0 D (m + 2) (by omega)

end Sphere.Proofs.M721Work
