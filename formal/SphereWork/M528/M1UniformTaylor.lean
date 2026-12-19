import SphereWork.M528.M2Analytic
import SphereWork.M528.M526.TaylorCoeffs

noncomputable section
set_option maxHeartbeats 800000
open scoped Topology BigOperators
namespace Sphere.Proofs.M528Work

open Sphere Sphere.Tasks Sphere.Proofs.M526Work Filter

/-- Uniform fourth-order Taylor expansion of the gap-family energy around any
nonsingular parameter point `(s0, m0)`. -/
lemma trueEnergyTaylor_joint_at {s0 m0 : ℝ} (hs0 : s0 ≠ 0) (hm0 : 0 < m0)
    (hm0' : m0 < 1 / 4) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ s m z,
      |s - s0| < r → |m - m0| < r → ‖z‖ < r →
      0 < m → m < 1 / 4 → (∑ i, z i) = 0 →
      |Energy (dot (softExp s)) (gapPoints m z) - Energy (dot (softExp s)) (center m) -
        sevenCoef 2 s m / 6 * gapSquare z - sevenCoef 3 s m / 2 * gapProduct z|
        ≤ C * ‖z‖ ^ 4 / 24 := by
  let F : Q3 → ℝ := fun q => reducedEnergy q.1 (q.2.1, q.2.2)
  have hana : AnalyticAt ℝ F (s0, m0, (0 : Vec 3)) := reducedEnergy_analytic_joint hs0 hm0 hm0'
  obtain ⟨r, C, hr, hC, hT⟩ := localAnalyticTaylor4 hana
  refine ⟨r, C, hr, hC, ?_⟩
  intro s m z hs hm hz hmpos hmq hsum
  let p : Q3 := (s, m, 0)
  let v : Q3 := (0, (0, z))
  have hp : ‖p - (s0, m0, (0 : Vec 3))‖ < r := by
    change max ‖s - s0‖ ‖(m, (0 : Vec 3)) - (m0, (0 : Vec 3))‖ < r
    rw [max_lt_iff]
    constructor
    · rw [Real.norm_eq_abs]; exact hs
    · change max ‖m - m0‖ ‖(0 : Vec 3) - (0 : Vec 3)‖ < r
      rw [max_lt_iff]
      exact ⟨by rw [Real.norm_eq_abs]; exact hm, by simpa using hr⟩
  have hv : ‖v‖ < r := by
    change max ‖(0 : ℝ)‖ ‖((0 : ℝ), z)‖ < r
    rw [max_lt_iff]
    constructor
    · simpa using hr
    · change max ‖(0 : ℝ)‖ ‖z‖ < r
      rw [max_lt_iff]
      exact ⟨hr, hz⟩
  have htail := hT p v hp hv
  change |(fun t : ℝ => F (p + t • v)) 1 -
    ((fun t : ℝ => F (p + t • v)) 0 +
      iteratedDeriv 1 (fun t : ℝ => F (p + t • v)) 0 +
      iteratedDeriv 2 (fun t : ℝ => F (p + t • v)) 0 / 2 +
      iteratedDeriv 3 (fun t : ℝ => F (p + t • v)) 0 / 6)| ≤
      C * ‖v‖ ^ 4 / 24 at htail
  let x := z 0
  let y := z 1
  have hzpt : planePoint x y = z := planePoint_of_sum z hsum
  have hfun : (fun t : ℝ => F (p + t • v)) = planeLine s m x y := by
    funext t
    simp [F, planeLine, p, v, hzpt, zero_add]
  rw [hfun] at htail
  have h0 : planeLine s m x y 0 = Energy (dot (softExp s)) (center m) := by
    rw [center_eq_gap_zero, planeLine, zero_smul]
    exact (gapEnergy_reduced (softExp s) m (0 : Vec 3) (by simp)).symm
  have h1 : planeLine s m x y 1 = Energy (dot (softExp s)) (gapPoints m z) := by
    rw [planeLine, one_smul, hzpt]
    exact (gapEnergy_reduced (softExp s) m z hsum).symm
  have hQ : gapSquare z = x ^ 2 + y ^ 2 + (-x - y) ^ 2 := by
    rw [← hzpt, gapSquare, Fin.sum_univ_three]
    rfl
  have hP : gapProduct z = x * y * (-x - y) := by
    rw [← hzpt, gapProduct, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp [planePoint]
    ring
  have hc1 := planeCoef_one s hmpos hmq x y
  have hc2 := planeCoef_two s hmpos hmq x y
  have hc3 := planeCoef_three s hmpos hmq x y
  have hfac2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
  have hfac3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
  have d1 : iteratedDeriv 1 (planeLine s m x y) 0 = 0 := by
    simpa only [planeCoef, Nat.factorial_one, Nat.cast_one, div_one] using hc1
  have d2 : iteratedDeriv 2 (planeLine s m x y) 0 / 2 =
      sevenCoef 2 s m / 6 * gapSquare z := by
    simpa only [planeCoef, hfac2, ← hQ] using hc2
  have d3 : iteratedDeriv 3 (planeLine s m x y) 0 / 6 =
      sevenCoef 3 s m / 2 * gapProduct z := by
    simpa only [planeCoef, hfac3, ← hP] using hc3
  rw [h1, h0, d1, d2, d3, add_zero] at htail
  have hvnorm : ‖v‖ = ‖z‖ := by
    simp [v]
  rw [hvnorm] at htail
  have he :
      Energy (dot (softExp s)) (gapPoints m z) -
          (Energy (dot (softExp s)) (center m) +
            sevenCoef 2 s m / 6 * gapSquare z +
            sevenCoef 3 s m / 2 * gapProduct z) =
      Energy (dot (softExp s)) (gapPoints m z) -
        Energy (dot (softExp s)) (center m) -
        sevenCoef 2 s m / 6 * gapSquare z -
        sevenCoef 3 s m / 2 * gapProduct z := by ring
  rw [he] at htail
  exact htail

/-- The specialization at `(sevenThreshold, codeM)`, assuming the threshold is
nonzero (as follows from `M523`). -/
lemma trueEnergyTaylor_joint (hs : sevenThreshold ≠ 0) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ s m z,
      |s - sevenThreshold| < r → |m - codeM| < r → ‖z‖ < r →
      0 < m → m < 1 / 4 → (∑ i, z i) = 0 →
      |Energy (dot (softExp s)) (gapPoints m z) - Energy (dot (softExp s)) (center m) -
        sevenCoef 2 s m / 6 * gapSquare z - sevenCoef 3 s m / 2 * gapProduct z|
        ≤ C * ‖z‖ ^ 4 / 24 :=
  trueEnergyTaylor_joint_at hs codeM_pos codeM_quarter

end Sphere.Proofs.M528Work
