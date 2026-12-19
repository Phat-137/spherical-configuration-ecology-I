import SphereWork.M528.M3Win.WindowCenterWeights
import SphereWork.M528.M3Win.WindowCenterContact
import SphereWork.M528.M2Final.CenterCriterion
import SphereWork.M528.M3Win.WindowGeometry
import SphereWork.M528.M3Win.WindowKKTData

/-!
# Uniform bounds for the centre contact weights on the critical window
-/

set_option maxHeartbeats 2000000

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set

namespace Sphere.Proofs.M528Work.M5CP

open Sphere Sphere.Tasks Sphere.Work.M529
open Sphere.Proofs.M529Work.Geo Sphere.Proofs.M529Work.M3
open Sphere.Proofs.M528Work.M3Win

/-- The active centre weight is either `wcA` (north-ring contacts) or `wcC`
(adjacent ring contacts). -/
lemma centerW_eq_wcA_or_wcC {s δ : ℝ} {i j : Fin 7} (hij : i < j)
    (hact : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 3) ∨ (i = 0 ∧ j = 5) ∨
      (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 6) ∨ (i = 2 ∧ j = 3) ∨
      (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 6)) :
    centerW s δ i j = wcA s δ ∨ centerW s δ i j = wcC s δ := by
  fin_cases i <;> fin_cases j <;>
    simp_all [centerW, wCenter, wcA, wcC, wcX, wcY, wcR, wcRR]

/-- Local uniform bounds around a fixed exponent `s0 ∈ [1,5]` at `δ = 0`. -/
private lemma wc_bounds_near_zero (hM521 : M521) {s0 : ℝ}
    (hs0 : s0 ∈ Set.Icc (1 : ℝ) 5) :
    ∃ η > 0, ∃ l > 0, ∃ u > 0,
      ∀ δ s : ℝ, |δ| < η → |s - s0| < η →
        l ≤ wcC s δ ∧ wcC s δ ≤ u ∧ l ≤ wcA s δ ∧ wcA s δ ≤ u := by
  classical
  have hs0pos : 0 < s0 := by linarith [hs0.1]
  obtain ⟨hC0pos, hA0pos⟩ := center_weights_pos_at_zero hM521 hs0pos
  -- continuity of both functions at `(0, s0)`
  have hCcont : ContinuousAt (fun p : ℝ × ℝ => wcC p.2 p.1) (0, s0) :=
    continuousAt_wcC s0
  have hAcont : ContinuousAt (fun p : ℝ × ℝ => wcA p.2 p.1) (0, s0) :=
    continuousAt_wcA s0
  obtain ⟨εC, hεCpos, hεC⟩ :=
    Metric.continuousAt_iff.mp hCcont (wcC s0 0 / 2) (by linarith)
  obtain ⟨εA, hεApos, hεA⟩ :=
    Metric.continuousAt_iff.mp hAcont (wcA s0 0 / 2) (by linarith)
  -- choose a small product ball; use the sum metric bound
  let η : ℝ := min (εC / 2) (min (εA / 2) 1)
  have hηpos : 0 < η := by
    dsimp [η]
    refine lt_min (by positivity) (lt_min (by positivity) zero_lt_one)
  let l : ℝ := min (wcC s0 0) (wcA s0 0) / 2
  let u : ℝ := 2 * max |wcC s0 0| |wcA s0 0| + 1
  have hlpos : 0 < l := by
    dsimp [l]
    have hmin : 0 < min (wcC s0 0) (wcA s0 0) := lt_min hC0pos hA0pos
    positivity
  have hupos : 0 < u := by
    dsimp [u]
    have h1 : 0 ≤ max |wcC s0 0| |wcA s0 0| :=
      le_trans (abs_nonneg _) (le_max_left _ _)
    linarith
  refine ⟨η, hηpos, l, hlpos, u, hupos, ?_⟩
  intro δ s hδ hs
  have hminηC : η ≤ εC / 2 := min_le_left _ _
  have hminηA : η ≤ εA / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδC : |δ| < εC := by linarith [hδ, hminηC, hεCpos]
  have hδA : |δ| < εA := by linarith [hδ, hminηA, hεApos]
  have hsC : |s - s0| < εC := by linarith [hs, hminηC, hεCpos]
  have hsA : |s - s0| < εA := by linarith [hs, hminηA, hεApos]
  have hprod_dist : dist (δ, s) (0, s0) < min εC εA := by
    rw [Prod.dist_eq]
    simp only [Real.dist_eq]
    rw [show (δ, s).1 - (0, s0).1 = δ by simp,
      show (δ, s).2 - (0, s0).2 = s - s0 by simp]
    exact max_lt (lt_min hδC hδA) (lt_min hsC hsA)
  have hdistC : dist (wcC s δ) (wcC s0 0) < wcC s0 0 / 2 := by
    have h := hεC (x := (δ, s)) (lt_of_lt_of_le hprod_dist (min_le_left _ _))
    simpa using h
  have hdistA : dist (wcA s δ) (wcA s0 0) < wcA s0 0 / 2 := by
    have h := hεA (x := (δ, s)) (lt_of_lt_of_le hprod_dist (min_le_right _ _))
    simpa using h
  have hCabs : |wcC s δ - wcC s0 0| < wcC s0 0 / 2 := by
    simpa [Real.dist_eq] using hdistC
  have hAabs : |wcA s δ - wcA s0 0| < wcA s0 0 / 2 := by
    simpa [Real.dist_eq] using hdistA
  have hlowC : wcC s δ > wcC s0 0 / 2 := by
    have h := (abs_lt.mp hCabs).1
    linarith
  have hlowA : wcA s δ > wcA s0 0 / 2 := by
    have h := (abs_lt.mp hAabs).1
    linarith
  constructor
  · dsimp [l]
    have hmin := min_le_left (wcC s0 0) (wcA s0 0)
    linarith
  constructor
  · dsimp [u]
    have hle := (abs_le.mp (le_of_lt hCabs)).2
    have hmax : |wcC s0 0| ≤ max |wcC s0 0| |wcA s0 0| := le_max_left _ _
    have hle' : wcC s0 0 ≤ |wcC s0 0| := le_abs_self _
    linarith
  constructor
  · dsimp [l]
    have hmin := min_le_right (wcC s0 0) (wcA s0 0)
    linarith
  · dsimp [u]
    have hle := (abs_le.mp (le_of_lt hAabs)).2
    have hmax : |wcA s0 0| ≤ max |wcC s0 0| |wcA s0 0| := le_max_right _ _
    have hle' : wcA s0 0 ≤ |wcA s0 0| := le_abs_self _
    linarith


/-- Membership in the nine centre contacts, written as a disjunction. -/
lemma S9f_disj {p : Fin 7 × Fin 7} (hp : p ∈ S9f) :
    (p.1 = 0 ∧ p.2 = 1) ∨ (p.1 = 0 ∧ p.2 = 3) ∨ (p.1 = 0 ∧ p.2 = 5) ∨
      (p.1 = 1 ∧ p.2 = 2) ∨ (p.1 = 1 ∧ p.2 = 6) ∨ (p.1 = 2 ∧ p.2 = 3) ∨
      (p.1 = 3 ∧ p.2 = 4) ∨ (p.1 = 4 ∧ p.2 = 5) ∨ (p.1 = 5 ∧ p.2 = 6) := by
  have hp' : p = (0, 1) ∨ p = (0, 3) ∨ p = (0, 5) ∨ p = (1, 2) ∨ p = (1, 6) ∨
      p = (2, 3) ∨ p = (3, 4) ∨ p = (4, 5) ∨ p = (5, 6) := by
    simpa [S9f, S9list] using hp
  rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- Uniform lower and upper bounds for `wcC` and `wcA` on the moving window. -/
lemma wcC_wcA_uniform_window (hM521 : M521) (hM523 : M523) (hM524 : M524) :
    ∃ δ0 > 0, ∃ lmin0 > 0, ∃ lmax0 > 0,
      ∀ δ, 0 < δ → δ < δ0 → ∀ ρ ∈ Set.Icc (sevenRho0 hM523 hM524 - 1)
        (sevenRho0 hM523 hM524 + 1),
        let s := sevenThreshold + ρ * δ
        lmin0 ≤ wcC s δ ∧ wcC s δ ≤ lmax0 ∧ lmin0 ≤ wcA s δ ∧ wcA s δ ≤ lmax0 := by
  classical
  let ρ0 := sevenRho0 hM523 hM524
  have hs7pos : 0 < sevenThreshold := by
    have hlow : (3.6015637 : ℝ) < sevenThreshold :=
      Sphere.Proofs.M529Work.M3.internal_M523.1
    linarith
  have hs7I : sevenThreshold ∈ Set.Icc (1 : ℝ) 5 := by
    constructor
    · have hlow : (3.6015637 : ℝ) < sevenThreshold :=
        Sphere.Proofs.M529Work.M3.internal_M523.1
      linarith
    · have := hM523.2.1
      linarith
  obtain ⟨η, hηpos, l, hlpos, u, hupos, hloc⟩ := wc_bounds_near_zero hM521 hs7I
  let Mρ : ℝ := max |ρ0 - 1| |ρ0 + 1| + 1
  have hMρpos : 0 < Mρ := by
    dsimp [Mρ]
    have h1 := le_max_left |ρ0 - 1| |ρ0 + 1|
    have h2 := abs_nonneg (ρ0 - 1)
    linarith
  let δ0 : ℝ := min (η / (Mρ + 1)) (min η (1 / 4 - codeM))
  have hδ0pos : 0 < δ0 := by
    dsimp [δ0]
    refine lt_min (div_pos hηpos (by linarith)) (lt_min hηpos ?_)
    linarith [Sphere.Proofs.M526Work.codeM_quarter]
  refine ⟨δ0, hδ0pos, l, hlpos, u, hupos, ?_⟩
  intro δ hδ hδlt ρ hρ
  have hδ1 : δ < η / (Mρ + 1) := lt_of_lt_of_le hδlt (min_le_left _ _)
  have hδ2 : δ < η := lt_of_lt_of_le hδlt ((min_le_right _ _).trans (min_le_left _ _))
  have hδ3 : δ < 1 / 4 - codeM :=
    lt_of_lt_of_le hδlt ((min_le_right _ _).trans (min_le_right _ _))
  have hρ' : ρ ∈ Set.Icc (ρ0 - 1) (ρ0 + 1) := by simpa [ρ0] using hρ
  have hρabs : |ρ| ≤ Mρ := by
    have h1 : |ρ0 - 1| ≤ max |ρ0 - 1| |ρ0 + 1| := le_max_left _ _
    have h2 : |ρ0 + 1| ≤ max |ρ0 - 1| |ρ0 + 1| := le_max_right _ _
    have hlo : ρ0 - 1 ≤ ρ := hρ'.1
    have hhi : ρ ≤ ρ0 + 1 := hρ'.2
    have hb1 : -(ρ0 - 1) ≤ |ρ0 - 1| := neg_le_abs _
    have hb2 : ρ0 + 1 ≤ |ρ0 + 1| := le_abs_self _
    rw [abs_le]
    dsimp [Mρ]
    constructor <;> linarith
  have hsdiff : |(sevenThreshold + ρ * δ) - sevenThreshold| < η := by
    have hrew : (sevenThreshold + ρ * δ) - sevenThreshold = ρ * δ := by ring
    rw [hrew, abs_mul, abs_of_pos hδ]
    have hprod : |ρ| * δ ≤ Mρ * δ := mul_le_mul_of_nonneg_right hρabs hδ.le
    have hlt : Mρ * δ < η := by
      have hden : 0 < Mρ + 1 := by linarith
      have h := (lt_div_iff₀ hden).mp hδ1
      nlinarith [hδ.le, abs_nonneg ρ]
    linarith
  have hδltη : |δ| < η := by simpa [abs_of_pos hδ] using hδ2
  exact hloc δ (sevenThreshold + ρ * δ) hδltη hsdiff

end Sphere.Proofs.M528Work.M5CP
