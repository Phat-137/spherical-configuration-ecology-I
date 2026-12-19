import SphereWork.M728.HermiteData
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace Sphere.Proofs.M728Work

noncomputable section

/-- Exact rational parameters for the nineteen low-order angular certificates. -/
def lowLambda (i : LowRow) : ℝ :=
  (![13500, 19440, 26460, 34560, 43740, 54000, 65340, 77760, 91260, 105840, 121500, 138240, 156060, 174960, 194940, 216000, 227833, 234721, 240810] : LowRow → ℝ) i / 10000

def lowMu (i : LowRow) : ℝ :=
  (![411, -646, -2191, -4202, -6344, -6812, -6942, -6821, -6526, -6115, -5633, -5114, -4584, -4062, -3560, -3088, -2876, -2759, -2635] : LowRow → ℝ) i / 10000

def lowNu (i : LowRow) : ℝ :=
  (![1838, 2332, 2881, 3563, 4355, 4776, 5266, 5882, 6664, 7643, 8836, 10255, 11903, 13782, 15890, 18220, 18690, 18228, 17688] : LowRow → ℝ) i / 10000

def lowFixed (i : LowRow) : ℝ :=
  (![5514, 8017, 10946, 14323, 18182, 22504, 27254, 32423, 38004, 43994, 50393, 57204, 64433, 72089, 80183, 88730, 93585, 96443, 98973] : LowRow → ℝ) i / 10000

theorem lowLambda_pos (i : LowRow) : 0 < lowLambda i := by
  fin_cases i <;> norm_num [lowLambda]

theorem lowFixed_far_bound (i : LowRow) : lowFixed i < lowLambda i * (21/50) := by
  fin_cases i <;> norm_num [lowLambda,lowFixed]

theorem lowFixed_far (i : LowRow) {t : ℝ} (ht : 21/50 ≤ t) :
    lowFixed i < residue i (Real.cos (Real.pi*t)) + lowLambda i*t := by
  have hr := residue_nonneg i (Real.neg_one_le_cos (Real.pi*t))
  have hh := mul_le_mul_of_nonneg_left ht (lowLambda_pos i).le
  linarith only [hr,hh,lowFixed_far_bound i]

end
end Sphere.Proofs.M728Work
