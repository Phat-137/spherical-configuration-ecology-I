import SphereTasks.Part7
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Raw coordinates and the normalizations that make the first two
M721 families cover their full real domains, including d → 0.
The proof uses d > 0 only to define genuine ratios of the input; the
first family's interval certificate does not divide by a lower bound on d. -/
noncomputable section
namespace Sphere.Proofs.M721Work

def radialGap (a b : ℝ) : ℝ := a-b
def radialD0 (a b : ℝ) : ℝ := (a^2+b^2-2/3)/(radialGap a b)^2
def radialU (a b u : ℝ) : ℝ := (u-b)/(radialGap a b)^2
def radialV (a b v : ℝ) : ℝ := (v-a)/(radialGap a b)^2

lemma radial_base_square {a b : ℝ} (h : b<a) :
    ((a+b)/2)^2 = (1:ℝ)/3 + (radialD0 a b - 1/2)*(radialGap a b)^2/2 := by
  have hd : (radialGap a b)^2 ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr h.ne')
  have he : radialD0 a b*(radialGap a b)^2=a^2+b^2-2/3 := by
    unfold radialD0
    exact div_mul_cancel₀ _ hd
  calc
    ((a+b)/2)^2 = (a^2+b^2)/2-(radialGap a b)^2/4 := by unfold radialGap; ring
    _ = (1:ℝ)/3+(radialD0 a b-1/2)*(radialGap a b)^2/2 := by
      nlinarith only [he]

lemma radii_from_normalized {a b : ℝ} (hb : 0<b) (h : b<a) :
    let d := radialGap a b
    let m := Real.sqrt ((1:ℝ)/3+(radialD0 a b-1/2)*d^2/2)
    a=m+d/2 ∧ b=m-d/2 := by
  dsimp only
  rw [←radial_base_square h,Real.sqrt_sq_eq_abs,abs_of_nonneg]
  · unfold radialGap
    constructor <;> ring
  · linarith only [hb,h]

lemma other_radii_from_normalized {a b u v : ℝ} (h : b<a) :
    u=b+radialU a b u*(radialGap a b)^2 ∧
      v=a+radialV a b v*(radialGap a b)^2 := by
  have hd : (radialGap a b)^2 ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr h.ne')
  unfold radialU radialV
  rw [div_mul_cancel₀ _ hd,div_mul_cancel₀ _ hd]
  constructor <;> ring

lemma other_square_band {a b u v : ℝ} (h : b<a) :
    (u^2+v^2-2/3)/(radialGap a b)^2 =
      radialD0 a b+radialU a b u*(u+b)+radialV a b v*(v+a) := by
  have hd : (radialGap a b)^2 ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr h.ne')
  unfold radialD0 radialU radialV
  field_simp [hd] <;> ring

lemma radial_abs_normalize {a b q C : ℝ} (h : b<a)
    (hC : |q| ≤ C*(radialGap a b)^2) :
    |q/(radialGap a b)^2| ≤ C := by
  have hd : 0<(radialGap a b)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h.ne')
  rw [abs_div,abs_of_pos hd]
  exact (div_le_iff₀ hd).mpr hC

def horizontalH (a b u v x y z : ℝ) : ℝ :=
  u*Real.cos x-v*Real.cos y+a-b*Real.cos z

lemma horizontal_correction (a b u v x y z : ℝ) :
    horizontalH a b u v x y z =
      (a-v+u-b)-u*(1-Real.cos x)+v*(1-Real.cos y)+b*(1-Real.cos z) := by
  unfold horizontalH
  ring

lemma normalized_horizontal_no_angles {a b u v : ℝ} (h : b<a) :
    a-v+u-b = (radialU a b u-radialV a b v)*(radialGap a b)^2 := by
  obtain ⟨hu,hv⟩ := other_radii_from_normalized (u:=u) (v:=v) h
  nlinarith only [hu,hv]

end Sphere.Proofs.M721Work
