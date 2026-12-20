import SphereWork.M712.Tight
import SphereWork.M712.Line
import SphereWork.M712.Grid
namespace Sphere.M712Bridge.Fx
open Sphere.Tasks Real

def foldCos (l u : ℤ) : R :=
  (if u ≤ S then (cp u).1 else if S ≤ l then (cp (2*S-l)).1 else -S,
    (cp (min l (2*S-u))).2)

def circ (a : R) : R :=
  let r := absR a
  if r.2 ≤ 2*S then foldCos r.1 r.2 else (-S,S)
def sinc (a : R) := circ (sub (point 549755813888) a)

theorem fold_ok {x : ℝ} {l u : ℤ} (hl : 0 ≤ l) (hu : u ≤ 2*S)
    (h : Fits (l,u) |x|) : Fits (foldCos l u) (cos (π*x)) := by
  have hle : l ≤ u := by exact_mod_cast h.1.trans h.2
  have lo : (l:ℝ)/unit ≤ |x| := (div_le_iff₀ pos).mpr (by rw [mul_comm]; exact h.1)
  have up : |x| ≤ (u:ℝ)/unit := (le_div_iff₀ pos).mpr (by rw [mul_comm]; exact h.2)
  have hu' : (u:ℝ)/unit ≤ 2 := (div_le_iff₀ pos).mpr (by unfold unit; exact_mod_cast hu)
  obtain ⟨a,b⟩ := Cosine.co (div_nonneg (by exact_mod_cast hl) pos.le) hu' ⟨lo,up⟩
  have eq (v : ℤ) : ((↑(2*S-v)):ℝ)/unit = 2-v/unit := by
    norm_num [S,unit]; ring
  unfold foldCos Fits
  dsimp only
  constructor
  · have f : ((u:ℝ)/unit ≤ 1) ↔ u ≤ S := by rw [div_le_one pos]; unfold unit; norm_cast
    have g : (1 ≤ (l:ℝ)/unit) ↔ S ≤ l := by rw [one_le_div pos]; unfold unit; norm_cast
    simp only [f,g] at a
    split
    next y =>
      rw [if_pos y] at a
      exact (cp_ok (hl.trans hle) y).1.trans (mul_le_mul_of_nonneg_left a pos.le)
    next y =>
      rw [if_neg y] at a
      split
      next z =>
        rw [if_pos z,← eq] at a
        exact (cp_ok (i:=2*S-l) (by omega) (by omega)).1.trans (mul_le_mul_of_nonneg_left a pos.le)
      next z =>
        rw [if_neg z] at a
        exact le_trans (by norm_num [S,unit]) (mul_le_mul_of_nonneg_left a pos.le)
  · have m : ((↑(min l (2*S-u))):ℝ)/unit = min (l/unit) (2-u/unit) := by
      rw [Int.cast_min,← min_div_div_right pos.le,eq]
    rw [← m] at b
    exact (mul_le_mul_of_nonneg_left b pos.le).trans (cp_ok (i:=min l (2*S-u)) (by omega) (by omega)).2

theorem circ_ok {I : R} {x : ℝ} (h : Fits I x) : Fits (circ I) (cos (π*x)) := by
  unfold circ; dsimp only; split
  next y => exact fold_ok (le_max_left _ _) y (abs_ok h)
  next =>
    have e : (-(1:ℝ)) ≤ cos (π*x) ∧ cos (π*x) ≤ 1 := abs_le.mp (abs_cos_le_one _)
    exact ⟨le_trans (by norm_num [unit,S]) (mul_le_mul_of_nonneg_left e.1 pos.le),
      le_trans (mul_le_mul_of_nonneg_left e.2 pos.le) (by norm_num [unit,S])⟩

theorem sinc_ok {I : R} {x : ℝ} (h : Fits I x) : Fits (sinc I) (sin (π*x)) := by
  rw [Cosine.si]
  exact circ_ok ((show Fits (point 549755813888) (1/2) by norm_num [Fits,point,unit]).sub h)

end Sphere.M712Bridge.Fx
