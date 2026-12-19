import SphereWork.M617.SymGroup
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
The five vertical first variations are distinct.  Modulo π, two angles
would give the same sine only if their difference were a multiple of 2π
or their sum were an odd multiple of π.  The denominator five excludes
the second alternative.
-/

noncomputable section
namespace Sphere.M617.Sym
open Sphere.Tasks Real Filter
open scoped RealInnerProductSpace Topology

theorem coords (x y : E) :
    ⟪x,y⟫ = x 0*y 0 + x 1*y 1 + x 2*y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

def angle (i : Fin 7) := (((i.val-2 : ℕ) : ℝ) * (2*π/5))

private theorem sin_diff {i j : Fin 7} (hi : 2 ≤ i.val) (hj : 2 ≤ j.val)
    (h : sin (angle i - angle j) = 0) : i = j := by
  obtain ⟨n,hn⟩ := sin_eq_zero_iff.mp h
  have he : 5 * n = 2 * ((i.val-2 : ℕ) : ℤ) - 2 * ((j.val-2 : ℕ) : ℤ) := by
    apply (Int.cast_injective (α := ℝ))
    push_cast
    apply mul_right_cancel₀ Real.pi_ne_zero
    unfold angle at hn
    linear_combination 5 * hn
  apply Fin.ext
  omega

private theorem cos_sum (i j : Fin 7) : cos (angle i + angle j) ≠ 0 := by
  intro h
  rw [← sin_add_pi_div_two] at h
  obtain ⟨n,hn⟩ := sin_eq_zero_iff.mp h
  have he : 10 * n = 4 * ((i.val-2 : ℕ) : ℤ) + 4 * ((j.val-2 : ℕ) : ℤ) + 5 := by
    apply (Int.cast_injective (α := ℝ))
    push_cast
    apply mul_right_cancel₀ Real.pi_ne_zero
    unfold angle at hn
    linear_combination 10 * hn
  omega

theorem sin_inj {i j : Fin 7} (hi : 2 ≤ i.val) (hj : 2 ≤ j.val)
    (h : sin (2*angle i) = sin (2*angle j)) : i = j := by
  have he : 2 * cos (angle i + angle j) * sin (angle i - angle j) = 0 := by
    rw [← sub_eq_zero, sin_sub_sin] at h
    rw [show (2 * angle i + 2 * angle j) / 2 = angle i + angle j by ring,
      show (2 * angle i - 2 * angle j) / 2 = angle i - angle j by ring] at h
    linarith
  exact sin_diff hi hj ((mul_eq_zero.mp he).resolve_left
    (mul_ne_zero (by norm_num) (cos_sum i j)))

theorem eqB (i : Fin 7) (hi : 2 ≤ i.val) :
    bipyramid i = xyz (cos (angle i)) (sin (angle i)) 0 := by
  simp [bipyramid,show i.val ≠ 0 by omega, show i.val ≠ 1 by omega,
    polar,angle]

theorem north (i : Fin 7) (hi : 2 ≤ i.val) :
    ⟪bipyramid 0,bipyramid i⟫ = 0 := by
  rw [eqB i hi]
  norm_num [coords,bipyramid,xyz]

private theorem polarB : Polar bipyramid := by
  intro i j h
  by_cases hi : 2 ≤ i.val
  · rw [show ⟪bipyramid 0,bipyramid 1⟫ = -1 by norm_num [coords,bipyramid,xyz],
      eqB i hi] at h
    by_cases hj : 2 ≤ j.val
    · rw [eqB j hj] at h
      have hc : cos (angle i - angle j) = -1 := by
        simpa [coords, xyz, cos_sub] using h
      have he := sin_diff hi hj (sin_eq_zero_iff_cos_eq.mpr (Or.inr hc))
      rw [he, sub_self, cos_zero] at hc
      norm_num at hc
    · have : j = 0 ∨ j = 1 := by omega
      rcases this with rfl|rfl <;> norm_num [coords,bipyramid,xyz] at h
  · omega

theorem polar_near : ∀ᶠ X : Points 7 in 𝓝 bipyramid, Polar X := by
  unfold Polar
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  by_cases hi : i = 0 ∨ i = 1
  · exact Eventually.of_forall fun _ _ => hi
  have ne : ⟪bipyramid i,bipyramid j⟫ - ⟪bipyramid 0,bipyramid 1⟫ ≠ 0 :=
    sub_ne_zero.mpr fun e => hi (polarB i j e)
  have t : Continuous (fun X : Points 7 => ⟪X i,X j⟫ - ⟪X 0,X 1⟫) :=
    by fun_prop
  filter_upwards [t.continuousAt.eventually (eventually_ne_nhds ne)] with X h
  exact fun e => (h (sub_eq_zero.mpr e)).elim

private def det (a b c : E) : ℝ :=
  a 0 * (b 1 * c 2 - b 2 * c 1) + a 1 * (b 2 * c 0 - b 0 * c 2) +
  a 2 * (b 0 * c 1 - b 1 * c 0)

private lemma ext_of_det {a b c x y : E} (hd : det a b c ≠ 0)
    (ha : ⟪x,a⟫ = ⟪y,a⟫) (hb : ⟪x,b⟫ = ⟪y,b⟫) (hc : ⟪x,c⟫ = ⟪y,c⟫) :
    x = y := by
  simp only [coords] at ha hb hc
  apply PiLp.ext
  intro i
  apply mul_left_cancel₀ hd
  unfold det
  fin_cases i
  · change _ * x 0 = _ * y 0
    linear_combination (b 1 * c 2 - b 2 * c 1) * ha +
      (c 1 * a 2 - c 2 * a 1) * hb + (a 1 * b 2 - a 2 * b 1) * hc
  · change _ * x 1 = _ * y 1
    linear_combination (b 2 * c 0 - b 0 * c 2) * ha +
      (c 2 * a 0 - c 0 * a 2) * hb + (a 2 * b 0 - a 0 * b 2) * hc
  · change _ * x 2 = _ * y 2
    linear_combination (b 0 * c 1 - b 1 * c 0) * ha +
      (c 0 * a 1 - c 1 * a 0) * hb + (a 0 * b 1 - a 1 * b 0) * hc

theorem rigid_near : ∀ᶠ X : Points 7 in 𝓝 bipyramid, Rigid X := by
  have h : 0 < det (bipyramid 0) (bipyramid 2) (bipyramid 3) := by
    norm_num [det,bipyramid,polar,xyz]
    apply Real.sin_pos_of_pos_of_lt_pi <;> linarith [Real.pi_pos]
  have t : Continuous (fun X : Points 7 => det (X 0) (X 2) (X 3)) := by
    unfold det
    fun_prop
  filter_upwards [t.continuousAt.eventually (lt_mem_nhds h)] with X hx
  intro x y he
  exact ext_of_det (ne_of_gt hx) (he 0) (he 2) (he 3)

end Sphere.M617.Sym
