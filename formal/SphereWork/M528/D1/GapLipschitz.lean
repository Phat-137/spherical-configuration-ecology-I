import SphereWork.M528.D1.UniformExistence
import SphereWork.M528.M526.GapEdges
import SphereWork.M528.M526.Assembly
import SphereWork.M528.M527.GapSymmetry
import SphereWork.M528.M527.VertexCap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import SphereWork.M528.M522.Coords

/-!
# Lipschitz dependence of the gap chart on its parameters

Crude but uniform Lipschitz estimates for `gapPoints m z` in `z` when
`m` stays near `codeM` and `‖z‖` is small.
-/

set_option maxHeartbeats 1600000

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Filter Topology

namespace Sphere.Proofs.M528Work.D1

open Sphere Sphere.Tasks
open Sphere.Proofs.M526Work
open Sphere.Proofs.M528Work.M522

lemma gapDepth_lipschitz {m : ℝ} (hm : codeM ≤ m) (hm' : m < 1 / 4) (θ θ' : ℝ) :
    |gapDepth m θ - gapDepth m θ'| ≤ 46 * |θ - θ'| := by
  unfold gapDepth
  set c := Real.cos (θ / 2)
  set c' := Real.cos (θ' / 2)
  set t := (1 - m ^ 2) * c ^ 2
  set t' := (1 - m ^ 2) * c' ^ 2
  have hmpos : 0 < m := lt_of_lt_of_le Sphere.Proofs.M526Work.codeM_pos hm
  have hm2 : 0 < m ^ 2 := sq_pos_of_pos hmpos
  have h1m : 0 < 1 - m ^ 2 := by nlinarith
  have ht0 : 0 ≤ t := by positivity
  have ht'0 : 0 ≤ t' := by positivity
  have hden : 0 < (t + m ^ 2) * (t' + m ^ 2) := by positivity
  have hden1 : t + m ^ 2 ≠ 0 := by positivity
  have hden2 : t' + m ^ 2 ≠ 0 := by positivity
  have hdiff : (t - m ^ 2) / (t + m ^ 2) - (t' - m ^ 2) / (t' + m ^ 2) =
      2 * m ^ 2 * (t - t') / ((t + m ^ 2) * (t' + m ^ 2)) := by
    field_simp [hden1, hden2]
    ring
  rw [hdiff, abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * m ^ 2),
    abs_of_pos hden]
  have hcos : |c ^ 2 - c' ^ 2| ≤ |θ - θ'| := by
    have h1 : |c - c'| ≤ |θ - θ'| / 2 := by
      have h := Real.abs_cos_sub_cos_le (θ / 2) (θ' / 2)
      have he : θ / 2 - θ' / 2 = (θ - θ') / 2 := by ring
      rw [he] at h
      rw [abs_div] at h
      simpa using h
    have h2 : |c + c'| ≤ 2 := by
      have hc1 : |c| ≤ 1 := abs_le.mpr (Real.cos_mem_Icc _)
      have hc2 : |c'| ≤ 1 := abs_le.mpr (Real.cos_mem_Icc _)
      calc |c + c'| ≤ |c| + |c'| := abs_add_le _ _
        _ ≤ 2 := by linarith
    have hmul : c ^ 2 - c' ^ 2 = (c - c') * (c + c') := by ring
    rw [hmul, abs_mul]
    calc |c - c'| * |c + c'| ≤ (|θ - θ'| / 2) * 2 :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = |θ - θ'| := by ring
  have htt' : |t - t'| ≤ |θ - θ'| := by
    have ht : t - t' = (1 - m ^ 2) * (c ^ 2 - c' ^ 2) := by dsimp [t, t']; ring
    rw [ht, abs_mul, abs_of_pos h1m]
    calc (1 - m ^ 2) * |c ^ 2 - c' ^ 2| ≤ 1 * |θ - θ'| := by
          refine mul_le_mul (by linarith) hcos (abs_nonneg _) (by norm_num)
      _ = |θ - θ'| := one_mul _
  have hm2ge : (1 : ℝ) / 23 < m ^ 2 := by
    have h : (0.21013831273060308 : ℝ) < codeM := Sphere.Proofs.M526Work.codeM_isRoot.1
    nlinarith [hm, h]
  have hdenge : m ^ 4 ≤ (t + m ^ 2) * (t' + m ^ 2) := by nlinarith [ht0, ht'0, hm2]
  have hnumpos : 0 ≤ 2 * m ^ 2 * |t - t'| := by positivity
  calc 2 * m ^ 2 * |t - t'| / ((t + m ^ 2) * (t' + m ^ 2))
      ≤ 2 * m ^ 2 * |t - t'| / m ^ 4 := by
        refine div_le_div_of_nonneg_left hnumpos (by positivity) hdenge
    _ = (2 / m ^ 2) * |t - t'| := by
        field_simp [hm2.ne']
    _ ≤ 46 * |θ - θ'| := by
        have h2 : 2 / m ^ 2 ≤ 46 := by
          rw [div_le_iff₀ hm2]
          nlinarith [hm2ge]
        exact mul_le_mul h2 htt' (abs_nonneg _) (by positivity)

lemma sqrt_one_sub_sq_lipschitz {a a' : ℝ} (ha : |a| ≤ 3 / 4) (ha' : |a'| ≤ 3 / 4) :
    |Real.sqrt (1 - a ^ 2) - Real.sqrt (1 - a' ^ 2)| ≤ 3 * |a - a'| := by
  have ha2 : a ^ 2 ≤ (3 / 4) ^ 2 := by
    have := abs_le.mp ha
    nlinarith
  have ha'2 : a' ^ 2 ≤ (3 / 4) ^ 2 := by
    have := abs_le.mp ha'
    nlinarith
  have h1 : 0 ≤ 1 - a ^ 2 := by nlinarith
  have h1' : 0 ≤ 1 - a' ^ 2 := by nlinarith
  set s := Real.sqrt (1 - a ^ 2)
  set s' := Real.sqrt (1 - a' ^ 2)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs' : 0 ≤ s' := Real.sqrt_nonneg _
  have hsge : (3 / 5 : ℝ) ≤ s := by
    have hsq : (3 / 5 : ℝ) ^ 2 ≤ 1 - a ^ 2 := by nlinarith
    have := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 5)] at this
    exact this
  have hs'ge : (3 / 5 : ℝ) ≤ s' := by
    have hsq : (3 / 5 : ℝ) ^ 2 ≤ 1 - a' ^ 2 := by nlinarith
    have := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 5)] at this
    exact this
  have hsum : s + s' ≠ 0 := by linarith
  have hkey : (s - s') * (s + s') = a' ^ 2 - a ^ 2 := by
    have hsq : s ^ 2 = 1 - a ^ 2 := Real.sq_sqrt h1
    have hsq' : s' ^ 2 = 1 - a' ^ 2 := Real.sq_sqrt h1'
    nlinarith
  have hdiff : s - s' = (a' ^ 2 - a ^ 2) / (s + s') := by
    field_simp [hsum]
    linarith
  rw [hdiff, abs_div, abs_of_pos (by linarith : 0 < s + s')]
  have hden : (6 / 5 : ℝ) ≤ s + s' := by linarith
  have hnum : |a' ^ 2 - a ^ 2| ≤ (3 / 2) * |a - a'| := by
    have he : a' ^ 2 - a ^ 2 = (a' - a) * (a' + a) := by ring
    rw [he, abs_mul, abs_sub_comm a' a]
    have hsum2 : |a' + a| ≤ 3 / 2 := by
      calc |a' + a| ≤ |a'| + |a| := abs_add_le _ _
        _ ≤ 3 / 2 := by linarith
    calc |a - a'| * |a' + a| ≤ |a - a'| * (3 / 2) :=
          mul_le_mul_of_nonneg_left hsum2 (abs_nonneg _)
      _ = (3 / 2) * |a - a'| := by ring
  calc |a' ^ 2 - a ^ 2| / (s + s') ≤ |a' ^ 2 - a ^ 2| / (6 / 5) := by
        refine div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hden
    _ ≤ ((3 / 2) * |a - a'|) / (6 / 5) := by
        refine div_le_div_of_nonneg_right hnum (by norm_num)
    _ = (5 / 4) * |a - a'| := by ring
    _ ≤ 3 * |a - a'| := by
        have := abs_nonneg (a - a')
        linarith

lemma polar_lipschitz {a a' θ θ' : ℝ} (ha : |a| ≤ 3 / 4) (ha' : |a'| ≤ 3 / 4) :
    ‖polar a θ - polar a' θ'‖ ≤ 8 * |a - a'| + 4 * |θ - θ'| := by
  have hra := sqrt_one_sub_sq_lipschitz ha ha'
  set r := Real.sqrt (1 - a ^ 2)
  set r' := Real.sqrt (1 - a' ^ 2)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr'0 : 0 ≤ r' := Real.sqrt_nonneg _
  have hrle : r ≤ 1 := by
    have h1 : 0 ≤ 1 - a ^ 2 := by
      have := abs_le.mp ha; nlinarith
    have hsq : r ^ 2 = 1 - a ^ 2 := Real.sq_sqrt h1
    nlinarith [sq_nonneg a, hr0]
  have hr'le : r' ≤ 1 := by
    have h1 : 0 ≤ 1 - a' ^ 2 := by
      have := abs_le.mp ha'; nlinarith
    have hsq : r' ^ 2 = 1 - a' ^ 2 := Real.sq_sqrt h1
    nlinarith [sq_nonneg a', hr'0]
  have hpe : polar a θ = xyz (r * Real.cos θ) (r * Real.sin θ) a := by
    rw [polar_eq a θ]
  have hpe' : polar a' θ' = xyz (r' * Real.cos θ') (r' * Real.sin θ') a' := by
    rw [polar_eq a' θ']
  have hcos : |Real.cos θ - Real.cos θ'| ≤ |θ - θ'| := Real.abs_cos_sub_cos_le θ θ'
  have hsin : |Real.sin θ - Real.sin θ'| ≤ |θ - θ'| := Real.abs_sin_sub_sin_le θ θ'
  have hcoord0 : (polar a θ - polar a' θ') 0 = r * Real.cos θ - r' * Real.cos θ' := by
    rw [hpe, hpe', WithLp.ofLp_sub]
    simp only [Pi.sub_apply]
    rfl
  have hcoord1 : (polar a θ - polar a' θ') 1 = r * Real.sin θ - r' * Real.sin θ' := by
    rw [hpe, hpe', WithLp.ofLp_sub]
    simp only [Pi.sub_apply]
    rfl
  have hcoord2 : (polar a θ - polar a' θ') 2 = a - a' := by
    rw [hpe, hpe', WithLp.ofLp_sub]
    simp only [Pi.sub_apply]
    rfl
  have c0 : |(polar a θ - polar a' θ') 0| ≤ 3 * |a - a'| + |θ - θ'| := by
    rw [hcoord0]
    have h1 : r * Real.cos θ - r' * Real.cos θ' =
        (r - r') * Real.cos θ + r' * (Real.cos θ - Real.cos θ') := by ring
    calc |r * Real.cos θ - r' * Real.cos θ'|
        = |(r - r') * Real.cos θ + r' * (Real.cos θ - Real.cos θ')| := by rw [h1]
      _ ≤ |(r - r') * Real.cos θ| + |r' * (Real.cos θ - Real.cos θ')| := abs_add_le _ _
      _ ≤ |r - r'| + |θ - θ'| := by
          have h2 : |(r - r') * Real.cos θ| ≤ |r - r'| := by
            rw [abs_mul]
            have hc : |Real.cos θ| ≤ 1 := abs_le.mpr (Real.cos_mem_Icc θ)
            nlinarith [abs_nonneg (r - r')]
          have h3 : |r' * (Real.cos θ - Real.cos θ')| ≤ |θ - θ'| := by
            rw [abs_mul, abs_of_nonneg hr'0]
            nlinarith [hr'le, abs_nonneg (Real.cos θ - Real.cos θ'), hcos]
          linarith
      _ ≤ 3 * |a - a'| + |θ - θ'| := by linarith [hra]
  have c1 : |(polar a θ - polar a' θ') 1| ≤ 3 * |a - a'| + |θ - θ'| := by
    rw [hcoord1]
    have h1 : r * Real.sin θ - r' * Real.sin θ' =
        (r - r') * Real.sin θ + r' * (Real.sin θ - Real.sin θ') := by ring
    calc |r * Real.sin θ - r' * Real.sin θ'|
        = |(r - r') * Real.sin θ + r' * (Real.sin θ - Real.sin θ')| := by rw [h1]
      _ ≤ |(r - r') * Real.sin θ| + |r' * (Real.sin θ - Real.sin θ')| := abs_add_le _ _
      _ ≤ |r - r'| + |θ - θ'| := by
          have h2 : |(r - r') * Real.sin θ| ≤ |r - r'| := by
            rw [abs_mul]
            have hs : |Real.sin θ| ≤ 1 := abs_le.mpr (Real.sin_mem_Icc θ)
            nlinarith [abs_nonneg (r - r')]
          have h3 : |r' * (Real.sin θ - Real.sin θ')| ≤ |θ - θ'| := by
            rw [abs_mul, abs_of_nonneg hr'0]
            nlinarith [hr'le, abs_nonneg (Real.sin θ - Real.sin θ'), hsin]
          linarith
      _ ≤ 3 * |a - a'| + |θ - θ'| := by linarith [hra]
  have c2 : |(polar a θ - polar a' θ') 2| ≤ |a - a'| := by
    rw [hcoord2]
  set v := polar a θ - polar a' θ'
  have hsq : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    rw [ip]
    ring
  have hnorm : ‖v‖ ≤ |v 0| + |v 1| + |v 2| := by
    have hle : ‖v‖ ^ 2 ≤ (|v 0| + |v 1| + |v 2|) ^ 2 := by
      rw [hsq]
      nlinarith [sq_abs (v 0), sq_abs (v 1), sq_abs (v 2),
        abs_nonneg (v 0), abs_nonneg (v 1), abs_nonneg (v 2)]
    have hnn : 0 ≤ ‖v‖ := norm_nonneg _
    have hnn' : 0 ≤ |v 0| + |v 1| + |v 2| := by positivity
    nlinarith
  have hc0' : |v 0| ≤ 3 * |a - a'| + |θ - θ'| := c0
  have hc1' : |v 1| ≤ 3 * |a - a'| + |θ - θ'| := c1
  have hc2' : |v 2| ≤ |a - a'| := c2
  nlinarith [hnorm, hc0', hc1', hc2', abs_nonneg (a - a'), abs_nonneg (θ - θ')]


lemma ringDepth_abs_le {m : ℝ} (hm : codeM ≤ m) (hm' : m < 1 / 4) {z : Vec 3}
    (hz : ‖z‖ ≤ 1 / 1000) (i : Fin 3) :
    |ringDepth m z i| ≤ 3 / 4 := by
  unfold ringDepth gapDepth gapAngle
  have hzi : |z i| ≤ 1 / 1000 := by
    have h1 : |z i| ≤ ‖z‖ := by
      have := norm_le_pi_norm z i
      simpa only [Real.norm_eq_abs] using this
    linarith
  have hθ : 2 * Real.pi / 3 + z i = Real.pi / 3 + z i + Real.pi / 3 := by ring
  have hcosdiff : |Real.cos ((Real.pi / 3 + z i + Real.pi / 3) / 2) - 1 / 2| ≤ 1 / 2000 := by
    have h := Real.abs_cos_sub_cos_le ((Real.pi / 3 + z i + Real.pi / 3) / 2) (Real.pi / 3)
    have he : (Real.pi / 3 + z i + Real.pi / 3) / 2 - Real.pi / 3 = z i / 2 := by ring
    rw [he, Real.cos_pi_div_three, abs_div] at h
    have h2 : |z i| / |(2 : ℝ)| ≤ 1 / 2000 := by
      rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    linarith
  have hcoslo : (499 / 1000 : ℝ) ≤ Real.cos ((Real.pi / 3 + z i + Real.pi / 3) / 2) := by
    have := abs_le.mp hcosdiff; linarith
  have hcoshi : Real.cos ((Real.pi / 3 + z i + Real.pi / 3) / 2) ≤ (501 / 1000 : ℝ) := by
    have := abs_le.mp hcosdiff; linarith
  have hcos2lo : (249001 / 1000000 : ℝ) ≤
      Real.cos ((Real.pi / 3 + z i + Real.pi / 3) / 2) ^ 2 := by
    have hnn := hcoslo
    nlinarith [sq_nonneg (Real.cos ((Real.pi / 3 + z i + Real.pi / 3) / 2) - 499 / 1000)]
  have hcos2hi : Real.cos ((Real.pi / 3 + z i + Real.pi / 3) / 2) ^ 2 ≤
      (251001 / 1000000 : ℝ) := by
    have h1 := hcoshi
    have h2 : 0 ≤ Real.cos ((Real.pi / 3 + z i + Real.pi / 3) / 2) := by linarith
    nlinarith
  have hm_low : (0.21 : ℝ) ≤ m := by
    have h : (0.21013831273060308 : ℝ) < codeM := Sphere.Proofs.M526Work.codeM_isRoot.1
    linarith
  have hm2lo : (441 / 10000 : ℝ) ≤ m ^ 2 := by nlinarith
  have hm2hi : m ^ 2 ≤ 1 / 16 := by nlinarith
  set c := Real.cos ((Real.pi / 3 + z i + Real.pi / 3) / 2)
  set t := (1 - (2 * Real.pi / 3 + z i - 2 * Real.pi / 3) ^ 2) * c ^ 2
  -- avoid rewriting pi expression
  change |((1 - m ^ 2) * Real.cos ((2 * Real.pi / 3 + z i) / 2) ^ 2 - m ^ 2) /
      ((1 - m ^ 2) * Real.cos ((2 * Real.pi / 3 + z i) / 2) ^ 2 + m ^ 2)| ≤ 3 / 4
  have hangle : (2 * Real.pi / 3 + z i) / 2 = (Real.pi / 3 + z i + Real.pi / 3) / 2 := by ring
  rw [hangle]
  set u := (1 - m ^ 2) * c ^ 2
  have h1m : 0 < 1 - m ^ 2 := by nlinarith
  have hu_lo : (233 / 1000 : ℝ) ≤ u := by
    have h1 : (15 / 16 : ℝ) ≤ 1 - m ^ 2 := by nlinarith [hm2hi]
    have h2 : (15 / 16) * (249001 / 1000000) ≤ (1 - m ^ 2) * c ^ 2 := by
      have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
      calc (15 / 16) * (249001 / 1000000) ≤ (15 / 16) * c ^ 2 :=
            mul_le_mul_of_nonneg_left hcos2lo (by norm_num)
        _ ≤ (1 - m ^ 2) * c ^ 2 := mul_le_mul_of_nonneg_right h1 hc2
    have h3 : (15 / 16 : ℝ) * (249001 / 1000000) ≥ 233 / 1000 := by norm_num
    dsimp [u]; linarith
  have hu_hi : u ≤ (26 / 100 : ℝ) := by
    have h1 : (1 - m ^ 2) ≤ 1 := by nlinarith [sq_nonneg m]
    have h2 : (1 - m ^ 2) * c ^ 2 ≤ 251001 / 1000000 := by
      have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
      calc (1 - m ^ 2) * c ^ 2 ≤ 1 * c ^ 2 := mul_le_mul_of_nonneg_right h1 hc2
        _ = c ^ 2 := one_mul _
        _ ≤ 251001 / 1000000 := hcos2hi
    have h3 : (251001 / 1000000 : ℝ) ≤ 26 / 100 := by norm_num
    dsimp [u]; linarith
  rw [abs_le]
  constructor
  · rw [le_div_iff₀ (by nlinarith : 0 < u + m ^ 2)]
    nlinarith [hu_lo, hm2hi]
  · rw [div_le_iff₀ (by nlinarith : 0 < u + m ^ 2)]
    nlinarith [hu_hi, hm2lo]

lemma gapPoints_dist_le {m : ℝ} (hm : codeM ≤ m) (hm' : m < 1 / 4) {z z' : Vec 3}
    (hz : ‖z‖ ≤ 1 / 1000) (hz' : ‖z'‖ ≤ 1 / 1000) :
    dist (shape (gapPoints m z)) (shape (gapPoints m z')) ≤ 400 * ‖z - z'‖ := by
  have hnn : 0 ≤ 400 * ‖z - z'‖ := by positivity
  rw [shape_dist_le_iff _ _ hnn]
  refine ⟨LinearIsometryEquiv.refl ℝ E, Equiv.refl _, fun i => ?_⟩
  rw [Equiv.refl_apply]
  change ‖gapPoints m z i - gapPoints m z' i‖ ≤ 400 * ‖z - z'‖
  have hcoord (k : Fin 3) : |z k - z' k| ≤ ‖z - z'‖ := by
    have h := norm_le_pi_norm (z - z') k
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using h
  have hcoordz (k : Fin 3) : |z k| ≤ 1 / 1000 := by
    have h := norm_le_pi_norm z k
    have : |z k| ≤ ‖z‖ := by simpa only [Real.norm_eq_abs] using h
    linarith
  have hcoordz' (k : Fin 3) : |z' k| ≤ 1 / 1000 := by
    have h := norm_le_pi_norm z' k
    have : |z' k| ≤ ‖z'‖ := by simpa only [Real.norm_eq_abs] using h
    linarith
  have hm3 : |m| ≤ 3 / 4 := by
    have hm0 : 0 ≤ m := le_of_lt (lt_of_lt_of_le Sphere.Proofs.M526Work.codeM_pos hm)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hbd (k : Fin 3) : |ringDepth m z k| ≤ 3 / 4 := ringDepth_abs_le hm hm' hz k
  have hbd' (k : Fin 3) : |ringDepth m z' k| ≤ 3 / 4 := ringDepth_abs_le hm hm' hz' k
  have hdepth (k : Fin 3) :
      |ringDepth m z k - ringDepth m z' k| ≤ 46 * |z k - z' k| := by
    unfold ringDepth
    have := gapDepth_lipschitz hm hm' (2 * Real.pi / 3 + z k) (2 * Real.pi / 3 + z' k)
    have he : (2 * Real.pi / 3 + z k) - (2 * Real.pi / 3 + z' k) = z k - z' k := by ring
    rwa [he] at this
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6)
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- i = 0
    rw [gapP0, gapP0, sub_self, norm_zero]
    positivity
  · -- i = 1
    rw [gapU0, gapU0, sub_self, norm_zero]
    positivity
  · -- i = 2
    rw [gapL0, gapL0]
    -- use direct polar_lipschitz with a=-ringDepth, θ=gapAngle/2
    have hpol' := polar_lipschitz (a := -ringDepth m z 0) (a' := -ringDepth m z' 0)
      (θ := gapAngle z 0 / 2) (θ' := gapAngle z' 0 / 2)
      (by simpa using hbd 0) (by simpa using hbd' 0)
    have hda : |-ringDepth m z 0 - -ringDepth m z' 0| ≤ 46 * ‖z - z'‖ := by
      rw [show -ringDepth m z 0 - -ringDepth m z' 0 = -(ringDepth m z 0 - ringDepth m z' 0) by ring,
        abs_neg]
      exact (hdepth 0).trans (by
        have := hcoord 0
        nlinarith [abs_nonneg (z 0 - z' 0)])
    have hdθ : |gapAngle z 0 / 2 - gapAngle z' 0 / 2| ≤ ‖z - z'‖ := by
      unfold gapAngle
      rw [show (2 * Real.pi / 3 + z 0) / 2 - (2 * Real.pi / 3 + z' 0) / 2 =
        (z 0 - z' 0) / 2 by ring, abs_div]
      have h := hcoord 0
      rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith [abs_nonneg (z 0 - z' 0)]
    have hpp := hpol'
    nlinarith [hpp, hda, hdθ, norm_nonneg (polar (-ringDepth m z 0) (gapAngle z 0 / 2) -
      polar (-ringDepth m z' 0) (gapAngle z' 0 / 2)), abs_nonneg (z 0 - z' 0)]
  · -- i = 3
    rw [gapU1, gapU1]
    have hpp := polar_lipschitz (a := m) (a' := m) (θ := gapAngle z 0) (θ' := gapAngle z' 0)
      hm3 hm3
    simp only [sub_self, abs_zero, mul_zero, zero_add] at hpp
    have hdθ : |gapAngle z 0 - gapAngle z' 0| ≤ ‖z - z'‖ := by
      unfold gapAngle
      rw [show 2 * Real.pi / 3 + z 0 - (2 * Real.pi / 3 + z' 0) = z 0 - z' 0 by ring]
      exact hcoord 0
    nlinarith [hpp, hdθ, abs_nonneg (z 0 - z' 0)]
  · -- i = 4
    rw [gapL1, gapL1]
    have hpp := polar_lipschitz (a := -ringDepth m z 1) (a' := -ringDepth m z' 1)
      (θ := gapAngle z 0 + gapAngle z 1 / 2) (θ' := gapAngle z' 0 + gapAngle z' 1 / 2)
      (by simpa using hbd 1) (by simpa using hbd' 1)
    have hda : |-ringDepth m z 1 - -ringDepth m z' 1| ≤ 46 * ‖z - z'‖ := by
      rw [show -ringDepth m z 1 - -ringDepth m z' 1 = -(ringDepth m z 1 - ringDepth m z' 1) by ring,
        abs_neg]
      exact (hdepth 1).trans (by have := hcoord 1; nlinarith [abs_nonneg (z 1 - z' 1)])
    have hdθ : |gapAngle z 0 + gapAngle z 1 / 2 - (gapAngle z' 0 + gapAngle z' 1 / 2)| ≤
        2 * ‖z - z'‖ := by
      unfold gapAngle
      rw [show 2 * Real.pi / 3 + z 0 + (2 * Real.pi / 3 + z 1) / 2 -
          (2 * Real.pi / 3 + z' 0 + (2 * Real.pi / 3 + z' 1) / 2) =
        (z 0 - z' 0) + (z 1 - z' 1) / 2 by ring]
      calc |(z 0 - z' 0) + (z 1 - z' 1) / 2|
          ≤ |z 0 - z' 0| + |(z 1 - z' 1) / 2| := abs_add_le _ _
        _ ≤ ‖z - z'‖ + ‖z - z'‖ := by
            have h1 := hcoord 0; have h2 := hcoord 1
            rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at *
            linarith
        _ ≤ 2 * ‖z - z'‖ := by linarith
    nlinarith [hpp, hda, hdθ, norm_nonneg (polar (-ringDepth m z 1) (gapAngle z 0 + gapAngle z 1 / 2) -
      polar (-ringDepth m z' 1) (gapAngle z' 0 + gapAngle z' 1 / 2)),
      abs_nonneg (z 0 - z' 0), abs_nonneg (z 1 - z' 1)]
  · -- i = 5
    rw [gapU2, gapU2]
    have hpp := polar_lipschitz (a := m) (a' := m)
      (θ := gapAngle z 0 + gapAngle z 1) (θ' := gapAngle z' 0 + gapAngle z' 1) hm3 hm3
    simp only [sub_self, abs_zero, mul_zero, zero_add] at hpp
    have hdθ : |gapAngle z 0 + gapAngle z 1 - (gapAngle z' 0 + gapAngle z' 1)| ≤
        2 * ‖z - z'‖ := by
      unfold gapAngle
      rw [show 2 * Real.pi / 3 + z 0 + (2 * Real.pi / 3 + z 1) -
          (2 * Real.pi / 3 + z' 0 + (2 * Real.pi / 3 + z' 1)) =
        (z 0 - z' 0) + (z 1 - z' 1) by ring]
      calc |(z 0 - z' 0) + (z 1 - z' 1)|
          ≤ |z 0 - z' 0| + |z 1 - z' 1| := abs_add_le _ _
        _ ≤ 2 * ‖z - z'‖ := by
            have h1 := hcoord 0; have h2 := hcoord 1; linarith
    nlinarith [hpp, hdθ, abs_nonneg (z 0 - z' 0), abs_nonneg (z 1 - z' 1)]
  · -- i = 6
    rw [gapL2, gapL2]
    have hpp := polar_lipschitz (a := -ringDepth m z 2) (a' := -ringDepth m z' 2)
      (θ := gapAngle z 0 + gapAngle z 1 + gapAngle z 2 / 2)
      (θ' := gapAngle z' 0 + gapAngle z' 1 + gapAngle z' 2 / 2)
      (by simpa using hbd 2) (by simpa using hbd' 2)
    have hda : |-ringDepth m z 2 - -ringDepth m z' 2| ≤ 46 * ‖z - z'‖ := by
      rw [show -ringDepth m z 2 - -ringDepth m z' 2 = -(ringDepth m z 2 - ringDepth m z' 2) by ring,
        abs_neg]
      exact (hdepth 2).trans (by have := hcoord 2; nlinarith [abs_nonneg (z 2 - z' 2)])
    have hdθ : |gapAngle z 0 + gapAngle z 1 + gapAngle z 2 / 2 -
        (gapAngle z' 0 + gapAngle z' 1 + gapAngle z' 2 / 2)| ≤ 3 * ‖z - z'‖ := by
      unfold gapAngle
      rw [show 2 * Real.pi / 3 + z 0 + (2 * Real.pi / 3 + z 1) + (2 * Real.pi / 3 + z 2) / 2 -
          (2 * Real.pi / 3 + z' 0 + (2 * Real.pi / 3 + z' 1) + (2 * Real.pi / 3 + z' 2) / 2) =
        (z 0 - z' 0) + (z 1 - z' 1) + (z 2 - z' 2) / 2 by ring]
      calc |(z 0 - z' 0) + (z 1 - z' 1) + (z 2 - z' 2) / 2|
          ≤ |z 0 - z' 0| + |z 1 - z' 1| + |(z 2 - z' 2) / 2| := by
            have := abs_add_le ((z 0 - z' 0) + (z 1 - z' 1)) ((z 2 - z' 2) / 2)
            have := abs_add_le (z 0 - z' 0) (z 1 - z' 1)
            linarith
        _ ≤ 3 * ‖z - z'‖ := by
            have h1 := hcoord 0; have h2 := hcoord 1; have h3 := hcoord 2
            rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at *
            linarith [abs_nonneg (z 2 - z' 2)]
    nlinarith [hpp, hda, hdθ, abs_nonneg (z 0 - z' 0), abs_nonneg (z 1 - z' 1),
      abs_nonneg (z 2 - z' 2)]

end Sphere.Proofs.M528Work.D1
