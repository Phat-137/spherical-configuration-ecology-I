import SphereWork.M617.SymAngles

/-!
The blown-up chart has a continuous normalised north-to-equator inner
product, with value twice the second Fourier sine mode at the centre.
This allows the radius and the residual stable direction to vary together.
-/

noncomputable section
namespace Sphere.M617
open Sphere.Tasks Real Filter
open scoped RealInnerProductSpace Topology

namespace Sym

private abbrev Params := ℝ × Points 7

private def dir (p : Params) (i : Fin 7) : E := criticalMode (0,1) i + p.2 i

private def chart (p : Params) := pentChart (0,p.1) (p.1 • p.2)

private lemma dir_scale (p : Params) (i : Fin 7) :
    criticalMode (0,p.1) i + (p.1 • p.2) i = p.1 • dir p i := by
  unfold dir
  rw [smul_add, Pi.smul_apply]
  congr 1
  by_cases hi : i.val < 2
  · simp [criticalMode,hi]
  · apply PiLp.ext
    intro k
    fin_cases k <;> simp [criticalMode,hi,xyz]

private lemma chart_formula (p : Params) (i : Fin 7) :
    chart p i = (1 + ‖p.1 • dir p i‖^2)⁻¹ •
      ((1 - ‖p.1 • dir p i‖^2) • bipyramid i + (2:ℝ) • (p.1 • dir p i)) := by
  simp only [chart,pentChart,dir_scale]

private lemma chart_limit : Tendsto chart (𝓝 0) (𝓝 bipyramid) := by
  have hc : Continuous chart := by
    apply continuous_pi
    intro i
    simp only [chart_formula,dir]
    fun_prop (disch := intro x; positivity)
  have h : chart 0 = bipyramid := by
    funext i
    simp [chart_formula]
  simpa only [h] using (hc.continuousAt (x := 0)).tendsto

private def slope (p : Params) (i : Fin 7) : ℝ :=
  (1 + ‖p.1 • dir p 0‖^2)⁻¹ * (1 + ‖p.1 • dir p i‖^2)⁻¹ *
  (2 * (1 - ‖p.1 • dir p 0‖^2) * ⟪bipyramid 0,dir p i⟫ +
   2 * (1 - ‖p.1 • dir p i‖^2) * ⟪dir p 0,bipyramid i⟫ +
   4 * p.1 * ⟪dir p 0,dir p i⟫)

private lemma continuous_slope (i : Fin 7) : Continuous (fun p => slope p i) := by
  unfold slope dir
  fun_prop (disch := intro x; positivity)

private lemma scaled_inner (p : Params) (i : Fin 7) (hi : 2 ≤ i.val) :
    ⟪chart p 0,chart p i⟫ = p.1 * slope p i := by
  simp only [chart_formula,real_inner_smul_left,real_inner_smul_right,inner_add_left,
    inner_add_right,north i hi,slope]
  ring

private lemma slope_zero (i : Fin 7) (hi : 2 ≤ i.val) :
    slope 0 i = 2 * sin (2 * angle i) := by
  have h : ¬i.val < 2 := not_lt.mpr hi
  norm_num [slope,dir,criticalMode,h,angle,coords,bipyramid,xyz]

private lemma distinct_near :
    ∀ᶠ p in 𝓝 (0 : Params), 0 < p.1 → Distinct (chart p) := by
  suffices ∀ᶠ p in 𝓝 (0 : Params), ∀ i j, 0 < p.1 →
      ⟪chart p 0,chart p i⟫ = ⟪chart p 0,chart p j⟫ → i = j by
    filter_upwards [this] with p hp
    exact fun hr _ _ he => hp _ _ hr he
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  by_cases hij : i = j
  · exact Eventually.of_forall fun _ _ _ => hij
  by_cases h : 2 ≤ i.val ∧ 2 ≤ j.val
  · obtain ⟨hi,hj⟩ := h
    have ne : slope 0 i - slope 0 j ≠ 0 := by
      rw [slope_zero i hi,slope_zero j hj]
      exact sub_ne_zero.mpr fun e => hij (sin_inj hi hj (mul_left_cancel₀ (by norm_num) e))
    have t := (continuous_slope i).sub (continuous_slope j)
    filter_upwards [t.continuousAt.eventually (eventually_ne_nhds ne)] with p hp
    intro hr he
    rw [scaled_inner p i hi,scaled_inner p j hj] at he
    exact (hp (sub_eq_zero.mpr (mul_left_cancel₀ hr.ne' he))).elim
  · have ne : ⟪bipyramid 0,bipyramid i⟫ - ⟪bipyramid 0,bipyramid j⟫ ≠ 0 := by
      by_cases hi : 2 ≤ i.val
      · have : j = 0 ∨ j = 1 := by omega
        rw [north i hi]
        rcases this with rfl|rfl <;> norm_num [coords,bipyramid,xyz,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
      · by_cases hj : 2 ≤ j.val
        · have : i = 0 ∨ i = 1 := by omega
          rw [north j hj]
          rcases this with rfl|rfl <;> norm_num [coords,bipyramid,xyz,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
        · have : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
          rcases this with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [coords,bipyramid,xyz,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
    have t : Continuous (fun X : Points 7 => ⟪X 0,X i⟫ - ⟪X 0,X j⟫) :=
      by fun_prop
    filter_upwards [chart_limit.eventually
      (t.continuousAt.eventually (eventually_ne_nhds ne))] with p hp
    exact fun _ e => (hp (sub_eq_zero.mpr e)).elim

theorem type_near : ∀ᶠ p : ℝ × Points 7 in 𝓝 (0 : ℝ × Points 7), 0 < p.1 →
    let X := pentChart (0,p.1) (p.1 • p.2)
    Configuration X → (∀ i : Fin 7, turn 0 (-1) (-1) (X i) = X (swapIndex i)) →
    HasType X C2 [1,2,2,2] := by
  filter_upwards [chart_limit.eventually polar_near, distinct_near, chart_limit.eventually rigid_near]
    with p hp hd hr
  intro h
  exact fun hc ha => byPolar hc hp (hd h) hr ha

end Sym

theorem halfType (_hb : Configuration bipyramid) :
    ∀ᶠ p : ℝ × Points 7 in 𝓝 (0 : ℝ × Points 7), 0 < p.1 →
    let X := pentChart (0,p.1) (p.1 • p.2)
    Configuration X → (∀ i : Fin 7, turn 0 (-1) (-1) (X i) = X (![1,0,2,6,5,4,3] i)) →
    HasType X C2 [1,2,2,2] := Sym.type_near

end Sphere.M617
