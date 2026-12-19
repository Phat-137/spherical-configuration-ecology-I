import SphereWork.M528.M2V.QuarticBound
import SphereWork.M528.M527.PlaneJets
import Mathlib.Analysis.Analytic.IteratedFDeriv

/-!
# Vanishing of derivatives from a quartic pointwise bound

This file proves that an analytic function `f : (ℝ × ℝ) → ℝ` satisfying
`|f x| ≤ C₀ ‖x‖⁴` near the origin has vanishing first three iterated
derivatives at the origin.  The proof uses the fourth-order Taylor expansion
at the origin together with symmetry of iterated derivatives.
-/

set_option maxHeartbeats 3000000

noncomputable section
open scoped Topology BigOperators Filter
open Filter Set

namespace Sphere.Proofs.M528Work.M2V

open Sphere.Proofs.M527Work

private abbrev V2 := ℝ × ℝ
private def ex : V2 := (1, 0)
private def ey : V2 := (0, 1)

private lemma coord_split2 (u : V2) : u = u.1 • ex + u.2 • ey := by
  ext <;> simp [ex, ey]


private lemma vec1_const (u : V2) : ![u] = (fun _ : Fin 1 => u) := by
  funext i; fin_cases i <;> rfl
private lemma vec2_const (u : V2) : ![u, u] = (fun _ : Fin 2 => u) := by
  funext i; fin_cases i <;> rfl
private lemma vec3_const (u : V2) : ![u, u, u] = (fun _ : Fin 3 => u) := by
  funext i; fin_cases i <;> rfl

private lemma ml1_expand (B : V2 [×1]→L[ℝ] ℝ) (u : V2) :
    B ![u] = u.1 * B ![ex] + u.2 * B ![ey] := by
  have hb : ![u] = Function.update ![ex] 0 u := by
    funext i; fin_cases i <;> simp
  conv_lhs =>
    rw [hb, coord_split2 u,
      ContinuousMultilinearMap.map_update_add,
      ContinuousMultilinearMap.map_update_smul,
      ContinuousMultilinearMap.map_update_smul]
  have h1 : Function.update ![ex] 0 ex = ![ex] := by
    funext i; fin_cases i <;> simp
  have h2 : Function.update ![ex] 0 ey = ![ey] := by
    funext i; fin_cases i <;> simp
  rw [h1, h2]
  simp only [smul_eq_mul]

private lemma ml2_expand (B : V2 [×2]→L[ℝ] ℝ) (u v : V2) :
    B ![u, v] = u.1 * v.1 * B ![ex, ex] + u.1 * v.2 * B ![ex, ey] +
      u.2 * v.1 * B ![ey, ex] + u.2 * v.2 * B ![ey, ey] := by
  have hbase : ![u, v] = Function.update ![u, ex] 1 v := by
    funext i; fin_cases i <;> simp
  rw [hbase]
  conv_lhs =>
    rw [coord_split2 v,
      ContinuousMultilinearMap.map_update_add,
      ContinuousMultilinearMap.map_update_smul,
      ContinuousMultilinearMap.map_update_smul]
  have hu1 : Function.update ![u, ex] 1 ex = ![u, ex] := by
    funext i; fin_cases i <;> simp
  have hu2 : Function.update ![u, ex] 1 ey = ![u, ey] := by
    funext i; fin_cases i <;> simp
  rw [hu1, hu2]
  have hexp (w : V2) : B ![u, w] = u.1 * B ![ex, w] + u.2 * B ![ey, w] := by
    have hb : ![u, w] = Function.update ![ex, w] 0 u := by
      funext i; fin_cases i <;> simp
    conv_lhs =>
      rw [hb, coord_split2 u,
        ContinuousMultilinearMap.map_update_add,
        ContinuousMultilinearMap.map_update_smul,
        ContinuousMultilinearMap.map_update_smul]
    have hw1 : Function.update ![ex, w] 0 ex = ![ex, w] := by
      funext i; fin_cases i <;> simp
    have hw2 : Function.update ![ex, w] 0 ey = ![ey, w] := by
      funext i; fin_cases i <;> simp
    rw [hw1, hw2]
    simp only [smul_eq_mul]
  rw [hexp ex, hexp ey]
  simp only [smul_eq_mul]
  ring

private lemma ml3_expand (B : V2 [×3]→L[ℝ] ℝ) (u v w : V2) :
    B ![u, v, w] =
      u.1 * v.1 * w.1 * B ![ex, ex, ex] +
      u.1 * v.1 * w.2 * B ![ex, ex, ey] +
      u.1 * v.2 * w.1 * B ![ex, ey, ex] +
      u.1 * v.2 * w.2 * B ![ex, ey, ey] +
      u.2 * v.1 * w.1 * B ![ey, ex, ex] +
      u.2 * v.1 * w.2 * B ![ey, ex, ey] +
      u.2 * v.2 * w.1 * B ![ey, ey, ex] +
      u.2 * v.2 * w.2 * B ![ey, ey, ey] := by
  have hbase : ![u, v, w] = Function.update ![u, v, ex] 2 w := by
    funext i; fin_cases i <;> simp
  rw [hbase]
  conv_lhs =>
    rw [coord_split2 w,
      ContinuousMultilinearMap.map_update_add,
      ContinuousMultilinearMap.map_update_smul,
      ContinuousMultilinearMap.map_update_smul]
  have hw1 : Function.update ![u, v, ex] 2 ex = ![u, v, ex] := by
    funext i; fin_cases i <;> simp
  have hw2 : Function.update ![u, v, ex] 2 ey = ![u, v, ey] := by
    funext i; fin_cases i <;> simp
  rw [hw1, hw2]
  have hv_exp (a : V2) : B ![u, v, a] = v.1 * B ![u, ex, a] + v.2 * B ![u, ey, a] := by
    have hb : ![u, v, a] = Function.update ![u, ex, a] 1 v := by
      funext i; fin_cases i <;> simp
    conv_lhs =>
      rw [hb, coord_split2 v,
        ContinuousMultilinearMap.map_update_add,
        ContinuousMultilinearMap.map_update_smul,
        ContinuousMultilinearMap.map_update_smul]
    have h1 : Function.update ![u, ex, a] 1 ex = ![u, ex, a] := by
      funext i; fin_cases i <;> simp
    have h2 : Function.update ![u, ex, a] 1 ey = ![u, ey, a] := by
      funext i; fin_cases i <;> simp
    rw [h1, h2]
    simp only [smul_eq_mul]
  rw [hv_exp ex, hv_exp ey]
  have hu_exp (a b : V2) : B ![u, a, b] = u.1 * B ![ex, a, b] + u.2 * B ![ey, a, b] := by
    have hb : ![u, a, b] = Function.update ![ex, a, b] 0 u := by
      funext i; fin_cases i <;> simp
    conv_lhs =>
      rw [hb, coord_split2 u,
        ContinuousMultilinearMap.map_update_add,
        ContinuousMultilinearMap.map_update_smul,
        ContinuousMultilinearMap.map_update_smul]
    have h1 : Function.update ![ex, a, b] 0 ex = ![ex, a, b] := by
      funext i; fin_cases i <;> simp
    have h2 : Function.update ![ex, a, b] 0 ey = ![ey, a, b] := by
      funext i; fin_cases i <;> simp
    rw [h1, h2]
    simp only [smul_eq_mul]
  rw [hu_exp ex ex, hu_exp ex ey, hu_exp ey ex, hu_exp ey ey]
  simp only [smul_eq_mul]
  ring

private lemma swap_apply {n : ℕ} {f : V2 → ℝ} (han : AnalyticAt ℝ f 0)
    (w : Fin n → V2) (i j : Fin n) :
    iteratedFDeriv ℝ n f 0 (w ∘ Equiv.swap i j) = iteratedFDeriv ℝ n f 0 w := by
  have hcd : ContDiffAt ℝ (⊤ : WithTop ℕ∞) f 0 := han.contDiffAt
  exact ContDiffAt.iteratedFDeriv_comp_perm (𝕜 := ℝ) (f := f) (x := 0)
    hcd w (Equiv.swap i j)

/-- Vanishing of the first three iterated derivatives at the origin. -/
lemma iteratedFDeriv_zero_of_quartic
    {f : V2 → ℝ} {r C0 : ℝ} (hr : 0 < r) (hC0 : 0 ≤ C0) (han : AnalyticAt ℝ f 0)
    (hquartic : ∀ x ∈ Metric.ball (0 : V2) r, |f x| ≤ C0 * ‖x‖ ^ 4)
    (h0 : f 0 = 0) :
    iteratedFDeriv ℝ 1 f 0 = 0 ∧ iteratedFDeriv ℝ 2 f 0 = 0 ∧
      iteratedFDeriv ℝ 3 f 0 = 0 := by
  obtain ⟨rT, CT, hrT, hCT, hT⟩ := localAnalyticTaylor4 han
  let K : ℝ := C0 + CT / 24
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let L1 := iteratedFDeriv ℝ 1 f 0
  let L2 := iteratedFDeriv ℝ 2 f 0
  let L3 := iteratedFDeriv ℝ 3 f 0
  -- Taylor bound in iteratedFDeriv notation
  have htaylor (v : V2) (hv : ‖v‖ < rT) :
      |f v - (f 0 + L1 (fun _ => v) + (1 / 2 : ℝ) * L2 (fun _ => v) +
        (1 / 6 : ℝ) * L3 (fun _ => v))| ≤ CT * ‖v‖ ^ 4 / 24 := by
    have h := hT 0 v (by simpa using hrT) hv
    have hline1 : iteratedDeriv 1 (fun t : ℝ => f (t • v)) 0 =
        L1 (fun _ => v) := by
      have hfun : (fun t : ℝ => f (t • v)) = (fun q : ℝ => f (0 + q • v)) := by
        funext t; simp
      rw [hfun]
      simpa [L1] using analytic_line_deriv (g := f) (a := (0 : V2)) (v := v) (t := 0)
        (by simpa using han) 1
    have hline2 : iteratedDeriv 2 (fun t : ℝ => f (t • v)) 0 =
        L2 (fun _ => v) := by
      have hfun : (fun t : ℝ => f (t • v)) = (fun q : ℝ => f (0 + q • v)) := by
        funext t; simp
      rw [hfun]
      simpa [L2] using analytic_line_deriv (g := f) (a := (0 : V2)) (v := v) (t := 0)
        (by simpa using han) 2
    have hline3 : iteratedDeriv 3 (fun t : ℝ => f (t • v)) 0 =
        L3 (fun _ => v) := by
      have hfun : (fun t : ℝ => f (t • v)) = (fun q : ℝ => f (0 + q • v)) := by
        funext t; simp
      rw [hfun]
      simpa [L3] using analytic_line_deriv (g := f) (a := (0 : V2)) (v := v) (t := 0)
        (by simpa using han) 3
    dsimp only at h
    simp only [zero_add, zero_smul, one_smul, hline1, hline2, hline3, h0] at h
    have hrw : f v - (((f 0 + L1 (fun _ => v)) + (1 / 2 : ℝ) * L2 (fun _ => v)) +
        (1 / 6 : ℝ) * L3 (fun _ => v)) =
        f v - (L1 (fun _ => v) + L2 (fun _ => v) / 2 + L3 (fun _ => v) / 6) := by
      rw [h0]; ring
    rw [hrw]
    exact h
  -- Polynomial bound for every direction
  have hpoly_bound (v : V2) :
      ∀ᶠ t in 𝓝[>] (0 : ℝ),
        |L1 (fun _ => v) * t + (1 / 2 : ℝ) * L2 (fun _ => v) * t ^ 2 +
          (1 / 6 : ℝ) * L3 (fun _ => v) * t ^ 3| ≤
          K * ‖v‖ ^ 4 * t ^ 4 := by
    by_cases hv : v = 0
    · subst hv
      have h1 : L1 (fun _ : Fin 1 => (0 : V2)) = 0 := L1.map_zero
      have h2 : L2 (fun _ : Fin 2 => (0 : V2)) = 0 := L2.map_zero
      have h3 : L3 (fun _ : Fin 3 => (0 : V2)) = 0 := L3.map_zero
      simp [h1, h2, h3]
    · let ε : ℝ := min rT r / (2 * ‖v‖)
      have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hε : 0 < ε := by
        dsimp [ε]
        exact div_pos (lt_min hrT hr) (by positivity)
      filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hε), self_mem_nhdsWithin] with t ht htpos
      have htv_lt : ‖t • v‖ < min rT r := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos htpos]
        have h1 : t < min rT r / (2 * ‖v‖) := ht
        have ht0 : 0 < t := htpos
        have := (lt_div_iff₀ (by positivity : 0 < 2 * ‖v‖)).mp h1
        nlinarith [ht0, hnv]
      have htv_rT : ‖t • v‖ < rT := lt_of_lt_of_le htv_lt (min_le_left _ _)
      have htv_ball : t • v ∈ Metric.ball (0 : V2) r := by
        rw [Metric.mem_ball, dist_zero_right]
        exact lt_of_lt_of_le htv_lt (min_le_right _ _)
      have hqu := hquartic (t • v) htv_ball
      have hTt := htaylor (t • v) htv_rT
      have hP : L1 (fun _ => t • v) + (1 / 2 : ℝ) * L2 (fun _ => t • v) +
          (1 / 6 : ℝ) * L3 (fun _ => t • v) =
          L1 (fun _ => v) * t + (1 / 2 : ℝ) * L2 (fun _ => v) * t ^ 2 +
            (1 / 6 : ℝ) * L3 (fun _ => v) * t ^ 3 := by
        have hsmul1 : L1 (fun _ => t • v) = t • L1 (fun _ => v) := by
          simpa [L1] using (iteratedFDeriv ℝ 1 f 0).map_smul_univ
            (fun _ : Fin 1 => t) (fun _ : Fin 1 => v)
        have hsmul2 : L2 (fun _ => t • v) = t ^ 2 • L2 (fun _ => v) := by
          simpa [L2] using (iteratedFDeriv ℝ 2 f 0).map_smul_univ
            (fun _ : Fin 2 => t) (fun _ : Fin 2 => v)
        have hsmul3 : L3 (fun _ => t • v) = t ^ 3 • L3 (fun _ => v) := by
          simpa [L3] using (iteratedFDeriv ℝ 3 f 0).map_smul_univ
            (fun _ : Fin 3 => t) (fun _ : Fin 3 => v)
        rw [hsmul1, hsmul2, hsmul3]
        simp only [smul_eq_mul]
        ring
      have hf0eq : f (t • v) - (f 0 + L1 (fun _ => t • v) +
          (1 / 2 : ℝ) * L2 (fun _ => t • v) +
          (1 / 6 : ℝ) * L3 (fun _ => t • v)) =
          f (t • v) - (L1 (fun _ => v) * t +
            (1 / 2 : ℝ) * L2 (fun _ => v) * t ^ 2 +
            (1 / 6 : ℝ) * L3 (fun _ => v) * t ^ 3) := by
        rw [h0]
        simp only [zero_add]
        rw [hP]
      rw [hf0eq] at hTt
      have hnormtv : ‖t • v‖ = t * ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos htpos]
      have hqu' : |f (t • v)| ≤ C0 * (t * ‖v‖) ^ 4 := by simpa [hnormtv] using hqu
      have hTt' : |f (t • v) - (L1 (fun _ => v) * t +
            (1 / 2 : ℝ) * L2 (fun _ => v) * t ^ 2 +
            (1 / 6 : ℝ) * L3 (fun _ => v) * t ^ 3)| ≤
          CT * (t * ‖v‖) ^ 4 / 24 := by simpa [hnormtv] using hTt
      have htri : |L1 (fun _ => v) * t + (1 / 2 : ℝ) * L2 (fun _ => v) * t ^ 2 +
            (1 / 6 : ℝ) * L3 (fun _ => v) * t ^ 3| ≤
          |f (t • v)| + |f (t • v) - (L1 (fun _ => v) * t +
            (1 / 2 : ℝ) * L2 (fun _ => v) * t ^ 2 +
            (1 / 6 : ℝ) * L3 (fun _ => v) * t ^ 3)| := by
        have h := abs_sub (f (t • v))
          (L1 (fun _ => v) * t + (1 / 2 : ℝ) * L2 (fun _ => v) * t ^ 2 +
            (1 / 6 : ℝ) * L3 (fun _ => v) * t ^ 3)
        rw [abs_sub_comm] at h
        calc |L1 (fun _ => v) * t + (1 / 2 : ℝ) * L2 (fun _ => v) * t ^ 2 +
              (1 / 6 : ℝ) * L3 (fun _ => v) * t ^ 3|
            = |f (t • v) - (f (t • v) - (L1 (fun _ => v) * t +
                (1 / 2 : ℝ) * L2 (fun _ => v) * t ^ 2 +
                (1 / 6 : ℝ) * L3 (fun _ => v) * t ^ 3))| := by
              congr 1; ring
          _ ≤ |f (t • v)| + |f (t • v) - (L1 (fun _ => v) * t +
                (1 / 2 : ℝ) * L2 (fun _ => v) * t ^ 2 +
                (1 / 6 : ℝ) * L3 (fun _ => v) * t ^ 3)| := abs_sub _ _
      calc |L1 (fun _ => v) * t + (1 / 2 : ℝ) * L2 (fun _ => v) * t ^ 2 +
            (1 / 6 : ℝ) * L3 (fun _ => v) * t ^ 3|
          ≤ |f (t • v)| + |f (t • v) - (L1 (fun _ => v) * t +
              (1 / 2 : ℝ) * L2 (fun _ => v) * t ^ 2 +
              (1 / 6 : ℝ) * L3 (fun _ => v) * t ^ 3)| := htri
        _ ≤ C0 * (t * ‖v‖) ^ 4 + CT * (t * ‖v‖) ^ 4 / 24 := add_le_add hqu' hTt'
        _ = K * ‖v‖ ^ 4 * t ^ 4 := by dsimp [K]; ring
  have hdiag_all (v : V2) :
      L1 (fun _ => v) = 0 ∧ (1 / 2 : ℝ) * L2 (fun _ => v) = 0 ∧
        (1 / 6 : ℝ) * L3 (fun _ => v) = 0 := by
    have h := poly3_coeff_zero (A := 0) (B := L1 (fun _ => v))
      (C := (1 / 2 : ℝ) * L2 (fun _ => v))
      (D := (1 / 6 : ℝ) * L3 (fun _ => v))
      (K := K * ‖v‖ ^ 4) (by simpa [add_assoc] using hpoly_bound v)
    exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩
  have hdiag1 (v : V2) : L1 (fun _ => v) = 0 := (hdiag_all v).1
  have hdiag2 (v : V2) : L2 (fun _ => v) = 0 := by
    have h := (hdiag_all v).2.1
    linarith
  have hdiag3 (v : V2) : L3 (fun _ => v) = 0 := by
    have h := (hdiag_all v).2.2
    linarith
  -- k=1
  have hL1 : L1 = 0 := by
    have hx : L1 ![ex] = 0 := by rw [vec1_const]; exact hdiag1 ex
    have hy : L1 ![ey] = 0 := by rw [vec1_const]; exact hdiag1 ey
    apply ContinuousMultilinearMap.ext
    intro v
    have hv : v = ![v 0] := by funext i; fin_cases i <;> rfl
    rw [hv, ml1_expand L1 (v 0)]
    change (v 0).1 * L1 ![ex] + (v 0).2 * L1 ![ey] = 0
    rw [hx, hy]
    ring
  -- k=2
  have hsym2 : L2 ![ex, ey] = L2 ![ey, ex] := by
    have h := swap_apply (n := 2) (f := f) han ![ex, ey] 0 1
    have hcomp : ![ex, ey] ∘ Equiv.swap (0 : Fin 2) 1 = ![ey, ex] := by
      funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
    simpa [L2, hcomp] using h.symm
  have hL2 : L2 = 0 := by
    have hxx : L2 ![ex, ex] = 0 := by rw [vec2_const]; exact hdiag2 ex
    have hyy : L2 ![ey, ey] = 0 := by rw [vec2_const]; exact hdiag2 ey
    have hsum : L2 ![ex, ex] + L2 ![ex, ey] + L2 ![ey, ex] + L2 ![ey, ey] = 0 := by
      have h11 := hdiag2 (1, 1)
      have hexp := ml2_expand L2 ((1 : ℝ), (1 : ℝ)) ((1 : ℝ), (1 : ℝ))
      have hLHS : L2 ![((1 : ℝ), (1 : ℝ)), ((1 : ℝ), (1 : ℝ))] = 0 := by
        rw [vec2_const]; exact h11
      rw [hexp] at hLHS
      simpa [V2, ex, ey] using hLHS
    have hxy : L2 ![ex, ey] = 0 := by nlinarith
    have hyx : L2 ![ey, ex] = 0 := by rw [← hsym2]; exact hxy
    apply ContinuousMultilinearMap.ext
    intro v
    have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
    rw [hv, ml2_expand L2 (v 0) (v 1)]
    simp only [hxx, hxy, hyx, hyy, mul_zero, add_zero, zero_apply]
  -- k=3
  have hL3 : L3 = 0 := by
    have hxxx : L3 ![ex, ex, ex] = 0 := by rw [vec3_const]; exact hdiag3 ex
    have hyyy : L3 ![ey, ey, ey] = 0 := by rw [vec3_const]; exact hdiag3 ey
    -- symmetry relations
    have hsym_xxy_xyx : L3 ![ex, ex, ey] = L3 ![ex, ey, ex] := by
      have h := swap_apply (n := 3) (f := f) han ![ex, ex, ey] 1 2
      have hcomp : ![ex, ex, ey] ∘ Equiv.swap (1 : Fin 3) 2 = ![ex, ey, ex] := by
        funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
      simpa [L3, hcomp] using h.symm
    have hsym_xxy_yxx : L3 ![ex, ex, ey] = L3 ![ey, ex, ex] := by
      have h := swap_apply (n := 3) (f := f) han ![ex, ex, ey] 0 2
      have hcomp : ![ex, ex, ey] ∘ Equiv.swap (0 : Fin 3) 2 = ![ey, ex, ex] := by
        funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
      simpa [L3, hcomp] using h.symm
    have hsym_xyy_yxy : L3 ![ex, ey, ey] = L3 ![ey, ex, ey] := by
      have h := swap_apply (n := 3) (f := f) han ![ex, ey, ey] 0 1
      have hcomp : ![ex, ey, ey] ∘ Equiv.swap (0 : Fin 3) 1 = ![ey, ex, ey] := by
        funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
      simpa [L3, hcomp] using h.symm
    have hsym_xyy_yyx : L3 ![ex, ey, ey] = L3 ![ey, ey, ex] := by
      have h := swap_apply (n := 3) (f := f) han ![ex, ey, ey] 0 2
      have hcomp : ![ex, ey, ey] ∘ Equiv.swap (0 : Fin 3) 2 = ![ey, ey, ex] := by
        funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
      simpa [L3, hcomp] using h.symm
    -- evaluate diagonal at (1,1) and (1,-1)
    have hsum11 : L3 ![ex, ex, ex] + L3 ![ex, ex, ey] + L3 ![ex, ey, ex] +
        L3 ![ex, ey, ey] + L3 ![ey, ex, ex] + L3 ![ey, ex, ey] +
        L3 ![ey, ey, ex] + L3 ![ey, ey, ey] = 0 := by
      have h11 := hdiag3 (1, 1)
      have hexp := ml3_expand L3 ((1 : ℝ), (1 : ℝ)) ((1 : ℝ), (1 : ℝ)) ((1 : ℝ), (1 : ℝ))
      have hLHS : L3 ![((1 : ℝ), (1 : ℝ)), ((1 : ℝ), (1 : ℝ)),
          ((1 : ℝ), (1 : ℝ))] = 0 := by
        rw [vec3_const]; exact h11
      rw [hexp] at hLHS
      simpa [V2, ex, ey] using hLHS
    have hsum1m : L3 ![ex, ex, ex] - L3 ![ex, ex, ey] - L3 ![ex, ey, ex] +
        L3 ![ex, ey, ey] - L3 ![ey, ex, ex] + L3 ![ey, ex, ey] +
        L3 ![ey, ey, ex] - L3 ![ey, ey, ey] = 0 := by
      have h1m := hdiag3 (1, -1)
      have hLHS : L3 ![((1 : ℝ), (-1 : ℝ)), ((1 : ℝ), (-1 : ℝ)),
          ((1 : ℝ), (-1 : ℝ))] = 0 := by
        rw [vec3_const]; exact h1m
      have hexp' := ml3_expand L3 ((1 : ℝ), (-1 : ℝ)) ((1 : ℝ), (-1 : ℝ)) ((1 : ℝ), (-1 : ℝ))
      rw [hexp'] at hLHS
      -- simplify coefficients
      have hsimp : L3 ![ex, ex, ex] - L3 ![ex, ex, ey] - L3 ![ex, ey, ex] +
          L3 ![ex, ey, ey] - L3 ![ey, ex, ex] + L3 ![ey, ex, ey] +
          L3 ![ey, ey, ex] - L3 ![ey, ey, ey] =
          (1 : ℝ)*1*1*L3 ![ex, ex, ex] + 1*1*(-1)*L3 ![ex, ex, ey] +
          1*(-1)*1*L3 ![ex, ey, ex] + 1*(-1)*(-1)*L3 ![ex, ey, ey] +
          (-1)*1*1*L3 ![ey, ex, ex] + (-1)*1*(-1)*L3 ![ey, ex, ey] +
          (-1)*(-1)*1*L3 ![ey, ey, ex] + (-1)*(-1)*(-1)*L3 ![ey, ey, ey] := by ring
      rw [hsimp]
      simpa [V2, ex, ey] using hLHS
    -- solve for canonical values using symmetry
    have hcan1 : L3 ![ex, ey, ex] = L3 ![ex, ex, ey] := hsym_xxy_xyx.symm
    have hcan2 : L3 ![ey, ex, ex] = L3 ![ex, ex, ey] := hsym_xxy_yxx.symm
    have hcan3 : L3 ![ey, ex, ey] = L3 ![ex, ey, ey] := hsym_xyy_yxy.symm
    have hcan4 : L3 ![ey, ey, ex] = L3 ![ex, ey, ey] := hsym_xyy_yyx.symm
    rw [hcan1, hcan2, hcan3, hcan4, hxxx, hyyy] at hsum11 hsum1m
    have hxxy : L3 ![ex, ex, ey] = 0 := by linarith
    have hxyy : L3 ![ex, ey, ey] = 0 := by linarith
    have h_xyx : L3 ![ex, ey, ex] = 0 := by rw [hcan1]; exact hxxy
    have h_yxx : L3 ![ey, ex, ex] = 0 := by rw [hcan2]; exact hxxy
    have h_yxy : L3 ![ey, ex, ey] = 0 := by rw [hcan3]; exact hxyy
    have h_yyx : L3 ![ey, ey, ex] = 0 := by rw [hcan4]; exact hxyy
    apply ContinuousMultilinearMap.ext
    intro v
    have hv : v = ![v 0, v 1, v 2] := by funext i; fin_cases i <;> rfl
    rw [hv, ml3_expand L3 (v 0) (v 1) (v 2)]
    simp only [hxxx, hxxy, h_xyx, hxyy, h_yxx, h_yxy, h_yyx, hyyy, mul_zero, add_zero,
      zero_apply]
  exact ⟨hL1, hL2, hL3⟩

end Sphere.Proofs.M528Work.M2V
