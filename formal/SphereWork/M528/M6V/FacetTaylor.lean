import SphereWork.M528.Kernel.VertexSignQuant
import SphereWork.M528.M2V.PlaneRemainder
import SphereWork.M528.M8.PlaneDeriv
import SphereWork.M528.M2V.PlaneSliceBound
import SphereWork.M528.M3Inv.QuantInv
import SphereWork.M528.M3Inv.SlackCoordinates
import SphereWork.M528.M2WindowBase
import SphereWork.M528.M2V.PlaneJoint
import SphereWork.M528.M2V.QuarticDerivBound
import Mathlib.Analysis.Calculus.MeanValue
set_option maxHeartbeats 4000000
noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set
namespace Sphere.Proofs.M528Work.M6V
open Sphere Sphere.Tasks
open Sphere.Proofs.M527Work
open Sphere.Proofs.M528Work.M2V
open Sphere.Proofs.M528Work.M8

private abbrev V2 := ℝ × ℝ

/-- Facet energy in `M526Work.reducedEnergy` normal form. -/
noncomputable def facetE (s : ℝ) (p : Facet) : ℝ :=
  Sphere.Proofs.M526Work.reducedEnergy s (codeM + p.1, facetPoint p.2.1 p.2.2)

lemma facetE_eq_facetEnergy (s : ℝ) (p : Facet) : facetE s p = facetEnergy s p := by
  unfold facetE facetEnergy
  rw [Sphere.Proofs.M527Work.liftBase_apply, Sphere.Proofs.M527Work.facetLift_apply]
  rfl

lemma facetE_eq_facetEnergy' (s : ℝ) (p : Facet) : facetEnergy s p = facetE s p :=
  (facetE_eq_facetEnergy s p).symm

lemma facetE_decomp (s δ : ℝ) (w : V2) :
    facetE s (δ, w) =
      Sphere.Proofs.M526Work.reducedEnergy s (codeM + δ, 0) +
        planeQ s (codeM + δ) w + planeR s (codeM + δ) w := by
  simp only [facetE, planeQ, planeR, planeCoordCLM_apply]
  ring

private lemma coord_abs_le_norm (u : V2) : |u.1| ≤ ‖u‖ ∧ |u.2| ≤ ‖u‖ := by
  have h : ‖u‖ = max |u.1| |u.2| := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  rw [h]
  exact ⟨le_max_left _ _, le_max_right _ _⟩

private lemma planeQ_diff (s m : ℝ) (u : V2) : DifferentiableAt ℝ (planeQ s m) u := by
  rw [show planeQ s m = fun v : V2 =>
    sevenCoef 2 s m / 6 * ((-v.1 - v.2) ^ 2 + v.1 ^ 2 + v.2 ^ 2)
      + sevenCoef 3 s m / 2 * ((-v.1 - v.2) * v.1 * v.2) from funext (planeQ_eq_formula s m)]
  fun_prop

private lemma fderiv_planeQ_dir1 (s m x y : ℝ) :
    fderiv ℝ (planeQ s m) (x, y) (1, 0) =
      sevenCoef 2 s m / 6 * (4 * x + 2 * y)
        + sevenCoef 3 s m / 2 * (-(2 * x * y + y ^ 2)) := by
  have hdiff := planeQ_diff s m (x, y)
  have hline : HasDerivAt (fun t : ℝ => ((x, y) : V2) + t • ((1, 0) : V2)) ((1, 0) : V2) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const ((1, 0) : V2)).const_add ((x, y) : V2)
    simpa using h
  have hfd : HasFDerivAt (planeQ s m) (fderiv ℝ (planeQ s m) (x, y)) ((x, y) + (0:ℝ) • ((1,0):V2)) := by
    simpa using hdiff.hasFDerivAt
  have hcomp := hfd.comp_hasDerivAt 0 hline
  have hcomp' : HasDerivAt (fun t : ℝ => planeQ s m ((x, y) + t • ((1, 0) : V2)))
      ((fderiv ℝ (planeQ s m) (x, y)) (1, 0)) 0 := by
    simpa [Function.comp_def] using hcomp
  have hfun : (fun t : ℝ => planeQ s m ((x, y) + t • ((1, 0) : V2))) =
      fun t : ℝ => planeQ s m (x + t, y) := by
    funext t; congr 1; ext <;> simp [Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul]
  rw [hfun] at hcomp'
  exact hcomp'.unique (hasDerivAt_planeQ_x s m x y)

private lemma fderiv_planeQ_dir2 (s m x y : ℝ) :
    fderiv ℝ (planeQ s m) (x, y) (0, 1) =
      sevenCoef 2 s m / 6 * (2 * x + 4 * y)
        + sevenCoef 3 s m / 2 * (-(x ^ 2 + 2 * x * y)) := by
  have hdiff := planeQ_diff s m (x, y)
  have hline : HasDerivAt (fun t : ℝ => ((x, y) : V2) + t • ((0, 1) : V2)) ((0, 1) : V2) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const ((0, 1) : V2)).const_add ((x, y) : V2)
    simpa using h
  have hfd : HasFDerivAt (planeQ s m) (fderiv ℝ (planeQ s m) (x, y)) ((x, y) + (0:ℝ) • ((0,1):V2)) := by
    simpa using hdiff.hasFDerivAt
  have hcomp := hfd.comp_hasDerivAt 0 hline
  have hcomp' : HasDerivAt (fun t : ℝ => planeQ s m ((x, y) + t • ((0, 1) : V2)))
      ((fderiv ℝ (planeQ s m) (x, y)) (0, 1)) 0 := by
    simpa [Function.comp_def] using hcomp
  have hfun : (fun t : ℝ => planeQ s m ((x, y) + t • ((0, 1) : V2))) =
      fun t : ℝ => planeQ s m (x, y + t) := by
    funext t; congr 1; ext <;> simp [Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul]
  rw [hfun] at hcomp'
  exact hcomp'.unique (hasDerivAt_planeQ_y s m x y)

lemma fderiv_planeQ_apply (s m : ℝ) (u Δ : V2) :
    fderiv ℝ (planeQ s m) u Δ =
      Δ.1 * (sevenCoef 2 s m / 6 * (4 * u.1 + 2 * u.2)
        + sevenCoef 3 s m / 2 * (-(2 * u.1 * u.2 + u.2 ^ 2)))
      + Δ.2 * (sevenCoef 2 s m / 6 * (2 * u.1 + 4 * u.2)
        + sevenCoef 3 s m / 2 * (-(u.1 ^ 2 + 2 * u.1 * u.2))) := by
  have hdecomp : Δ = Δ.1 • ((1, 0) : V2) + Δ.2 • ((0, 1) : V2) := by
    ext <;> simp [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  conv_lhs => rw [hdecomp]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [fderiv_planeQ_dir1, fderiv_planeQ_dir2]

private lemma abs_sq_mul_le_cube (a b R : ℝ) (ha : |a| ≤ R) (hb : |b| ≤ R) (hR : 0 ≤ R) :
    |a ^ 2 * b| ≤ R ^ 3 := by
  rw [abs_mul, abs_pow]
  calc |a| ^ 2 * |b| ≤ R ^ 2 * R := by gcongr
    _ = R ^ 3 := by ring

private lemma abs_sq_mul_le (a b R S : ℝ) (ha : |a| ≤ R) (hb : |b| ≤ S)
    (hR : 0 ≤ R) (hS : 0 ≤ S) : |a ^ 2 * b| ≤ R ^ 2 * S := by
  rw [abs_mul, abs_pow]
  gcongr

private lemma abs_two_mul_mul_mul_le (a b c R S : ℝ) (ha : |a| ≤ R) (hb : |b| ≤ R)
    (hc : |c| ≤ S) (hR : 0 ≤ R) (hS : 0 ≤ S) :
    |2 * a * b * c| ≤ 2 * R ^ 2 * S := by
  calc |2 * a * b * c| = 2 * |a| * |b| * |c| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    _ = 2 * (|a| * |b|) * |c| := by ring
    _ ≤ 2 * (R * R) * S := by
        have h1 : |a| * |b| ≤ R * R := mul_le_mul ha hb (abs_nonneg b) hR
        gcongr
    _ = 2 * R ^ 2 * S := by ring

lemma planeQ_taylor2_bound (s m : ℝ) (u Δ : V2) :
    |planeQ s m (u + Δ) - planeQ s m u - fderiv ℝ (planeQ s m) u Δ|
      ≤ 8 * (|sevenCoef 2 s m| + |sevenCoef 3 s m| * (‖u‖ + ‖Δ‖)) * ‖Δ‖ ^ 2 := by
  rw [fderiv_planeQ_apply]
  have hformula : planeQ s m (u + Δ) - planeQ s m u -
      (Δ.1 * (sevenCoef 2 s m / 6 * (4 * u.1 + 2 * u.2)
          + sevenCoef 3 s m / 2 * (-(2 * u.1 * u.2 + u.2 ^ 2))) +
        Δ.2 * (sevenCoef 2 s m / 6 * (2 * u.1 + 4 * u.2)
          + sevenCoef 3 s m / 2 * (-(u.1 ^ 2 + 2 * u.1 * u.2)))) =
      sevenCoef 2 s m / 6 * (2 * (Δ.1 ^ 2 + Δ.1 * Δ.2 + Δ.2 ^ 2))
        + sevenCoef 3 s m / 2 * (-(Δ.1 ^ 2 * Δ.2 + Δ.1 ^ 2 * u.2 + Δ.1 * Δ.2 ^ 2
          + 2 * Δ.1 * Δ.2 * u.1 + 2 * Δ.1 * Δ.2 * u.2 + Δ.2 ^ 2 * u.1)) := by
    simp only [planeQ_eq_formula, Prod.fst_add, Prod.snd_add]
    ring
  rw [hformula]
  obtain ⟨hxu, hyu⟩ := coord_abs_le_norm u
  obtain ⟨hxa, hxb⟩ := coord_abs_le_norm Δ
  have hunn : 0 ≤ ‖u‖ := norm_nonneg u
  have hdnn : 0 ≤ ‖Δ‖ := norm_nonneg Δ
  set x := u.1
  set y := u.2
  set a := Δ.1
  set b := Δ.2
  set A := sevenCoef 2 s m
  set B := sevenCoef 3 s m
  set U := ‖u‖
  set R := ‖Δ‖
  have hA : |A / 6 * (2 * (a ^ 2 + a * b + b ^ 2))| ≤ |A| * R ^ 2 := by
    have hp : |a ^ 2 + a * b + b ^ 2| ≤ 3 * R ^ 2 := by
      have h1 : |a ^ 2| ≤ R ^ 2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg a) hxa 2
      have h2 : |a * b| ≤ R ^ 2 := by
        rw [abs_mul]; have := mul_le_mul hxa hxb (abs_nonneg b) hdnn; nlinarith
      have h3 : |b ^ 2| ≤ R ^ 2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg b) hxb 2
      have t1 := abs_add_le (a ^ 2 + a * b) (b ^ 2)
      have t2 := abs_add_le (a ^ 2) (a * b)
      linarith
    have h2 : |(2 : ℝ) * (a ^ 2 + a * b + b ^ 2)| = 2 * |a ^ 2 + a * b + b ^ 2| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 6), h2]
    calc |A| / 6 * (2 * |a ^ 2 + a * b + b ^ 2|)
        ≤ |A| / 6 * (2 * (3 * R ^ 2)) := by gcongr
      _ = |A| * R ^ 2 := by ring
  have hB : |B / 2 * (-(a ^ 2 * b + a ^ 2 * y + a * b ^ 2
          + 2 * a * b * x + 2 * a * b * y + b ^ 2 * x))|
      ≤ 4 * |B| * (U + R) * R ^ 2 := by
    have hpoly : |a ^ 2 * b + a ^ 2 * y + a * b ^ 2
          + 2 * a * b * x + 2 * a * b * y + b ^ 2 * x|
        ≤ 8 * (U + R) * R ^ 2 := by
      have h1 : |a ^ 2 * b| ≤ R ^ 3 := abs_sq_mul_le_cube a b R hxa hxb hdnn
      have h2 : |a ^ 2 * y| ≤ R ^ 2 * U := abs_sq_mul_le a y R U hxa hyu hdnn hunn
      have h3 : |a * b ^ 2| ≤ R ^ 3 := by
        calc |a * b ^ 2| = |b ^ 2 * a| := by rw [mul_comm]
          _ ≤ R ^ 3 := abs_sq_mul_le_cube b a R hxb hxa hdnn
      have h4 : |2 * a * b * x| ≤ 2 * R ^ 2 * U := abs_two_mul_mul_mul_le a b x R U hxa hxb hxu hdnn hunn
      have h5 : |2 * a * b * y| ≤ 2 * R ^ 2 * U := abs_two_mul_mul_mul_le a b y R U hxa hxb hyu hdnn hunn
      have h6 : |b ^ 2 * x| ≤ R ^ 2 * U := abs_sq_mul_le b x R U hxb hxu hdnn hunn
      have t1 := abs_add_le (a ^ 2 * b + a ^ 2 * y + a * b ^ 2 + 2 * a * b * x + 2 * a * b * y) (b ^ 2 * x)
      have t2 := abs_add_le (a ^ 2 * b + a ^ 2 * y + a * b ^ 2 + 2 * a * b * x) (2 * a * b * y)
      have t3 := abs_add_le (a ^ 2 * b + a ^ 2 * y + a * b ^ 2) (2 * a * b * x)
      have t4 := abs_add_le (a ^ 2 * b + a ^ 2 * y) (a * b ^ 2)
      have t5 := abs_add_le (a ^ 2 * b) (a ^ 2 * y)
      have hcube : R ^ 3 = R ^ 2 * R := by ring
      nlinarith [t1, t2, t3, t4, t5, h1, h2, h3, h4, h5, h6, hunn, hdnn]
    rw [abs_mul, abs_neg, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    calc |B| / 2 * |a ^ 2 * b + a ^ 2 * y + a * b ^ 2
            + 2 * a * b * x + 2 * a * b * y + b ^ 2 * x|
        ≤ |B| / 2 * (8 * (U + R) * R ^ 2) := by gcongr
      _ = 4 * |B| * (U + R) * R ^ 2 := by ring
  have htri := abs_add_le
    (A / 6 * (2 * (a ^ 2 + a * b + b ^ 2)))
    (B / 2 * (-(a ^ 2 * b + a ^ 2 * y + a * b ^ 2
          + 2 * a * b * x + 2 * a * b * y + b ^ 2 * x)))
  have hA' : |A| * R ^ 2 ≤ 8 * |A| * R ^ 2 := by
    have := abs_nonneg A; have := sq_nonneg R; nlinarith
  have hB' : 4 * |B| * (U + R) * R ^ 2 ≤ 8 * |B| * (U + R) * R ^ 2 := by
    have hBnn := abs_nonneg B
    have hUR : 0 ≤ (U + R) * R ^ 2 := mul_nonneg (add_nonneg hunn hdnn) (sq_nonneg R)
    nlinarith
  have hAB : 8 * |A| * R ^ 2 + 8 * |B| * (U + R) * R ^ 2 =
      8 * (|A| + |B| * (U + R)) * R ^ 2 := by ring
  linarith [htri, hA, hB, hA', hB', hAB]

/-- Linear bound for `sevenCoef 2` near the critical parameter. -/
lemma sevenCoef2_linear_bound (hM523 : M523) :
    ∃ r > 0, ∃ C > 0, ∀ s m : ℝ,
      |s - sevenThreshold| < r → |m - codeM| < r →
        |sevenCoef 2 s m| ≤ C * (|s - sevenThreshold| + |m - codeM|) := by
  have hs7 : sevenThreshold ≠ 0 := (sevenThreshold_pos hM523).ne'
  have hF : AnalyticAt ℝ (fun q : Sphere.Proofs.M528Work.P2 => sevenCoef 2 q.1 q.2)
      (sevenThreshold, codeM) := Sphere.Proofs.M528Work.sevenCoef_joint_analytic 2 hs7
  have hF2 : ContDiffAt ℝ 2 (fun q : Sphere.Proofs.M528Work.P2 => sevenCoef 2 q.1 q.2)
      (sevenThreshold, codeM) := hF.contDiffAt (n := 2)
  obtain ⟨r1, hr1, M1, hM1, hlip⟩ := Sphere.Proofs.M528Work.M3Inv.fderiv_sub_const_le hF2
  let C1 : ℝ := ‖fderiv ℝ (fun q : Sphere.Proofs.M528Work.P2 => sevenCoef 2 q.1 q.2)
      (sevenThreshold, codeM)‖ + M1 * r1 + 1
  have hC1pos : 0 < C1 := by
    have := norm_nonneg (fderiv ℝ (fun q : Sphere.Proofs.M528Work.P2 => sevenCoef 2 q.1 q.2)
      (sevenThreshold, codeM))
    have := mul_pos hM1 hr1
    dsimp [C1]; linarith
  let r : ℝ := min (r1 / 2) 1
  have hr : 0 < r := by dsimp [r]; exact lt_min (half_pos hr1) one_pos
  refine ⟨r, hr, C1, hC1pos, fun s m hs hm => ?_⟩
  let a : Sphere.Proofs.M528Work.P2 := (sevenThreshold, codeM)
  let x : Sphere.Proofs.M528Work.P2 := (s, m)
  have hxnorm : ‖x - a‖ < r1 := by
    have h1 : ‖x - a‖ = max |s - sevenThreshold| |m - codeM| := by
      simp [x, a, Prod.norm_def, Real.norm_eq_abs]
    rw [h1]
    have hs' : |s - sevenThreshold| < r1 := lt_of_lt_of_le hs (by
      have := min_le_left (r1 / 2) 1; linarith [hr1])
    have hm' : |m - codeM| < r1 := lt_of_lt_of_le hm (by
      have := min_le_left (r1 / 2) 1; linarith [hr1])
    exact max_lt hs' hm'
  have hdiff : ∀ y ∈ Metric.closedBall a ‖x - a‖,
      DifferentiableAt ℝ (fun q : Sphere.Proofs.M528Work.P2 => sevenCoef 2 q.1 q.2) y := by
    intro y hy
    have hy' : ‖y - a‖ < r1 := by
      have := Metric.mem_closedBall.mp hy
      rw [dist_eq_norm] at this
      exact lt_of_le_of_lt this hxnorm
    exact (hlip y hy').1.differentiableAt (by simp)
  have hbound : ∀ y ∈ Metric.closedBall a ‖x - a‖,
      ‖fderiv ℝ (fun q : Sphere.Proofs.M528Work.P2 => sevenCoef 2 q.1 q.2) y‖ ≤ C1 := by
    intro y hy
    have hy' : ‖y - a‖ < r1 := by
      have := Metric.mem_closedBall.mp hy
      rw [dist_eq_norm] at this
      exact lt_of_le_of_lt this hxnorm
    have hb := (hlip y hy').2
    have h1 : ‖fderiv ℝ (fun q : Sphere.Proofs.M528Work.P2 => sevenCoef 2 q.1 q.2) y‖ ≤
        ‖fderiv ℝ (fun q : Sphere.Proofs.M528Work.P2 => sevenCoef 2 q.1 q.2) a‖ +
          M1 * ‖y - a‖ := by
      have htri := norm_add_le (fderiv ℝ (fun q : Sphere.Proofs.M528Work.P2 => sevenCoef 2 q.1 q.2) a)
        (fderiv ℝ (fun q : Sphere.Proofs.M528Work.P2 => sevenCoef 2 q.1 q.2) y -
          fderiv ℝ (fun q : Sphere.Proofs.M528Work.P2 => sevenCoef 2 q.1 q.2) a)
      have heq : fderiv ℝ (fun q : Sphere.Proofs.M528Work.P2 => sevenCoef 2 q.1 q.2) a +
          (fderiv ℝ (fun q : Sphere.Proofs.M528Work.P2 => sevenCoef 2 q.1 q.2) y -
            fderiv ℝ (fun q : Sphere.Proofs.M528Work.P2 => sevenCoef 2 q.1 q.2) a) =
          fderiv ℝ (fun q : Sphere.Proofs.M528Work.P2 => sevenCoef 2 q.1 q.2) y := by abel
      rw [heq] at htri
      linarith
    have hyr : ‖y - a‖ ≤ r1 := le_of_lt hy'
    have h2 := mul_le_mul_of_nonneg_left hyr hM1.le
    have hC1eq : C1 = ‖fderiv ℝ (fun q : Sphere.Proofs.M528Work.P2 => sevenCoef 2 q.1 q.2) a‖ +
        M1 * r1 + 1 := rfl
    linarith
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
    (f := fun q : Sphere.Proofs.M528Work.P2 => sevenCoef 2 q.1 q.2)
    (s := Metric.closedBall a ‖x - a‖) (x := a) (y := x) (C := C1)
    hdiff hbound (convex_closedBall a ‖x - a‖) (by simp) (by simp [Metric.mem_closedBall, dist_eq_norm])
  have hmv' : ‖sevenCoef 2 s m - sevenCoef 2 sevenThreshold codeM‖ ≤ C1 * ‖x - a‖ := by
    simpa [x, a] using hmv
  have hFa : sevenCoef 2 sevenThreshold codeM = 0 :=
    Sphere.Proofs.M528Work.sevenCoef_two_threshold_zero hM523
  rw [hFa, sub_zero] at hmv'
  have hxnormle : ‖x - a‖ ≤ |s - sevenThreshold| + |m - codeM| := by
    have h1 : ‖x - a‖ = max |s - sevenThreshold| |m - codeM| := by
      simp [x, a, Prod.norm_def, Real.norm_eq_abs]
    rw [h1]
    exact max_le (by linarith [abs_nonneg (m - codeM)]) (by linarith [abs_nonneg (s - sevenThreshold)])
  have hnon : 0 ≤ |s - sevenThreshold| + |m - codeM| := by positivity
  calc |sevenCoef 2 s m| = ‖(fun q : Sphere.Proofs.M528Work.P2 => sevenCoef 2 q.1 q.2) x‖ := by
        rw [Real.norm_eq_abs]
    _ ≤ C1 * ‖x - a‖ := hmv'
    _ ≤ C1 * (|s - sevenThreshold| + |m - codeM|) :=
        mul_le_mul_of_nonneg_left hxnormle hC1pos.le

/-- Uniform bound for `sevenCoef 3` near the critical parameter. -/
lemma sevenCoef3_bound (hM523 : M523) :
    ∃ r > 0, ∃ C > 0, ∀ s m : ℝ,
      |s - sevenThreshold| < r → |m - codeM| < r → |sevenCoef 3 s m| ≤ C := by
  have hs7 : sevenThreshold ≠ 0 := (sevenThreshold_pos hM523).ne'
  have hF : AnalyticAt ℝ (fun q : Sphere.Proofs.M528Work.P2 => sevenCoef 3 q.1 q.2)
      (sevenThreshold, codeM) := Sphere.Proofs.M528Work.sevenCoef_joint_analytic 3 hs7
  obtain ⟨r, hr, hcont⟩ := Metric.continuousAt_iff.mp hF.continuousAt 1 one_pos
  refine ⟨r, hr, |sevenCoef 3 sevenThreshold codeM| + 1, by positivity, fun s m hs hm => ?_⟩
  let a : Sphere.Proofs.M528Work.P2 := (sevenThreshold, codeM)
  let x : Sphere.Proofs.M528Work.P2 := (s, m)
  have hdist : dist x a < r := by
    have h1 : dist x a = max |s - sevenThreshold| |m - codeM| := by
      simp [x, a, dist_eq_norm, Prod.norm_def, Real.norm_eq_abs]
    rw [h1]; exact max_lt hs hm
  have h := hcont hdist
  rw [Real.dist_eq] at h
  have h' : |sevenCoef 3 s m - sevenCoef 3 sevenThreshold codeM| < 1 := by
    simpa [x, a] using h
  have := abs_sub_abs_le_abs_sub (sevenCoef 3 s m) (sevenCoef 3 sevenThreshold codeM)
  have := (abs_le.mp (le_of_lt h')).2
  have h2 := (abs_le.mp (le_of_lt h')).1
  linarith [abs_nonneg (sevenCoef 3 sevenThreshold codeM)]


/-- Differentiability of `planeR` on a uniform ball around the critical parameter. -/
lemma planeR_differentiable_ball (hM523 : M523) :
    ∃ r > 0, ∀ (s m : ℝ) (u : V2), |s - sevenThreshold| < r → |m - codeM| < r → ‖u‖ < r →
      DifferentiableAt ℝ (planeR s m) u := by
  obtain ⟨rJ, hrJ, hAnJ⟩ := Metric.eventually_nhds_iff_ball.mp
    (jointR_analytic hM523).eventually_analyticAt
  refine ⟨rJ / 4, by positivity, fun s m u hs hm hu => ?_⟩
  let q0 : Q4 := (sevenThreshold, codeM, (0 : V2))
  let p0 : Q4 := (s, m, (0 : V2))
  let shiftV : V2 →L[ℝ] Q4 :=
    (0 : V2 →L[ℝ] ℝ).prod ((0 : V2 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ V2))
  have hshift : ∀ w : V2, shiftV w = (0, (0, w)) := by
    intro w; ext <;> simp [shiftV]
  have hq : p0 + shiftV u = (s, m, u) := by
    ext <;> simp [p0, hshift]
  have hdist : dist (s, m, u) q0 < rJ := by
    rw [dist_eq_norm]
    have hnorm : ‖((s, m, u) : Q4) - q0‖ =
        max |s - sevenThreshold| (max |m - codeM| ‖u‖) := by
      simp [q0, Prod.norm_def, Real.norm_eq_abs]
    rw [hnorm]
    refine max_lt (by linarith) (max_lt (by linarith) (by linarith))
  have hAn := analyticAt_comp_affine (x := u) (p0 := p0) (L := shiftV) (by
    rw [hq]
    exact hAnJ (s, m, u) (by rw [Metric.mem_ball, dist_eq_norm]; exact hdist))
  have hfun : (fun w : V2 => jointR (p0 + shiftV w)) = fun w : V2 => planeR s m w := by
    funext w
    simp [jointR, p0, hshift]
  rw [hfun] at hAn
  exact hAn.differentiableAt

/-- Quantitative second-order Taylor bound for the quartic remainder `planeR`. -/
lemma planeR_taylor2_bound (hM523 : M523) :
    ∃ r > 0, ∃ C > 0, ∀ (s m : ℝ) (u Δ : V2),
      |s - sevenThreshold| < r → |m - codeM| < r → ‖u‖ < r → ‖Δ‖ < r →
      0 < m → m < 1 / 4 →
      |planeR s m (u + Δ) - planeR s m u - fderiv ℝ (planeR s m) u Δ|
        ≤ C * (‖u‖ + ‖Δ‖) ^ 3 * ‖Δ‖ := by
  obtain ⟨rQ, CQ, hrQ, hCQ, hquartic⟩ := planeR_quartic hM523
  obtain ⟨rF, R0, CF, hrF, hR0, hCF, hfderiv⟩ := planeR_fderiv_bound_uniform hM523
  obtain ⟨rD, hrD, hdiffD⟩ := planeR_differentiable_ball hM523
  let r : ℝ := min (min (rQ / 2) (rF / 2)) (min (rD / 4) (R0 / 4))
  have hr : 0 < r := by
    dsimp [r]
    exact lt_min (lt_min (half_pos hrQ) (half_pos hrF)) (lt_min (div_pos hrD (by norm_num)) (div_pos hR0 (by norm_num)))
  refine ⟨r, hr, 2 * CF + 1, by positivity, fun s m u Δ hs hm hu hΔ hm0 hmq => ?_⟩
  have hrQle : r ≤ rQ := by
    dsimp [r]
    exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (by linarith [hrQ]))
  have hrFle : r ≤ rF := by
    dsimp [r]
    exact le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (by linarith [hrF]))
  have hrDle : r ≤ rD / 4 := by
    dsimp [r]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hrR0le : r ≤ R0 / 4 := by
    dsimp [r]
    exact le_trans (min_le_right _ _) (min_le_right _ _)
  have hsQ : |s - sevenThreshold| < rQ := lt_of_lt_of_le hs hrQle
  have hmQ : |m - codeM| < rQ := lt_of_lt_of_le hm hrQle
  have hsF : |s - sevenThreshold| < rF := lt_of_lt_of_le hs hrFle
  have hmF : |m - codeM| < rF := lt_of_lt_of_le hm hrFle
  let R : ℝ := ‖u‖ + ‖Δ‖
  have hRnon : 0 ≤ R := by positivity
  have hu_mem : u ∈ Metric.closedBall (0 : V2) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp [R]; linarith [norm_nonneg Δ]
  have huΔ_mem : u + Δ ∈ Metric.closedBall (0 : V2) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_add_le u Δ
  have hsegsub : segment ℝ u (u + Δ) ⊆ Metric.closedBall (0 : V2) R :=
    (convex_closedBall (0 : V2) R).segment_subset hu_mem huΔ_mem
  have hR_lt_rD : R < rD := by
    have h1 : ‖u‖ < r := hu; have h2 : ‖Δ‖ < r := hΔ
    dsimp [R]; linarith [hrDle, hrD]
  have hR_le_R0 : R ≤ R0 := by
    have h1 : ‖u‖ < r := hu; have h2 : ‖Δ‖ < r := hΔ
    dsimp [R]; linarith [hrR0le, hR0]
  have hseg : ∀ y ∈ segment ℝ u (u + Δ), ‖y‖ < rD ∧ ‖y‖ ≤ R0 := by
    intro y hy
    have hyR : ‖y‖ ≤ R := by
      have hmem := hsegsub hy
      rwa [Metric.mem_closedBall, dist_zero_right] at hmem
    exact ⟨lt_of_le_of_lt hyR hR_lt_rD, le_trans hyR hR_le_R0⟩
  have hd : ∀ y ∈ segment ℝ u (u + Δ), DifferentiableAt ℝ (planeR s m) y := by
    intro y hy
    obtain ⟨h1, _⟩ := hseg y hy
    have hsD : |s - sevenThreshold| < rD := by linarith [hrDle, hrD]
    have hmD : |m - codeM| < rD := by linarith [hrDle, hrD]
    exact hdiffD s m y hsD hmD h1
  have hb : ∀ y ∈ segment ℝ u (u + Δ), ‖fderiv ℝ (planeR s m) y‖ ≤ CF * R ^ 3 := by
    intro y hy
    obtain ⟨_, h2⟩ := hseg y hy
    have hfy := hfderiv s m y hsF hmF h2
    have h3 : ‖y‖ ≤ R := by
      have hmem := hsegsub hy
      rwa [Metric.mem_closedBall, dist_zero_right] at hmem
    calc ‖fderiv ℝ (planeR s m) y‖ ≤ CF * ‖y‖ ^ 3 := hfy
      _ ≤ CF * R ^ 3 := by
          apply mul_le_mul_of_nonneg_left _ hCF.le
          exact pow_le_pow_left₀ (norm_nonneg y) h3 3
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
    (f := planeR s m) (s := segment ℝ u (u + Δ)) (x := u) (y := u + Δ) (C := CF * R ^ 3)
    hd hb (convex_segment u (u + Δ)) (left_mem_segment ℝ u (u + Δ))
    (right_mem_segment ℝ u (u + Δ))
  have hsub : u + Δ - u = Δ := by abel
  rw [hsub] at hmv
  have h1 : |planeR s m (u + Δ) - planeR s m u| ≤ CF * R ^ 3 * ‖Δ‖ := by
    rw [← Real.norm_eq_abs]; exact hmv
  have h2 : |fderiv ℝ (planeR s m) u Δ| ≤ CF * R ^ 3 * ‖Δ‖ := by
    have hfu : ‖fderiv ℝ (planeR s m) u‖ ≤ CF * R ^ 3 := by
      have hy : u ∈ segment ℝ u (u + Δ) := left_mem_segment ℝ u (u + Δ)
      exact hb u hy
    rw [← Real.norm_eq_abs]
    calc ‖fderiv ℝ (planeR s m) u Δ‖ ≤ ‖fderiv ℝ (planeR s m) u‖ * ‖Δ‖ :=
          (fderiv ℝ (planeR s m) u).le_opNorm Δ
      _ ≤ CF * R ^ 3 * ‖Δ‖ := mul_le_mul_of_nonneg_right hfu (norm_nonneg Δ)
  have hfinal : |planeR s m (u + Δ) - planeR s m u - fderiv ℝ (planeR s m) u Δ|
      ≤ |planeR s m (u + Δ) - planeR s m u| + |fderiv ℝ (planeR s m) u Δ| := by
    have := abs_sub (planeR s m (u + Δ) - planeR s m u) (fderiv ℝ (planeR s m) u Δ)
    exact this
  have hC : 2 * CF * R ^ 3 * ‖Δ‖ ≤ (2 * CF + 1) * R ^ 3 * ‖Δ‖ := by
    have := pow_nonneg hRnon 3; have := norm_nonneg Δ; nlinarith
  linarith


/-- Uniform second-order Taylor bound for the facet energy on the critical
`δ`-ball. -/
lemma facetE_taylor2_uniform (hM523 : M523) :
    ∃ r > 0, ∃ C > 0, ∀ (s δ : ℝ) (u Δ : V2),
      |s - sevenThreshold| < r → |δ| < r → ‖u‖ < r → ‖Δ‖ < r →
      0 < codeM + δ → codeM + δ < 1 / 4 →
      |facetE s (δ, u + Δ) - facetE s (δ, u) -
          fderiv ℝ (fun w : V2 => facetE s (δ, w)) u Δ|
        ≤ C * ((|s - sevenThreshold| + |δ| + ‖u‖ + ‖Δ‖) * ‖Δ‖ ^ 2
          + (‖u‖ + ‖Δ‖) ^ 3 * ‖Δ‖) := by
  obtain ⟨r2, hr2, C2, hC2, hA2⟩ := sevenCoef2_linear_bound hM523
  obtain ⟨r3, hr3, C3, hC3, hB3⟩ := sevenCoef3_bound hM523
  obtain ⟨rR, hrR, CR, hCR, hRt⟩ := planeR_taylor2_bound hM523
  obtain ⟨rD, hrD, hdiffD⟩ := planeR_differentiable_ball hM523
  let r : ℝ := min (min (min r2 r3) (min rR rD)) (1 / 4)
  have hr : 0 < r := by
    dsimp [r]
    exact lt_min (lt_min (lt_min hr2 hr3) (lt_min hrR hrD)) (by norm_num)
  refine ⟨r, hr, 8 * max C2 C3 + CR + 1, by positivity, fun s δ u Δ hs hδ hu hΔ hm0 hmq => ?_⟩
  have hr2' : r ≤ r2 := by
    dsimp [r]
    exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
  have hr3' : r ≤ r3 := by
    dsimp [r]
    exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
  have hrR' : r ≤ rR := by
    dsimp [r]
    exact le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hrD' : r ≤ rD := by
    dsimp [r]
    exact le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hr1 : r ≤ 1 / 4 := min_le_right _ _
  have hsmall : |s - sevenThreshold| < 1 ∧ |δ| < 1 ∧ ‖u‖ < 1 ∧ ‖Δ‖ < 1 := by
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hfd : fderiv ℝ (fun w : V2 => facetE s (δ, w)) u Δ =
      fderiv ℝ (planeQ s (codeM + δ)) u Δ +
        fderiv ℝ (planeR s (codeM + δ)) u Δ := by
    have hfun : (fun w : V2 => facetE s (δ, w)) =
        fun w : V2 => Sphere.Proofs.M526Work.reducedEnergy s (codeM + δ, 0) +
          (planeQ s (codeM + δ) w + planeR s (codeM + δ) w) := by
      funext w
      rw [facetE_decomp]
      ring
    rw [hfun]
    have hQ := planeQ_diff s (codeM + δ) u
    have hR : DifferentiableAt ℝ (planeR s (codeM + δ)) u := by
      apply hdiffD s (codeM + δ) u
      · linarith [hrD']
      · have : |(codeM + δ) - codeM| = |δ| := by ring_nf
        rw [this]; linarith [hrD']
      · linarith [hrD']
    have hsum := hQ.hasFDerivAt.add hR.hasFDerivAt
    have hc := hsum.const_add (Sphere.Proofs.M526Work.reducedEnergy s (codeM + δ, 0))
    have hcf := congrArg (fun L : V2 →L[ℝ] ℝ => L Δ) hc.fderiv
    simpa [Pi.add_apply] using hcf
  have hsplit : facetE s (δ, u + Δ) - facetE s (δ, u) -
      fderiv ℝ (fun w : V2 => facetE s (δ, w)) u Δ =
      (planeQ s (codeM + δ) (u + Δ) - planeQ s (codeM + δ) u -
        fderiv ℝ (planeQ s (codeM + δ)) u Δ) +
      (planeR s (codeM + δ) (u + Δ) - planeR s (codeM + δ) u -
        fderiv ℝ (planeR s (codeM + δ)) u Δ) := by
    rw [facetE_decomp s δ (u + Δ), facetE_decomp s δ u, hfd]
    ring
  rw [hsplit]
  have hQ := planeQ_taylor2_bound s (codeM + δ) u Δ
  have hAb : |sevenCoef 2 s (codeM + δ)| ≤ C2 * (|s - sevenThreshold| + |δ|) := by
    have hmabs : |(codeM + δ) - codeM| = |δ| := by ring_nf
    have h := hA2 s (codeM + δ) (by linarith [hs, hr2']) (by rw [hmabs]; linarith [hδ, hr2'])
    simpa [hmabs] using h
  have hBb : |sevenCoef 3 s (codeM + δ)| ≤ C3 := by
    have hmabs : |(codeM + δ) - codeM| = |δ| := by ring_nf
    exact hB3 s (codeM + δ) (by linarith [hs, hr3']) (by rw [hmabs]; linarith [hδ, hr3'])
  have hR := hRt s (codeM + δ) u Δ (by linarith [hs, hrR']) (by
      have hmabs : |(codeM + δ) - codeM| = |δ| := by ring_nf
      rw [hmabs]; linarith [hδ, hrR']) (by linarith [hu, hrR']) (by linarith [hΔ, hrR']) hm0 hmq
  have hQb : |planeQ s (codeM + δ) (u + Δ) - planeQ s (codeM + δ) u -
      fderiv ℝ (planeQ s (codeM + δ)) u Δ|
      ≤ 8 * max C2 C3 * (|s - sevenThreshold| + |δ| + ‖u‖ + ‖Δ‖) * ‖Δ‖ ^ 2 := by
    have hmul : |sevenCoef 2 s (codeM + δ)| +
        |sevenCoef 3 s (codeM + δ)| * (‖u‖ + ‖Δ‖)
        ≤ max C2 C3 * (|s - sevenThreshold| + |δ|) +
          max C2 C3 * (‖u‖ + ‖Δ‖) := by
      have hC2le : C2 ≤ max C2 C3 := le_max_left _ _
      have hC3le : C3 ≤ max C2 C3 := le_max_right _ _
      have hnn : 0 ≤ ‖u‖ + ‖Δ‖ := by positivity
      nlinarith [hAb, hBb, hC2le, hC3le, abs_nonneg (s - sevenThreshold), abs_nonneg δ]
    have hkey : |sevenCoef 2 s (codeM + δ)| +
        |sevenCoef 3 s (codeM + δ)| * (‖u‖ + ‖Δ‖)
        ≤ max C2 C3 * (|s - sevenThreshold| + |δ| + ‖u‖ + ‖Δ‖) := by
      have hC2le : C2 ≤ max C2 C3 := le_max_left _ _
      have hC3le : C3 ≤ max C2 C3 := le_max_right _ _
      have hnn : 0 ≤ ‖u‖ + ‖Δ‖ := by positivity
      nlinarith [hAb, hBb, hC2le, hC3le, abs_nonneg (s - sevenThreshold), abs_nonneg δ]
    have hmaxnn : 0 ≤ max C2 C3 := le_trans hC2.le (le_max_left _ _)
    have := mul_le_mul_of_nonneg_right hkey (sq_nonneg ‖Δ‖)
    have hc8 : 8 * (|sevenCoef 2 s (codeM + δ)| +
        |sevenCoef 3 s (codeM + δ)| * (‖u‖ + ‖Δ‖)) * ‖Δ‖ ^ 2 ≤
        8 * max C2 C3 * (|s - sevenThreshold| + |δ| + ‖u‖ + ‖Δ‖) * ‖Δ‖ ^ 2 := by
      nlinarith [this]
    linarith [hQ, hc8]
  have hRb : |planeR s (codeM + δ) (u + Δ) - planeR s (codeM + δ) u -
      fderiv ℝ (planeR s (codeM + δ)) u Δ|
      ≤ CR * (‖u‖ + ‖Δ‖) ^ 3 * ‖Δ‖ := by
    have hsR : |s - sevenThreshold| < rR := by linarith [hs, hrR']
    have hmR : |(codeM + δ) - codeM| < rR := by
      have : (codeM + δ) - codeM = δ := by ring
      rw [this]; linarith [hδ, hrR']
    exact hRt s (codeM + δ) u Δ hsR hmR (by linarith [hu, hrR']) (by linarith [hΔ, hrR']) hm0 hmq
  have htri := abs_add_le
    (planeQ s (codeM + δ) (u + Δ) - planeQ s (codeM + δ) u -
      fderiv ℝ (planeQ s (codeM + δ)) u Δ)
    (planeR s (codeM + δ) (u + Δ) - planeR s (codeM + δ) u -
      fderiv ℝ (planeR s (codeM + δ)) u Δ)
  have hmaxnn : 0 ≤ max C2 C3 := le_trans hC2.le (le_max_left _ _)
  have hCcoef : 8 * max C2 C3 ≤ 8 * max C2 C3 + CR + 1 := by linarith
  have hCRcoef : CR ≤ 8 * max C2 C3 + CR + 1 := by linarith
  set S := |s - sevenThreshold| + |δ| + ‖u‖ + ‖Δ‖
  have hSnn : 0 ≤ S := by positivity
  have hQ' : |planeQ s (codeM + δ) (u + Δ) - planeQ s (codeM + δ) u -
      fderiv ℝ (planeQ s (codeM + δ)) u Δ|
      ≤ (8 * max C2 C3 + CR + 1) * (S * ‖Δ‖ ^ 2) := by
    have := mul_le_mul_of_nonneg_right hCcoef (mul_nonneg hSnn (sq_nonneg ‖Δ‖))
    nlinarith [hQb, this]
  have hR' : |planeR s (codeM + δ) (u + Δ) - planeR s (codeM + δ) u -
      fderiv ℝ (planeR s (codeM + δ)) u Δ|
      ≤ (8 * max C2 C3 + CR + 1) * ((‖u‖ + ‖Δ‖) ^ 3 * ‖Δ‖) := by
    have := mul_le_mul_of_nonneg_right hCRcoef (by positivity : 0 ≤ (‖u‖ + ‖Δ‖) ^ 3 * ‖Δ‖)
    linarith [hRb, this]
  have hsum := add_le_add hQ' hR'
  have hmul : (8 * max C2 C3 + CR + 1) * (S * ‖Δ‖ ^ 2) +
      (8 * max C2 C3 + CR + 1) * ((‖u‖ + ‖Δ‖) ^ 3 * ‖Δ‖) =
      (8 * max C2 C3 + CR + 1) * (S * ‖Δ‖ ^ 2 + (‖u‖ + ‖Δ‖) ^ 3 * ‖Δ‖) := by ring
  linarith [htri, hsum, hmul]

/-- Left endpoint positivity of the critical window. -/
lemma window_left_pos (hM523 : M523) (hM524 : M524) :
    ∃ δ0 > 0, ∀ δ, 0 < δ → δ < δ0 →
      0 < sevenThreshold + (sevenRho0 hM523 hM524 - 1) * δ := by
  have hs7 : 0 < sevenThreshold := sevenThreshold_pos hM523
  let ρ0 := sevenRho0 hM523 hM524
  let δ0 : ℝ := sevenThreshold / (2 * (|ρ0 - 1| + 1))
  have hδ0 : 0 < δ0 := by
    dsimp [δ0]
    have hρ : 0 < |ρ0 - 1| + 1 := by positivity
    positivity
  refine ⟨δ0, hδ0, fun δ hδ hδlt => ?_⟩
  have hρ : |ρ0 - 1| ≤ |ρ0 - 1| + 1 := by linarith [abs_nonneg (ρ0 - 1)]
  have hprod : |ρ0 - 1| * δ < sevenThreshold / 2 := by
    have h1 : |ρ0 - 1| * δ ≤ (|ρ0 - 1| + 1) * δ :=
      mul_le_mul_of_nonneg_right hρ hδ.le
    have h2 : (|ρ0 - 1| + 1) * δ < sevenThreshold / 2 := by
      have hden : 0 < 2 * (|ρ0 - 1| + 1) := by positivity
      have := (lt_div_iff₀ hden).mp hδlt
      nlinarith
    linarith
  have hlow : -(|ρ0 - 1| * δ) ≤ (ρ0 - 1) * δ := by
    calc -(|ρ0 - 1| * δ) = -|ρ0 - 1| * δ := by ring
      _ ≤ (ρ0 - 1) * δ := mul_le_mul_of_nonneg_right (neg_abs_le _) hδ.le
  change 0 < sevenThreshold + (ρ0 - 1) * δ
  linarith

lemma norm_facet_snd (u : V2) : ‖((0, u) : Facet)‖ = ‖u‖ := by
  simp [Prod.norm_def, Real.norm_eq_abs]

lemma norm_slackA_snd (q : V2) (D : ℝ) (hD : 0 < D) :
    ‖((-(q.1 / D), -(q.2 / D)) : V2)‖ = ‖q‖ / D := by
  rw [Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_eq_abs, Real.norm_eq_abs]
  simp only [abs_neg, abs_div, abs_of_pos hD]
  rw [← max_div_div_right hD.le]

lemma fderiv_facetEnergy_slack_eq (s : ℝ) (p : Facet) (a b : ℝ) :
    fderiv ℝ (facetEnergy s) p (0, (a, b)) = a * gapDX s p + b * gapDY s p := by
  have hv : ((0, (a, b)) : Facet) = a • dirX + b • dirY := by
    ext <;> simp [dirX, dirY]
  rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rfl

lemma fderiv_slice_eq (F : Facet → ℝ) (δ : ℝ) (u : V2)
    (hF : DifferentiableAt ℝ F (δ, u)) (Δ : V2) :
    fderiv ℝ (fun w : V2 => F (δ, w)) u Δ = fderiv ℝ F (δ, u) (0, Δ) := by
  have hφ : HasFDerivAt (fun w : V2 => ((δ, w) : Facet))
      ((0 : V2 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ V2)) u :=
    (hasFDerivAt_const (𝕜 := ℝ) (c := δ) (x := u)).prodMk (hasFDerivAt_id u)
  have hc := hF.hasFDerivAt.comp u hφ
  have h := congrArg (fun L : V2 →L[ℝ] ℝ => L Δ) hc.fderiv
  simpa [Function.comp_def, ContinuousLinearMap.prod_apply] using h


/-- Derivative decomposition of `facetE` at fixed `δ` on a uniform small ball. -/
lemma facetE_fderiv_decomp (hM523 : M523) :
    ∃ rD > 0, ∀ (s δ : ℝ) (u Δ : V2), |s - sevenThreshold| < rD → |δ| < rD →
      ‖u‖ < rD →
      fderiv ℝ (fun w : V2 => facetE s (δ, w)) u Δ =
        fderiv ℝ (planeQ s (codeM + δ)) u Δ +
          fderiv ℝ (planeR s (codeM + δ)) u Δ := by
  obtain ⟨r0, hr0, hdiffD⟩ := planeR_differentiable_ball hM523
  refine ⟨min r0 1, lt_min hr0 one_pos, fun s δ u Δ hs hδ hu => ?_⟩
  have hsr : |s - sevenThreshold| < r0 := lt_of_lt_of_le hs (min_le_left _ _)
  have hδr : |δ| < r0 := lt_of_lt_of_le hδ (min_le_left _ _)
  have hur : ‖u‖ < r0 := lt_of_lt_of_le hu (min_le_left _ _)
  have hfun : (fun w : V2 => facetE s (δ, w)) =
      fun w : V2 => Sphere.Proofs.M526Work.reducedEnergy s (codeM + δ, 0) +
        (planeQ s (codeM + δ) w + planeR s (codeM + δ) w) := by
    funext w
    rw [facetE_decomp]
    ring
  rw [hfun]
  have hQ := planeQ_diff s (codeM + δ) u
  have hR : DifferentiableAt ℝ (planeR s (codeM + δ)) u := by
    apply hdiffD s (codeM + δ) u
    · exact hsr
    · have hm : |(codeM + δ) - codeM| = |δ| := by ring_nf
      rw [hm]; exact hδr
    · exact hur
  have hsum := hQ.hasFDerivAt.add hR.hasFDerivAt
  have hc := hsum.const_add (Sphere.Proofs.M526Work.reducedEnergy s (codeM + δ, 0))
  have hcf := congrArg (fun L : V2 →L[ℝ] ℝ => L Δ) hc.fderiv
  simpa [Pi.add_apply] using hcf
/-- Helper: `K δ < c` from `δ < c/(K+1)` and `0 ≤ K`, `0 < c`. -/
lemma mul_lt_of_lt_div {δ c K : ℝ} (hK : 0 ≤ K) (hc : 0 < c)
    (h : δ < c / (K + 1)) : K * δ < c := by
  have hden : 0 < K + 1 := by linarith
  have h1 := (lt_div_iff₀ hden).mp h
  nlinarith

/-- Bound for the facet-plane quadratic-cubic polynomial derivative. -/
lemma planeQ_fderiv_bound_window {s m A B Cw δ : ℝ}
    (hA : |sevenCoef 2 s m| ≤ A) (hB : |sevenCoef 3 s m| ≤ B)
    (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hδ : 0 < δ) (hCw : 0 < Cw)
    (u w : V2) (hu : ‖u‖ ≤ Cw * δ) :
    |fderiv ℝ (planeQ s m) u w| ≤ (2 * A * Cw * δ + 3 * B * Cw ^ 2 * δ ^ 2) * ‖w‖ := by
  rw [fderiv_planeQ_apply]
  obtain ⟨hxu, hyu⟩ := coord_abs_le_norm u
  obtain ⟨hxw, hyw⟩ := coord_abs_le_norm w
  have hxu' : |u.1| ≤ Cw * δ := le_trans hxu hu
  have hyu' : |u.2| ≤ Cw * δ := le_trans hyu hu
  have hlin1 : |4 * u.1 + 2 * u.2| ≤ 6 * (Cw * δ) := by
    have := abs_add_le (4 * u.1) (2 * u.2)
    have h4 : |4 * u.1| = 4 * |u.1| := by rw [abs_mul, abs_of_pos (by norm_num)]
    have h2 : |2 * u.2| = 2 * |u.2| := by rw [abs_mul, abs_of_pos (by norm_num)]
    nlinarith [hxu', hyu', this, h4, h2]
  have hquad1 : |2 * u.1 * u.2 + u.2 ^ 2| ≤ 3 * (Cw * δ) ^ 2 := by
    have h1 := abs_add_le (2 * u.1 * u.2) (u.2 ^ 2)
    have h2 : |2 * u.1 * u.2| = 2 * |u.1| * |u.2| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num)]
    have h3 : |u.2 ^ 2| = |u.2| ^ 2 := by rw [abs_pow]
    rw [h2, h3] at h1
    nlinarith [hxu', hyu', abs_nonneg u.1, abs_nonneg u.2, h1]
  have hlin2 : |2 * u.1 + 4 * u.2| ≤ 6 * (Cw * δ) := by
    have := abs_add_le (2 * u.1) (4 * u.2)
    have h4 : |4 * u.2| = 4 * |u.2| := by rw [abs_mul, abs_of_pos (by norm_num)]
    have h2 : |2 * u.1| = 2 * |u.1| := by rw [abs_mul, abs_of_pos (by norm_num)]
    nlinarith [hxu', hyu', this, h4, h2]
  have hquad2 : |u.1 ^ 2 + 2 * u.1 * u.2| ≤ 3 * (Cw * δ) ^ 2 := by
    have h1 := abs_add_le (u.1 ^ 2) (2 * u.1 * u.2)
    have h2 : |2 * u.1 * u.2| = 2 * |u.1| * |u.2| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num)]
    have h3 : |u.1 ^ 2| = |u.1| ^ 2 := by rw [abs_pow]
    rw [h2, h3] at h1
    nlinarith [hxu', hyu', abs_nonneg u.1, abs_nonneg u.2, h1]
  have hA6 : |sevenCoef 2 s m / 6| = |sevenCoef 2 s m| / 6 := by
    rw [abs_div]; norm_num
  have hB2 : |sevenCoef 3 s m / 2| = |sevenCoef 3 s m| / 2 := by
    rw [abs_div]; norm_num
  have hcoef1 : |sevenCoef 2 s m / 6 * (4 * u.1 + 2 * u.2)
      + sevenCoef 3 s m / 2 * (-(2 * u.1 * u.2 + u.2 ^ 2))|
      ≤ A * Cw * δ + (3 / 2) * B * Cw ^ 2 * δ ^ 2 := by
    have t1 : |sevenCoef 2 s m / 6 * (4 * u.1 + 2 * u.2)|
        ≤ |sevenCoef 2 s m| / 6 * (6 * (Cw * δ)) := by
      rw [abs_mul, hA6]
      exact mul_le_mul_of_nonneg_left hlin1 (by positivity)
    have t2 : |sevenCoef 3 s m / 2 * (-(2 * u.1 * u.2 + u.2 ^ 2))|
        ≤ |sevenCoef 3 s m| / 2 * (3 * (Cw * δ) ^ 2) := by
      rw [abs_mul, abs_neg, hB2]
      exact mul_le_mul_of_nonneg_left hquad1 (by positivity)
    have htri := abs_add_le (sevenCoef 2 s m / 6 * (4 * u.1 + 2 * u.2))
      (sevenCoef 3 s m / 2 * (-(2 * u.1 * u.2 + u.2 ^ 2)))
    have e1 : |sevenCoef 2 s m| / 6 * (6 * (Cw * δ)) ≤ A * Cw * δ := by
      have := mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ Cw * δ)
      nlinarith
    have e2 : |sevenCoef 3 s m| / 2 * (3 * (Cw * δ) ^ 2) ≤ (3 / 2) * B * Cw ^ 2 * δ ^ 2 := by
      have hsq : 0 ≤ (Cw * δ) ^ 2 := sq_nonneg _
      have := mul_le_mul_of_nonneg_right hB hsq
      nlinarith
    nlinarith [htri, t1, t2, e1, e2, hA0, hB0, hCw, hδ, sq_nonneg δ]
  have hcoef2 : |sevenCoef 2 s m / 6 * (2 * u.1 + 4 * u.2)
      + sevenCoef 3 s m / 2 * (-(u.1 ^ 2 + 2 * u.1 * u.2))|
      ≤ A * Cw * δ + (3 / 2) * B * Cw ^ 2 * δ ^ 2 := by
    have t1 : |sevenCoef 2 s m / 6 * (2 * u.1 + 4 * u.2)|
        ≤ |sevenCoef 2 s m| / 6 * (6 * (Cw * δ)) := by
      rw [abs_mul, hA6]
      exact mul_le_mul_of_nonneg_left hlin2 (by positivity)
    have t2 : |sevenCoef 3 s m / 2 * (-(u.1 ^ 2 + 2 * u.1 * u.2))|
        ≤ |sevenCoef 3 s m| / 2 * (3 * (Cw * δ) ^ 2) := by
      rw [abs_mul, abs_neg, hB2]
      exact mul_le_mul_of_nonneg_left hquad2 (by positivity)
    have htri := abs_add_le (sevenCoef 2 s m / 6 * (2 * u.1 + 4 * u.2))
      (sevenCoef 3 s m / 2 * (-(u.1 ^ 2 + 2 * u.1 * u.2)))
    have e1 : |sevenCoef 2 s m| / 6 * (6 * (Cw * δ)) ≤ A * Cw * δ := by
      have := mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ Cw * δ)
      nlinarith
    have e2 : |sevenCoef 3 s m| / 2 * (3 * (Cw * δ) ^ 2) ≤ (3 / 2) * B * Cw ^ 2 * δ ^ 2 := by
      have hsq : 0 ≤ (Cw * δ) ^ 2 := sq_nonneg _
      have := mul_le_mul_of_nonneg_right hB hsq
      nlinarith
    nlinarith [htri, t1, t2, e1, e2, hA0, hB0, hCw, hδ, sq_nonneg δ]
  have htri := abs_add_le
    (w.1 * (sevenCoef 2 s m / 6 * (4 * u.1 + 2 * u.2)
        + sevenCoef 3 s m / 2 * (-(2 * u.1 * u.2 + u.2 ^ 2))))
    (w.2 * (sevenCoef 2 s m / 6 * (2 * u.1 + 4 * u.2)
        + sevenCoef 3 s m / 2 * (-(u.1 ^ 2 + 2 * u.1 * u.2))))
  have t1 : |w.1 * (sevenCoef 2 s m / 6 * (4 * u.1 + 2 * u.2)
        + sevenCoef 3 s m / 2 * (-(2 * u.1 * u.2 + u.2 ^ 2)))|
      ≤ |w.1| * (A * Cw * δ + (3 / 2) * B * Cw ^ 2 * δ ^ 2) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hcoef1 (abs_nonneg _)
  have t2 : |w.2 * (sevenCoef 2 s m / 6 * (2 * u.1 + 4 * u.2)
        + sevenCoef 3 s m / 2 * (-(u.1 ^ 2 + 2 * u.1 * u.2)))|
      ≤ |w.2| * (A * Cw * δ + (3 / 2) * B * Cw ^ 2 * δ ^ 2) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hcoef2 (abs_nonneg _)
  have hsum_abs : |w.1| + |w.2| ≤ 2 * ‖w‖ := by
    nlinarith [hxw, hyw, abs_nonneg w.1, abs_nonneg w.2]
  have hcoef_nn : 0 ≤ A * Cw * δ + (3 / 2) * B * Cw ^ 2 * δ ^ 2 := by positivity
  calc |w.1 * (sevenCoef 2 s m / 6 * (4 * u.1 + 2 * u.2)
          + sevenCoef 3 s m / 2 * (-(2 * u.1 * u.2 + u.2 ^ 2)))
        + w.2 * (sevenCoef 2 s m / 6 * (2 * u.1 + 4 * u.2)
          + sevenCoef 3 s m / 2 * (-(u.1 ^ 2 + 2 * u.1 * u.2)))| ≤ |w.1| * (A * Cw * δ + (3 / 2) * B * Cw ^ 2 * δ ^ 2)
        + |w.2| * (A * Cw * δ + (3 / 2) * B * Cw ^ 2 * δ ^ 2) := by
          linarith [htri, t1, t2]
    _ = (|w.1| + |w.2|) * (A * Cw * δ + (3 / 2) * B * Cw ^ 2 * δ ^ 2) := by ring
    _ ≤ (2 * ‖w‖) * (A * Cw * δ + (3 / 2) * B * Cw ^ 2 * δ ^ 2) := by
          exact mul_le_mul_of_nonneg_right hsum_abs hcoef_nn
    _ = (2 * A * Cw * δ + 3 * B * Cw ^ 2 * δ ^ 2) * ‖w‖ := by ring


end Sphere.Proofs.M528Work.M6V
