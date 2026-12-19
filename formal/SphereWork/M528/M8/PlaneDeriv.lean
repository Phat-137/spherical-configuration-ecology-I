import SphereWork.M528.M2V.PlaneSliceBound
import SphereWork.M528.M527.FacetEnergy

/-!
# Explicit derivative of the facet-plane polynomial `planeQ`

`planeQ s m (x,y) = A/6 · gapSquare(facetPoint x y) + B/2 · gapProduct(facetPoint x y)`
with `A = sevenCoef 2 s m`, `B = sevenCoef 3 s m`.  Since
`facetPoint x y = (-x-y, x, y)` this is the explicit cubic polynomial

  `A/6 · ((x+y)^2 + x^2 + y^2) + B/2 · (-(x+y)·x·y)`,

whose `x`-derivative at `(x,y)` is `A/6 · (4x+2y) - B/2 · (2xy + y^2)`.
-/

set_option maxHeartbeats 1000000

noncomputable section
open scoped BigOperators Topology
open Filter Set
open Sphere Sphere.Tasks
open Sphere.Proofs.M527Work

namespace Sphere.Proofs.M528Work.M8

open Sphere.Proofs.M528Work.M2V

/-- Explicit polynomial form of `planeQ`. -/
lemma planeQ_eq_formula (s m : ℝ) (u : ℝ × ℝ) :
    planeQ s m u = sevenCoef 2 s m / 6 * ((-u.1 - u.2) ^ 2 + u.1 ^ 2 + u.2 ^ 2)
      + sevenCoef 3 s m / 2 * ((-u.1 - u.2) * u.1 * u.2) := by
  unfold planeQ Sphere.Proofs.M526Work.gapSquare Sphere.Proofs.M526Work.gapProduct
  rw [planeCoordCLM_apply]
  have hs : (∑ i : Fin 3, facetPoint u.1 u.2 i ^ 2) =
      (-u.1 - u.2) ^ 2 + u.1 ^ 2 + u.2 ^ 2 := by
    simp [Fin.sum_univ_three, facetPoint]
  have hp : (∏ i : Fin 3, facetPoint u.1 u.2 i) = (-u.1 - u.2) * u.1 * u.2 := by
    simp [Fin.prod_univ_three, facetPoint]
  rw [hs, hp]

/-- `x`-derivative of `planeQ` along the line `(x + t, y)` at `t = 0`. -/
lemma hasDerivAt_planeQ_x (s m x y : ℝ) :
    HasDerivAt (fun t : ℝ => planeQ s m (x + t, y))
      (sevenCoef 2 s m / 6 * (4 * x + 2 * y)
        + sevenCoef 3 s m / 2 * (-(2 * x * y + y ^ 2))) 0 := by
  have hfun : (fun t : ℝ => planeQ s m (x + t, y)) =
      fun t : ℝ => sevenCoef 2 s m / 6 *
          ((-(x + t) - y) ^ 2 + (x + t) ^ 2 + y ^ 2)
        + sevenCoef 3 s m / 2 * ((-(x + t) - y) * (x + t) * y) := by
    funext t
    rw [planeQ_eq_formula]
  rw [hfun]
  -- derivative of the quadratic part
  have hlin1 : HasDerivAt (fun t : ℝ => -(x + t) - y) (-1) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).const_add x).neg.sub_const y
    simpa using h
  have hlin2 : HasDerivAt (fun t : ℝ => x + t) (1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add x)
  have hlin3 : HasDerivAt (fun _ : ℝ => y) (0) 0 := hasDerivAt_const _ _
  have hsq : HasDerivAt (fun t : ℝ => (-(x + t) - y) ^ 2 + (x + t) ^ 2 + y ^ 2)
      ((-1) * (2 * (-(x + 0) - y) ^ (2 - 1)) + 1 * (2 * (x + 0) ^ (2 - 1))) 0 := by
    have h1 := hlin1.pow 2
    have h2 := hlin2.pow 2
    have h3 := hlin3.pow 2
    exact (h1.add h2).add h3 |>.congr_deriv (by norm_num)
  have hcu : HasDerivAt (fun t : ℝ => (-(x + t) - y) * (x + t) * y)
      ((-1) * (x + 0) * y + (-(x + 0) - y) * 1 * y) 0 := by
    have h := (hlin1.mul hlin2).mul hlin3
    have hev : (((fun t : ℝ => -(x + t) - y) * fun t => x + t) * fun _ => y)
        = fun t : ℝ => (-(x + t) - y) * (x + t) * y := by
      funext t; simp [Pi.mul_apply]
    rw [hev] at h
    refine h.congr_deriv ?_
    ring
  have hq := hsq.const_mul (sevenCoef 2 s m / 6)
  have hc := hcu.const_mul (sevenCoef 3 s m / 2)
  have hsum := hq.add hc
  convert hsum using 1
  ring

/-- `y`-derivative of `planeQ` along `(x, y + t)` at `t = 0`. -/
lemma hasDerivAt_planeQ_y (s m x y : ℝ) :
    HasDerivAt (fun t : ℝ => planeQ s m (x, y + t))
      (sevenCoef 2 s m / 6 * (2 * x + 4 * y)
        + sevenCoef 3 s m / 2 * (-(x ^ 2 + 2 * x * y))) 0 := by
  have hfun : (fun t : ℝ => planeQ s m (x, y + t)) =
      fun t : ℝ => sevenCoef 2 s m / 6 *
          ((-x - (y + t)) ^ 2 + x ^ 2 + (y + t) ^ 2)
        + sevenCoef 3 s m / 2 * ((-x - (y + t)) * x * (y + t)) := by
    funext t
    rw [planeQ_eq_formula]
  rw [hfun]
  have hlin1 : HasDerivAt (fun t : ℝ => -x - (y + t)) (-1) 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).const_add y).neg).const_add (-x)
    simpa [sub_eq_add_neg] using h
  have hlin2 : HasDerivAt (fun t : ℝ => y + t) (1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add y)
  have hlin3 : HasDerivAt (fun _ : ℝ => x) (0) 0 := hasDerivAt_const _ _
  have hsq : HasDerivAt (fun t : ℝ => (-x - (y + t)) ^ 2 + x ^ 2 + (y + t) ^ 2)
      ((-1) * (2 * (-x - (y + 0)) ^ (2 - 1)) + 1 * (2 * (y + 0) ^ (2 - 1))) 0 := by
    have h1 := hlin1.pow 2
    have h2 := hlin2.pow 2
    have h3 := hlin3.pow 2
    exact (h1.add h3).add h2 |>.congr_deriv (by norm_num)
  have hcu : HasDerivAt (fun t : ℝ => (-x - (y + t)) * x * (y + t))
      ((-1) * x * (y + 0) + (-x - (y + 0)) * x * 1) 0 := by
    have h := (hlin1.mul hlin3).mul hlin2
    have hev : (((fun t : ℝ => -x - (y + t)) * fun _ => x) * fun t => y + t)
        = fun t : ℝ => (-x - (y + t)) * x * (y + t) := by
      funext t; simp [Pi.mul_apply]
    rw [hev] at h
    simp only [Pi.mul_apply] at h
    refine h.congr_deriv ?_
    ring
  have hq := hsq.const_mul (sevenCoef 2 s m / 6)
  have hc := hcu.const_mul (sevenCoef 3 s m / 2)
  have hsum := hq.add hc
  convert hsum using 1
  ring

end Sphere.Proofs.M528Work.M8
