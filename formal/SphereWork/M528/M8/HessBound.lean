import SphereWork.M528.M5.FeasibleGap
import SphereWork.M528.D3.TaylorBounds

/-!
# Hessian lower bound on a ball for the frozen chart Lagrangian

`M1Compact.highPenalty_annulus_gap_of_hess` requires a lower bound for the
Hessian of the frozen Lagrangian `LfunD D s` on a ball `closedBall 0 R`:

  `(c1/8)‖v‖² - 2 Kcoer Σ_{i∈I} (Da_i(0) v)² ≤ hessAt (LfunD D s) ξ v`.

It is derived here from the fields of `D3.LocalData`: the coercivity
inequality at the origin (`D.hcoerc`) together with the Lipschitz bounds on
the second derivatives of `D.g` and `D.a` (`D.hgLip`, `D.haLip`), valid when
`R ≤ D.r0` and `(LG + k lmax LA) R ≤ c1 / 8`.
-/

set_option maxHeartbeats 2000000

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set

namespace Sphere.Proofs.M528Work.M8

open Sphere Sphere.Tasks
open Sphere.Proofs.M528Work.D3
open Sphere.Proofs.M528Work.M5

/-- Lipschitz bound for the Hessian of a finite linear combination. -/
lemma abs_hessAt_sub_le_sum
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}
    (g : V → ℝ) (c : Fin k → ℝ) (a : Fin k → V → ℝ) {x y : V}
    {G Cc L : ℝ} (hCcnn : 0 ≤ Cc)
    (hgC2x : ContDiffAt ℝ 2 g x) (hgC2y : ContDiffAt ℝ 2 g y)
    (haC2x : ∀ i, ContDiffAt ℝ 2 (a i) x) (haC2y : ∀ i, ContDiffAt ℝ 2 (a i) y)
    (hg : ‖fderiv ℝ (fderiv ℝ g) x - fderiv ℝ (fderiv ℝ g) y‖ ≤ G * ‖x - y‖)
    (ha : ∀ i : Fin k, ‖fderiv ℝ (fderiv ℝ (a i)) x - fderiv ℝ (fderiv ℝ (a i)) y‖ ≤
      L * ‖x - y‖)
    (hc : ∀ i : Fin k, |c i| ≤ Cc) (v : V) :
    |hessAt (fun z => g z + ∑ i : Fin k, c i * a i z) x v -
        hessAt (fun z => g z + ∑ i : Fin k, c i * a i z) y v| ≤
      (G + (k : ℝ) * Cc * L) * ‖x - y‖ * ‖v‖ ^ 2 := by
  rw [hessAt_add_sum_fin g c a hgC2x haC2x v,
    hessAt_add_sum_fin g c a hgC2y haC2y v]
  have hsum : (∑ i : Fin k, c i * (hessAt (a i) x v - hessAt (a i) y v)) =
      (∑ i : Fin k, c i * hessAt (a i) x v) -
        (∑ i : Fin k, c i * hessAt (a i) y v) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hsub : (hessAt g x v + ∑ i : Fin k, c i * hessAt (a i) x v) -
      (hessAt g y v + ∑ i : Fin k, c i * hessAt (a i) y v) =
      (hessAt g x v - hessAt g y v) +
        ∑ i : Fin k, c i * (hessAt (a i) x v - hessAt (a i) y v) := by
    rw [hsum]
    ring
  rw [hsub]
  refine (abs_add_le _ _).trans ?_
  have h1 : |hessAt g x v - hessAt g y v| ≤ G * ‖x - y‖ * ‖v‖ ^ 2 :=
    abs_hessAt_sub_le (G := g) (x := x) (y := y) (v := v) (L := G) hg
  have h2 : ∀ i : Fin k,
      |c i * (hessAt (a i) x v - hessAt (a i) y v)| ≤
        Cc * (L * ‖x - y‖ * ‖v‖ ^ 2) := by
    intro i
    rw [abs_mul]
    have hb : |hessAt (a i) x v - hessAt (a i) y v| ≤ L * ‖x - y‖ * ‖v‖ ^ 2 :=
      abs_hessAt_sub_le (G := a i) (x := x) (y := y) (v := v) (L := L) (ha i)
    exact mul_le_mul (hc i) hb (abs_nonneg _) hCcnn
  have h3 : |∑ i : Fin k, c i * (hessAt (a i) x v - hessAt (a i) y v)| ≤
      ∑ i : Fin k, Cc * (L * ‖x - y‖ * ‖v‖ ^ 2) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h2 i)
  have h4 : ∑ i : Fin k, Cc * (L * ‖x - y‖ * ‖v‖ ^ 2) =
      (k : ℝ) * Cc * L * ‖x - y‖ * ‖v‖ ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  linarith [h1, h3, h4]

/-- Hessian lower bound on a ball for the frozen chart Lagrangian of a
`D3.LocalData`. -/
lemma hessAt_LfunD_lower_ball {d k : ℕ} (D : LocalData d k) {R : ℝ}
    (hR0 : 0 ≤ R) (hRr0 : R ≤ D.r0)
    (hRlip : (D.LG + (k : ℝ) * D.lmax * D.LA) * R ≤ D.c1 / 8) :
    ∀ s ∈ D.K, ∀ ξ ∈ Metric.closedBall (0 : Vec d) R, ∀ v : Vec d,
      (D.c1 / 8) * ‖v‖ ^ 2 -
          2 * D.Kcoer * (∑ i ∈ D.I, (fderiv ℝ (D.a i) 0 v) ^ 2) ≤
        hessAt (LfunD D s) ξ v := by
  intro s hs ξ hξ v
  have hξr0 : ξ ∈ Metric.closedBall (0 : Vec d) D.r0 :=
    Metric.closedBall_subset_closedBall hRr0 hξ
  have h0r0 : (0 : Vec d) ∈ Metric.closedBall (0 : Vec d) D.r0 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_zero]
    exact D.hr0.le
  let c : Fin k → ℝ := fun i => if i ∈ D.I then LamD D s i else 0
  have hLfun : LfunD D s = fun z => D.g s z + ∑ i : Fin k, c i * D.a i z := by
    funext z
    unfold LfunD
    congr 1
    rw [← sum_ite_mem_eq D.I (fun i => LamD D s i * D.a i z)]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ D.I <;> simp [c, hi]
  have hc_bound : ∀ i : Fin k, |c i| ≤ D.lmax := by
    intro i
    by_cases hi : i ∈ D.I
    · have hb := D.hlam s hs i hi
      have hpos : 0 ≤ LamD D s i := le_trans D.hlmin.le hb.1
      simp [c, hi, abs_of_nonneg hpos]
      exact hb.2
    · simp [c, hi, abs_zero, D.hlmax.le]
  have hmain : |hessAt (LfunD D s) ξ v - hessAt (LfunD D s) 0 v| ≤
      (D.LG + (k : ℝ) * D.lmax * D.LA) * ‖ξ - 0‖ * ‖v‖ ^ 2 := by
    rw [hLfun]
    exact abs_hessAt_sub_le_sum (D.g s) c (fun i => D.a i)
      D.hlmax.le
      (D.hgC2 s hs ξ hξr0) (D.hgC2 s hs 0 h0r0)
      (fun i => D.haC2 i ξ hξr0) (fun i => D.haC2 i 0 h0r0)
      (by simpa using D.hgLip s hs ξ hξr0 0 h0r0)
      (fun i => by simpa using D.haLip i ξ hξr0 0 h0r0)
      hc_bound v
  -- the sum of Lipschitz constants, with `‖ξ - 0‖ = ‖ξ‖ ≤ R`
  have hξR : ‖ξ‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hξ
  have hlip_le : (D.LG + (k : ℝ) * D.lmax * D.LA) * ‖ξ - 0‖ ≤ D.c1 / 8 := by
    have hLGnn : 0 ≤ D.LG := D.hLG
    have hlmax : 0 ≤ D.lmax := D.hlmax.le
    have hLAnn : 0 ≤ D.LA := D.hLA
    have hkn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hcoef : 0 ≤ D.LG + (k : ℝ) * D.lmax * D.LA := by positivity
    have h1 : (D.LG + (k : ℝ) * D.lmax * D.LA) * ‖ξ - 0‖ ≤
        (D.LG + (k : ℝ) * D.lmax * D.LA) * R :=
      mul_le_mul_of_nonneg_left (by simpa using hξR) hcoef
    linarith
  have hdiff : |hessAt (LfunD D s) ξ v - hessAt (LfunD D s) 0 v| ≤
      (D.c1 / 8) * ‖v‖ ^ 2 := by
    have h1 : (D.LG + (k : ℝ) * D.lmax * D.LA) * ‖ξ - 0‖ * ‖v‖ ^ 2 ≤
        (D.c1 / 8) * ‖v‖ ^ 2 := by
      exact mul_le_mul_of_nonneg_right hlip_le (sq_nonneg _)
    exact hmain.trans h1
  have hlow := (abs_le.mp hdiff).1
  have hcoerc : D.c1 / 8 * ‖v‖ ^ 2 ≤
      (1 / 2) * hessAt (LfunD D s) 0 v +
        D.Kcoer * (∑ i ∈ D.I, (fderiv ℝ (D.a i) 0 v) ^ 2) := by
    unfold LfunD LamD
    exact D.hcoerc s hs v
  linarith

end Sphere.Proofs.M528Work.M8
