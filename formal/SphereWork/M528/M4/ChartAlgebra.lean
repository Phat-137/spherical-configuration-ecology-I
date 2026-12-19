import SphereWork.M528.M4.ChartBounds
import SphereWork.M528.M3P.PenaltyOK

set_option maxHeartbeats 2000000

/-!
# First and second derivatives at the origin of the chart energy and constraints

We compute `fderiv` of `gFam` and `aFam` at `0`, and the Hessian of the
frozen-weight Lagrangian, in terms of `firstVar`, `edgeD`, and `secondVar`.
-/

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set

namespace Sphere.Proofs.M528Work.M4

open Sphere Sphere.Tasks Sphere.Proofs.M528Work.M3P

lemma hasDerivAt_softExp {s : ℝ} (hs : s ≠ 0) (t : ℝ) :
    HasDerivAt (softExp s) (Real.exp (s * t)) t := by
  unfold softExp
  have h1 : HasDerivAt (fun u : ℝ => Real.exp (s * u) - 1) (Real.exp (s * t) * s) t := by
    have h := (((hasDerivAt_id t).const_mul s).exp).sub_const 1
    simpa using h
  have h2 := h1.div_const s
  refine h2.congr_deriv ?_
  field_simp [hs]

lemma deriv_softExp_eq {s : ℝ} (hs : s ≠ 0) :
    deriv (softExp s) = fun t => Real.exp (s * t) :=
  funext fun t => (hasDerivAt_softExp hs t).deriv

lemma hasDerivAt_exp_mul (s t : ℝ) :
    HasDerivAt (fun u : ℝ => Real.exp (s * u)) (s * Real.exp (s * t)) t := by
  have h : HasDerivAt (fun u : ℝ => Real.exp (s * u)) (Real.exp (s * t) * s) t := by
    have h := ((hasDerivAt_id t).const_mul s).exp
    simpa using h
  convert h using 1
  ring

lemma iteratedDeriv2_softExp {s : ℝ} (hs : s ≠ 0) (t : ℝ) :
    iteratedDeriv 2 (softExp s) t = s * Real.exp (s * t) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_softExp_eq hs]
  exact (hasDerivAt_exp_mul s t).deriv

lemma gFam_fderiv_zero {Z : Points 7} (hZ : UnitPoints Z)
    (L : Vec 11 →ₗ[ℝ] Points 7) {s : ℝ} (hs : s ≠ 0) (v : Vec 11) :
    fderiv ℝ (gFam Z L s) 0 v = firstVar (softExp s) Z (L v) := by
  have hx0 : ∀ i, ‖L (0 : Vec 11) i‖ < 1 := by
    intro i; simp only [map_zero, Pi.zero_apply, norm_zero]; norm_num
  have hdiff : DifferentiableAt ℝ (fun x : Vec 11 =>
      pairSum (fun _ _ : Fin 7 => fun t => softExp s t) (chartMap Z L x)) 0 := by
    have h := gFam_joint_contDiffAt (n := 1) Z L (s := s) (x := (0 : Vec 11)) hs hx0
    have hcomp : ContDiffAt ℝ 1 (fun x : Vec 11 => gFam Z L s x) 0 :=
      h.comp 0 (contDiffAt_const.prodMk contDiffAt_id)
    exact hcomp.differentiableAt (by norm_num)
  have heq : gFam Z L s = fun x : Vec 11 =>
      pairSum (fun _ _ : Fin 7 => fun t => softExp s t) (chartMap Z L x) := by
    funext x; exact energy_eq_pairSum (softExp s) (chartMap Z L x)
  rw [heq]
  refine fderiv_eq hdiff ?_
  have hcurve : (fun t : ℝ => pairSum (fun _ _ : Fin 7 => fun t => softExp s t)
      (chartMap Z L (0 + t • v))) =
      fun t : ℝ => pairSum (fun _ _ : Fin 7 => fun t => softExp s t) (gc Z (L v) t) := by
    funext t
    rw [zero_add]
    congr 1
    rw [chartMap, map_smul, gc_eq]
  rw [hcurve]
  have hder := hasDerivAt_pairSum (F := fun _ _ : Fin 7 => fun t => softExp s t)
    (F1 := fun _ _ t => Real.exp (s * t)) (fun i j t => hasDerivAt_softExp hs t)
    (gc_deriv Z (L v) 0)
  have hval : firstTerm (fun (_ _ : Fin 7) t => Real.exp (s * t))
      (gc Z (L v) 0) (gc1 Z (L v) 0) = firstVar (softExp s) Z (L v) := by
    rw [gc_zero, gc1_zero]
    have hfe := firstTerm_eq (w := fun _ _ : Fin 7 => (0 : ℝ)) (f := softExp s)
      (f1 := fun t => Real.exp (s * t)) (hasDerivAt_softExp hs) (X := Z) (V := L v)
    simpa using hfe
  rwa [hval] at hder

lemma aFam_fderiv_zero {Z : Points 7} (hZ : UnitPoints Z)
    (L : Vec 11 →ₗ[ℝ] Points 7) (M : ℝ) (m : Fin 49)
    (h : (pairIdx m).1 < (pairIdx m).2) (v : Vec 11) :
    fderiv ℝ (aFam Z L M m) 0 v = edgeD Z (L v) (pairIdx m).1 (pairIdx m).2 := by
  have hx0 : ∀ i, ‖L (0 : Vec 11) i‖ < 1 := by
    intro i; simp only [map_zero, Pi.zero_apply, norm_zero]; norm_num
  have hdiff : DifferentiableAt ℝ (aFam Z L M m) 0 := by
    have h := aFam_joint_contDiffAt (n := 1) Z L M m (s := 0) (x := (0 : Vec 11)) hx0
    have hcomp : ContDiffAt ℝ 1 (fun x : Vec 11 => aFam Z L M m x) 0 :=
      h.comp 0 (contDiffAt_const.prodMk contDiffAt_id)
    exact hcomp.differentiableAt (by norm_num)
  refine fderiv_eq hdiff ?_
  have hcurve : (fun t : ℝ => aFam Z L M m (0 + t • v)) =
      fun t : ℝ => ⟪gc Z (L v) t (pairIdx m).1, gc Z (L v) t (pairIdx m).2⟫ - M := by
    funext t
    rw [zero_add]
    unfold aFam aOf
    rw [if_pos h]
    have hgc : chartMap Z L (t • v) = gc Z (L v) t := by
      rw [chartMap, map_smul, gc_eq]
    rw [hgc]
  rw [hcurve]
  have hd := gc_deriv Z (L v) 0
  have hinner := ((hasDerivAt_point hd (pairIdx m).1).inner ℝ
    (hasDerivAt_point hd (pairIdx m).2)).sub_const M
  refine hinner.congr_deriv ?_
  rw [gc_zero, gc1_zero]
  unfold edgeD
  ring

/-- The frozen-weight Lagrangian attached to weights `W` supported on active edges. -/
def lagr (Z : Points 7) (L : Vec 11 →ₗ[ℝ] Points 7) (M : ℝ) (s : ℝ)
    (W : Fin 7 → Fin 7 → ℝ) (x : Vec 11) : ℝ :=
  gFam Z L s x +
    ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
      W i j * (if i < j then aFam Z L M (pairIdx.symm (i, j)) x else 0)

/-- The weighted pair potential `Fw` of `PenaltyOK`. -/
lemma lagr_eq_pairSum (Z : Points 7) (L : Vec 11 →ₗ[ℝ] Points 7) (M : ℝ) (s : ℝ)
    (W : Fin 7 → Fin 7 → ℝ) (hWz : ∀ i j, ¬ i < j → W i j = 0) (x : Vec 11) :
    lagr Z L M s W x =
      pairSum (Fw (softExp s) W M) (chartMap Z L x) := by
  unfold lagr gFam
  rw [energy_eq_pairSum]
  unfold pairSum Fw
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hij : i < j := (Finset.mem_filter.mp hj).2
  have hpair : pairIdx (pairIdx.symm (i, j)) = (i, j) := Equiv.apply_symm_apply _ _
  unfold aFam aOf
  rw [hpair]
  simp only [hij, ite_true]


/-- Second derivative at the origin of the frozen-weight Lagrangian. -/
lemma hessAt_lagr_zero {Z : Points 7} (hZ : UnitPoints Z)
    (L : Vec 11 →ₗ[ℝ] Points 7) (M : ℝ) {s : ℝ} (hs : s ≠ 0)
    (W : Fin 7 → Fin 7 → ℝ) (hWz : ∀ i j, ¬ i < j → W i j = 0) (v : Vec 11) :
    hessAt (lagr Z L M s W) 0 v =
      secondVar (softExp s) Z (L v) +
        ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
          W i j * (2 * ⟪L v i, L v j⟫ - ⟪Z i, Z j⟫ * (‖L v i‖ ^ 2 + ‖L v j‖ ^ 2)) := by
  let P := chartMap Z L
  let F : Fin 7 → Fin 7 → ℝ → ℝ := Fw (softExp s) W M
  let f1 : ℝ → ℝ := fun t => Real.exp (s * t)
  let f2 : ℝ → ℝ := fun t => s * Real.exp (s * t)
  have hx0 : ∀ i, ‖L (0 : Vec 11) i‖ < 1 := by
    intro i; simp only [map_zero, Pi.zero_apply, norm_zero]; norm_num
  have hline : ∀ (x : Vec 11) (t : ℝ), P (0 + t • x) = gc Z (L x) t := by
    intro x t
    rw [zero_add]
    change onSlice Z (L (t • x)) = gc Z (L x) t
    rw [map_smul, gc_eq]
  have hFw : ∀ i j t, HasDerivAt (F i j) (f1 t + W i j) t := by
    intro i j t
    have h := (hasDerivAt_softExp hs t).add (((hasDerivAt_id t).sub_const M).const_mul (W i j))
    refine h.congr_deriv ?_
    simp [f1]
  have hF1w : ∀ i j t, HasDerivAt (fun t => f1 t + W i j) (f2 t) t := by
    intro i j t
    exact (hasDerivAt_exp_mul s t).add_const _
  have hLc : ContDiffAt ℝ 2 (fun x : Vec 11 => lagr Z L M s W x) 0 := by
    have h1 : ContDiffAt ℝ 2 (fun x : Vec 11 => gFam Z L s x) 0 := by
      have h := gFam_joint_contDiffAt (n := 2) Z L (s := s) (x := (0 : Vec 11)) hs hx0
      exact h.comp 0 (contDiffAt_const.prodMk contDiffAt_id)
    have h2 : ContDiffAt ℝ 2 (fun x : Vec 11 =>
        ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
          W i j * (if i < j then aFam Z L M (pairIdx.symm (i, j)) x else 0)) 0 := by
      refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j hj => ?_
      by_cases hij : i < j
      · simp only [hij, ite_true]
        have ha : ContDiffAt ℝ 2 (fun x : Vec 11 =>
            aFam Z L M (pairIdx.symm (i, j)) x) 0 := by
          have h := aFam_joint_contDiffAt (n := 2) Z L M (pairIdx.symm (i, j))
            (s := 0) (x := (0 : Vec 11)) hx0
          exact h.comp 0 (contDiffAt_const.prodMk contDiffAt_id)
        exact contDiffAt_const.mul ha
      · simp only [hij, ite_false]
        exact contDiffAt_const
    exact h1.add h2
  have hcurve : ∀ x : Vec 11, ∀ t : ℝ,
      HasDerivAt (fun t => pairSum F (P (0 + t • x)))
        (firstTerm (fun i j t => f1 t + W i j) (gc Z (L x) t) (gc1 Z (L x) t)) t := by
    intro x t
    have hfun : (fun t : ℝ => pairSum F (P (0 + t • x))) =
        fun t : ℝ => pairSum F (gc Z (L x) t) := by
      funext u; rw [hline x u]
    rw [hfun]
    exact hasDerivAt_pairSum hFw (gc_deriv Z (L x) t)
  have hfunL : lagr Z L M s W = fun x : Vec 11 => pairSum F (P x) := by
    funext x; exact lagr_eq_pairSum Z L M s W hWz x
  rw [hfunL]
  have hc2 : ContDiffAt ℝ 2 (fun x : Vec 11 => pairSum F (P x)) 0 := by
    have : (fun x : Vec 11 => pairSum F (P x)) = fun x => lagr Z L M s W x := by
      funext x; rw [lagr_eq_pairSum Z L M s W hWz x]
    rw [this]; exact hLc
  have hh := hess_eq hc2 (Eventually.of_forall (hcurve v))
    (hasDerivAt_firstTerm (F1 := fun i j t => f1 t + W i j) (F2 := fun _ _ t => f2 t) hF1w
      (by simpa [gc1_zero] using gc_deriv Z (L v) 0) (gc1_deriv Z (L v)))
  rw [hh, gc_zero, gc1_zero]
  rw [secondTerm_eq (w := W) (f := softExp s) (f1 := f1) (f2 := f2)
    (hasDerivAt_softExp hs) (fun t => hasDerivAt_exp_mul s t) (X := Z) (V := L v)]

end Sphere.Proofs.M528Work.M4
