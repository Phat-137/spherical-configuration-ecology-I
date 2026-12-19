import SphereWork.M528.D3.Coercivity
import SphereWork.M528.D3.SumCalc
import SphereWork.M528.M4.ChartBounds
import SphereWork.M528.M4.ChartAlgebra
import SphereWork.M528.D3.Weights

/-!
# Second derivative formula and coercivity assembly
-/

set_option maxHeartbeats 3000000

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set

namespace Sphere.Proofs.M528Work.M5

open Sphere Sphere.Tasks Sphere.Proofs.M528Work.M3P Sphere.Proofs.M528Work.M4
open Sphere.Proofs.M528Work.D3

private lemma two_ne_top_nat : (2 : WithTop ℕ∞) ≠ ((⊤ : ℕ∞) : WithTop ℕ∞) := by decide

/-- Second derivative of a finite weighted sum, as a continuous linear map. -/
lemma fderiv_fderiv_add_sum_fin {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {k : ℕ} (g : V → ℝ) (c : Fin k → ℝ) (a : Fin k → V → ℝ) (z : V)
    (hg : ContDiffAt ℝ 2 g z) (ha : ∀ i, ContDiffAt ℝ 2 (a i) z) :
    fderiv ℝ (fderiv ℝ (fun y => g y + ∑ i : Fin k, c i * a i y)) z =
      fderiv ℝ (fderiv ℝ g) z + ∑ i : Fin k, c i • fderiv ℝ (fderiv ℝ (a i)) z := by
  have hsumC : ContDiffAt ℝ 2 (fun y => ∑ i : Fin k, c i * a i y) z :=
    contDiffAt_sum_fin fun i => contDiffAt_const.mul (ha i)
  have hev1 : fderiv ℝ (fun y => g y + ∑ i : Fin k, c i * a i y) =ᶠ[𝓝 z]
      fun y => fderiv ℝ g y + fderiv ℝ (fun y => ∑ i : Fin k, c i * a i y) y :=
    fderiv_add_eventually hg hsumC
  have hev2 : (fun y => fderiv ℝ (fun y => ∑ i : Fin k, c i * a i y) y) =ᶠ[𝓝 z]
      fun y => ∑ i : Fin k, c i • fderiv ℝ (a i) y := by
    filter_upwards [Filter.eventually_all.mpr fun i => (ha i).eventually two_ne_top_nat] with y hy
    rw [fderiv_sum_fin (fun i => fun y => c i * a i y) y
      (fun i => ((hy i).differentiableAt (by norm_num)).const_mul (c i))]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact fderiv_const_mul ((hy i).differentiableAt (by norm_num)) (c i)
  have hev : fderiv ℝ (fun y => g y + ∑ i : Fin k, c i * a i y) =ᶠ[𝓝 z]
      fun y => fderiv ℝ g y + ∑ i : Fin k, c i • fderiv ℝ (a i) y := by
    filter_upwards [hev1, hev2] with y h1 h2
    rw [h1, h2]
  rw [hev.fderiv_eq]
  have hfg : DifferentiableAt ℝ (fderiv ℝ g) z :=
    ((hg.fderiv_right (m := 1) (by norm_num))).differentiableAt (by norm_num)
  have hfa : ∀ i, DifferentiableAt ℝ (fderiv ℝ (a i)) z := fun i =>
    ((ha i).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hsumd : DifferentiableAt ℝ (fun y => ∑ i : Fin k, c i • fderiv ℝ (a i) y) z :=
    DifferentiableAt.fun_sum fun i _ => (hfa i).const_smul (c i)
  rw [fderiv_fun_add hfg hsumd]
  congr 1
  rw [fderiv_sum_fin (fun i y => c i • fderiv ℝ (a i) y) z
    (fun i => (hfa i).const_smul (c i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := fderiv_const_smul_field (𝕜 := ℝ) (f := fderiv ℝ (a i)) (c := c i)
  change fderiv ℝ (c i • fderiv ℝ (a i)) z = c i • fderiv ℝ (fderiv ℝ (a i)) z
  exact congrArg (fun L => L z) h

/-- Sup norm squared is at most the sum of coordinate squares. -/
lemma pi_norm_sq_le_sum_sq {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    ‖u‖ ^ 2 ≤ ∑ i, (u i) ^ 2 := by
  have hsum : 0 ≤ ∑ i, (u i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hle : ‖u‖ ≤ Real.sqrt (∑ i, (u i) ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
    rw [Real.norm_eq_abs]
    exact Real.abs_le_sqrt (Finset.single_le_sum (f := fun j => (u j) ^ 2)
      (fun j _ => sq_nonneg (u j)) (Finset.mem_univ i))
  have hsq := pow_le_pow_left₀ (norm_nonneg u) hle 2
  simpa [Real.sq_sqrt hsum] using hsq

/-- Derive the uniform coercivity inequality `hcoerc` from the uniform lower
bound on the active kernel, using the explicit right-inverse complement. -/
theorem coercivity_of_hpos
    {Z : Points 7} {L : Vec 11 →ₗ[ℝ] Points 7} {M : ℝ} {K : Set ℝ}
    (hsurj : Function.Surjective (JI Z L M))
    {c1 CA : ℝ} (hc1 : 0 < c1) (hCAnn : 0 ≤ CA)
    (Lfun : ℝ → Vec 11 → ℝ)
    (hLfun : ∀ s : ℝ, Lfun s = fun x => gFam Z L s x +
      ∑ i : IF Z M, M4.lam hsurj s i * aFam Z L M i.1 x)
    (hpos : ∀ s ∈ K, ∀ v : Vec 11,
      (∀ i : IF Z M, fderiv ℝ (aFam Z L M i.1) 0 v = 0) →
        c1 * ‖v‖ ^ 2 ≤ hessAt (Lfun s) 0 v)
    (hA : ∀ s ∈ K, ∀ u w : Vec 11,
      |(fderiv ℝ (fderiv ℝ (Lfun s)) 0) u w| ≤ CA * ‖u‖ * ‖w‖) :
    ∃ Kcoer > 0, ∀ s ∈ K, ∀ v : Vec 11,
      (c1 / 8) * ‖v‖ ^ 2 ≤
        (1 / 2) * hessAt (Lfun s) 0 v +
        Kcoer * ∑ i : IF Z M, (fderiv ℝ (aFam Z L M i.1) 0 v) ^ 2 := by
  classical
  let Wsub : Submodule ℝ (Vec 11) := LinearMap.range (Rinv hsurj)
  have hcompl : IsCompl (LinearMap.ker (JI Z L M)) Wsub := by
    constructor
    · rw [disjoint_iff_inf_le]
      intro x hx
      have hx1 : JI Z L M x = 0 := hx.1
      obtain ⟨t, ht⟩ := hx.2
      have hxeq : x = Rinv hsurj t := ht.symm
      rw [hxeq, JI_Rinv hsurj t] at hx1
      rw [hxeq, hx1, map_zero]
      simp
    · rw [codisjoint_iff_le_sup]
      intro x _
      have hv : x = (x - Rinv hsurj (JI Z L M x)) + Rinv hsurj (JI Z L M x) := by abel
      rw [hv]
      refine Submodule.add_mem_sup ?_ ?_
      · rw [LinearMap.mem_ker, map_sub, JI_Rinv, sub_self]
      · exact ⟨JI Z L M x, rfl⟩
  let K0 : ℝ := ‖(Rinv hsurj).toContinuousLinearMap‖ + 1
  have hK0pos : 0 < K0 := by
    dsimp [K0]
    have := norm_nonneg (Rinv hsurj).toContinuousLinearMap
    linarith
  have hanti : ∀ w : Wsub, ‖(w : Vec 11)‖ ≤ K0 * ‖JI Z L M (w : Vec 11)‖ := by
    intro w
    obtain ⟨t, ht⟩ := w.2
    have hw : (w : Vec 11) = Rinv hsurj t := ht.symm
    have hbound : ‖Rinv hsurj t‖ ≤
        ‖(Rinv hsurj).toContinuousLinearMap‖ * ‖t‖ := by
      have h := ContinuousLinearMap.le_opNorm ((Rinv hsurj).toContinuousLinearMap) t
      simpa using h
    rw [hw, JI_Rinv hsurj t]
    have hK : ‖(Rinv hsurj).toContinuousLinearMap‖ ≤ K0 := by
      dsimp [K0]; linarith
    calc ‖Rinv hsurj t‖ ≤ ‖(Rinv hsurj).toContinuousLinearMap‖ * ‖t‖ := hbound
      _ ≤ K0 * ‖t‖ := mul_le_mul_of_nonneg_right hK (norm_nonneg t)
  let Jfin : Vec 11 →ₗ[ℝ] (Fin (Fintype.card (IF Z M)) → ℝ) :=
    { toFun := fun v a => JI Z L M v ((Fintype.equivFin (IF Z M)).symm a)
      map_add' := by intro v w; funext a; simp
      map_smul' := by intro r v; funext a; simp }
  let Kcoer : ℝ := (c1 / 2 + (2 * CA ^ 2 / c1 + CA)) * K0 ^ 2
  have hKcoer : 0 < Kcoer := by
    dsimp [Kcoer]
    have hcoef : 0 < c1 / 2 + (2 * CA ^ 2 / c1 + CA) := by
      have : 0 ≤ 2 * CA ^ 2 / c1 + CA := by positivity
      linarith
    positivity
  refine ⟨Kcoer, hKcoer, ?_⟩
  intro s hs v
  let A : Vec 11 →L[ℝ] (Vec 11 →L[ℝ] ℝ) := fderiv ℝ (fderiv ℝ (Lfun s)) 0
  have hAb : ∀ u w : Vec 11, |A u w| ≤ CA * ‖u‖ * ‖w‖ := fun u w => hA s hs u w
  have hpos' : ∀ u : Vec 11, Jfin u = 0 → c1 * ‖u‖ ^ 2 ≤ A u u := by
    intro u huJ
    have hkern : ∀ i : IF Z M, fderiv ℝ (aFam Z L M i.1) 0 u = 0 := by
      intro i
      have hJI0 : JI Z L M u i = 0 := by
        have h := congrFun huJ (Fintype.equivFin (IF Z M) i)
        simpa [Jfin] using h
      rw [← JI_apply (Z := Z) (L := L) (M := M) u i]
      exact hJI0
    have h := hpos s hs u hkern
    simpa [A, hessAt] using h
  have hkerJfin : LinearMap.ker Jfin = LinearMap.ker (JI Z L M) := by
    ext u
    constructor
    · intro hu
      rw [LinearMap.mem_ker] at hu ⊢
      funext i
      have h := congrFun hu (Fintype.equivFin (IF Z M) i)
      simpa [Jfin] using h
    · intro hu
      rw [LinearMap.mem_ker] at hu ⊢
      funext a
      have h := congrFun hu ((Fintype.equivFin (IF Z M)).symm a)
      simpa [Jfin] using h
  have hcomplJ : IsCompl (LinearMap.ker Jfin) Wsub := by rwa [hkerJfin]
  have hnorm_fin : ∀ u : IF Z M → ℝ,
      ‖(fun a => u ((Fintype.equivFin (IF Z M)).symm a))‖ = ‖u‖ := by
    intro u
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr fun a => ?_
      exact norm_le_pi_norm u ((Fintype.equivFin (IF Z M)).symm a)
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
      have h := norm_le_pi_norm (fun a => u ((Fintype.equivFin (IF Z M)).symm a))
        (Fintype.equivFin (IF Z M) i)
      simpa using h
  have hantiJ : ∀ w : Wsub, ‖(w : Vec 11)‖ ≤ K0 * ‖Jfin (w : Vec 11)‖ := by
    intro w
    have h := hanti w
    have heq : ‖Jfin (w : Vec 11)‖ = ‖JI Z L M (w : Vec 11)‖ := by
      simpa [Jfin] using hnorm_fin (JI Z L M (w : Vec 11))
    rwa [heq]
  have hquad := quadratic_coercivity_explicit A Jfin Wsub hcomplJ hc1 hCAnn hK0pos hAb hantiJ hpos' v
  have hnorm_sq : ‖Jfin v‖ ^ 2 ≤
      ∑ i : IF Z M, (fderiv ℝ (aFam Z L M i.1) 0 v) ^ 2 := by
    have h1 := pi_norm_sq_le_sum_sq (Jfin v)
    have hsum : (∑ a : Fin (Fintype.card (IF Z M)), (Jfin v a) ^ 2) =
        ∑ i : IF Z M, (JI Z L M v i) ^ 2 := by
      exact Equiv.sum_comp (Fintype.equivFin (IF Z M)).symm
        (fun i : IF Z M => (JI Z L M v i) ^ 2)
    have h2 : (∑ i : IF Z M, (JI Z L M v i) ^ 2) =
        ∑ i : IF Z M, (fderiv ℝ (aFam Z L M i.1) 0 v) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [JI_apply]
    rw [hsum, h2] at h1
    exact h1
  have hAeq : A v v = hessAt (Lfun s) 0 v := rfl
  have hKcoer_nn : 0 ≤ Kcoer := hKcoer.le
  have hbound : Kcoer * ‖Jfin v‖ ^ 2 ≤
      Kcoer * ∑ i : IF Z M, (fderiv ℝ (aFam Z L M i.1) 0 v) ^ 2 :=
    mul_le_mul_of_nonneg_left hnorm_sq hKcoer_nn
  have h' : (c1 / 8) * ‖v‖ ^ 2 ≤
      (1 / 2) * A v v + Kcoer * ‖Jfin v‖ ^ 2 := by
    simpa [Kcoer] using hquad
  rw [hAeq] at h'
  linarith

end Sphere.Proofs.M528Work.M5
