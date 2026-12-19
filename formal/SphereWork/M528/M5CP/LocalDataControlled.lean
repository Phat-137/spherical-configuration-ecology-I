import SphereWork.M528.D3.CriterionFinal
import SphereWork.M528.D3.Coercivity
import SphereWork.M528.D3.SumCalc
import SphereWork.M528.M4.ChartBounds
import SphereWork.M528.M4.ChartAlgebra
import SphereWork.M528.M2Final.Weights
import SphereWork.M528.M2Final.DerivCLM
import SphereWork.M528.M2Final.LocalDataBranch
import SphereWork.M528.M5.ChartHessianBound
import SphereWork.M528.M3P.Sym

/-!
# Controlled local-criterion data on a branch chart

Generic construction of `D3.LocalData 11 49` from an explicit chart `L`, an
explicit right inverse `RJI` of `JI`, uniform multiplier bounds, and uniform
derivative bounds.  The construction returns the data with its fields fixed to
the supplied constants, so the caller can keep a uniform radius estimate.
-/

set_option maxHeartbeats 8000000

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set

namespace Sphere.Proofs.M528Work.M5CP

open Sphere Sphere.Tasks
open Sphere.Proofs.M528Work.M3P
open Sphere.Proofs.M528Work.D3
open Sphere.Proofs.M528Work.M2Final

/-- Coercivity from a controlled right inverse of the active Jacobian. -/
lemma coercivity_of_RJI
    {Z : Points 7} {L : Vec 11 →ₗ[ℝ] Points 7} {M : ℝ} {K : Set ℝ}
    (hsurj : Function.Surjective (JI Z L M))
    (RJI : ((IF Z M) → ℝ) →L[ℝ] Vec 11)
    (hRJI : ∀ t, JI Z L M (RJI t) = t)
    (Lfun : ℝ → Vec 11 → ℝ)
    {c1 CA : ℝ} (hc1 : 0 < c1) (hCAnn : 0 ≤ CA)
    (hpos : ∀ s ∈ K, ∀ v : Vec 11,
      (∀ i : IF Z M, fderiv ℝ (M4.aFam Z L M i.1) 0 v = 0) →
        c1 * ‖v‖ ^ 2 ≤ hessAt (Lfun s) 0 v)
    (hA : ∀ s ∈ K, ∀ u w : Vec 11,
      |(fderiv ℝ (fderiv ℝ (Lfun s)) 0) u w| ≤ CA * ‖u‖ * ‖w‖) :
    let Kcoer : ℝ := (c1 / 2 + (2 * CA ^ 2 / c1 + CA)) * (‖RJI‖ + 1) ^ 2
    0 < Kcoer ∧ ∀ s ∈ K, ∀ v : Vec 11,
      (c1 / 8) * ‖v‖ ^ 2 ≤
        (1 / 2) * hessAt (Lfun s) 0 v +
          Kcoer * ∑ i : IF Z M, (fderiv ℝ (M4.aFam Z L M i.1) 0 v) ^ 2 := by
  classical
  let Wsub : Submodule ℝ (Vec 11) := LinearMap.range RJI.toLinearMap
  have hRJI_mem : ∀ t : (IF Z M) → ℝ, RJI t ∈ Wsub := fun t => ⟨t, rfl⟩
  have hcompl : IsCompl (LinearMap.ker (JI Z L M)) Wsub := by
    constructor
    · rw [disjoint_iff_inf_le]
      intro x hx
      have hx1 : JI Z L M x = 0 := hx.1
      obtain ⟨t, ht⟩ := hx.2
      have hxeq : x = RJI t := ht.symm
      rw [hxeq, hRJI t] at hx1
      rw [hxeq, hx1, map_zero]
      simp
    · rw [codisjoint_iff_le_sup]
      intro x _
      have hv : x = (x - RJI (JI Z L M x)) + RJI (JI Z L M x) := by abel
      rw [hv]
      refine Submodule.add_mem_sup ?_ ?_
      · rw [LinearMap.mem_ker, map_sub, hRJI, sub_self]
      · exact ⟨JI Z L M x, rfl⟩
  let K0 : ℝ := ‖RJI‖ + 1
  have hK0pos : 0 < K0 := by
    dsimp [K0]
    have := norm_nonneg RJI
    linarith
  have hanti : ∀ w : Wsub, ‖(w : Vec 11)‖ ≤ K0 * ‖JI Z L M (w : Vec 11)‖ := by
    intro w
    obtain ⟨t, ht⟩ := w.2
    have hw : (w : Vec 11) = RJI t := ht.symm
    rw [hw, hRJI t]
    have h1 : ‖RJI t‖ ≤ ‖RJI‖ * ‖t‖ := RJI.le_opNorm t
    have h2 : ‖RJI‖ ≤ K0 := by dsimp [K0]; linarith
    calc ‖RJI t‖ ≤ ‖RJI‖ * ‖t‖ := h1
      _ ≤ K0 * ‖t‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg t)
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
  refine ⟨hKcoer, ?_⟩
  intro s hs v
  let A : Vec 11 →L[ℝ] (Vec 11 →L[ℝ] ℝ) := fderiv ℝ (fderiv ℝ (Lfun s)) 0
  have hAb : ∀ u w : Vec 11, |A u w| ≤ CA * ‖u‖ * ‖w‖ := fun u w => hA s hs u w
  have hpos' : ∀ u : Vec 11, Jfin u = 0 → c1 * ‖u‖ ^ 2 ≤ A u u := by
    intro u huJ
    have hkern : ∀ i : IF Z M, fderiv ℝ (M4.aFam Z L M i.1) 0 u = 0 := by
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
  have hnorm_fin : ∀ u : (IF Z M) → ℝ,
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
  have hquad := quadratic_coercivity_explicit A Jfin Wsub hcomplJ hc1 hCAnn hK0pos
    hAb hantiJ hpos' v
  have hnorm_sq : ‖Jfin v‖ ^ 2 ≤
      ∑ i : IF Z M, (fderiv ℝ (M4.aFam Z L M i.1) 0 v) ^ 2 := by
    have h1 := norm_vec_sq_le_sum_sq (Jfin v)
    have hsum : (∑ a : Fin (Fintype.card (IF Z M)), (Jfin v a) ^ 2) =
        ∑ i : IF Z M, (JI Z L M v i) ^ 2 := by
      exact Equiv.sum_comp (Fintype.equivFin (IF Z M)).symm
        (fun i : IF Z M => (JI Z L M v i) ^ 2)
    have h2 : (∑ i : IF Z M, (JI Z L M v i) ^ 2) =
        ∑ i : IF Z M, (fderiv ℝ (M4.aFam Z L M i.1) 0 v) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [JI_apply]
    rw [hsum, h2] at h1
    exact h1
  have hAeq : A v v = hessAt (Lfun s) 0 v := rfl
  have hKcoer_nn : 0 ≤ Kcoer := hKcoer.le
  have hbound : Kcoer * ‖Jfin v‖ ^ 2 ≤
      Kcoer * ∑ i : IF Z M, (fderiv ℝ (M4.aFam Z L M i.1) 0 v) ^ 2 :=
    mul_le_mul_of_nonneg_left hnorm_sq hKcoer_nn
  have h' : (c1 / 8) * ‖v‖ ^ 2 ≤
      (1 / 2) * A v v + Kcoer * ‖Jfin v‖ ^ 2 := by
    simpa [Kcoer, K0] using hquad
  rw [hAeq] at h'
  have hfinal : (c1 / 8) * ‖v‖ ^ 2 ≤
      (1 / 2) * hessAt (Lfun s) 0 v +
        Kcoer * ∑ i : IF Z M, (fderiv ℝ (M4.aFam Z L M i.1) 0 v) ^ 2 :=
    h'.trans (add_le_add le_rfl hbound)
  simpa [Kcoer, K0] using hfinal

end Sphere.Proofs.M528Work.M5CP

namespace Sphere.Proofs.M528Work.M5CP

open Sphere Sphere.Tasks
open Sphere.Proofs.M528Work.M3P
open Sphere.Proofs.M528Work.D3
open Sphere.Proofs.M528Work.M2Final

/-- Generic controlled `D3.LocalData 11 49` construction. -/
theorem controlled_localData
    {Z : Points 7} {L : Vec 11 →ₗ[ℝ] Points 7} {M c : ℝ} {K : Set ℝ}
    (hKcomp : IsCompact K) (hKne : K.Nonempty) (hKpos : ∀ s ∈ K, 0 < s)
    (hc : 0 < c)
    (hZc : Configuration Z) (hZmax : MaxLe Z M) (hfull : FullRank Z)
    (hLinj : Function.Injective L)
    (hLrange : Set.range L = {v | normalSlice Z v})
    (hrow : RowFull Z M) (hIne : (IF Z M).Nonempty)
    (hsurj : Function.Surjective (JI Z L M))
    (RJI : ((IF Z M) → ℝ) →L[ℝ] Vec 11)
    (hRJI : ∀ t, JI Z L M (RJI t) = t)
    {r0 G2 LG A1 A2 LA lmin0 lmax0 c1 : ℝ}
    (hr0 : 0 < r0) (hr0L : ‖L.toContinuousLinearMap‖ * r0 < 1)
    (hG2nn : 0 ≤ G2) (hLGnn : 0 ≤ LG) (hA1nn : 0 ≤ A1) (hA2nn : 0 ≤ A2)
    (hLAnn : 0 ≤ LA)
    (hlmin0 : 0 < lmin0) (hlmax0 : 0 < lmax0) (hc1 : 0 < c1)
    (hpc : ∀ s ∈ K, positiveContact7 Z M (softExp s))
    (hlam_bounds : ∀ s ∈ K, ∀ i : IF Z M,
      lmin0 ≤ lam hsurj s i ∧ lam hsurj s i ≤ lmax0)
    (hG2b : ∀ s ∈ K, ∀ x ∈ Metric.closedBall (0 : Vec 11) r0,
      ‖fderiv ℝ (fderiv ℝ (M4.gFam Z L s)) x‖ ≤ G2)
    (hLGb : ∀ s ∈ K, ∀ x ∈ Metric.closedBall (0 : Vec 11) r0,
      ∀ z ∈ Metric.closedBall (0 : Vec 11) r0,
        ‖fderiv ℝ (fderiv ℝ (M4.gFam Z L s)) x -
          fderiv ℝ (fderiv ℝ (M4.gFam Z L s)) z‖ ≤ LG * ‖x - z‖)
    (hA1b : ∀ m : Fin 49, ∀ x ∈ Metric.closedBall (0 : Vec 11) r0,
      ‖fderiv ℝ (M4.aFam Z L M m) x‖ ≤ A1)
    (hA2b : ∀ m : Fin 49, ∀ x ∈ Metric.closedBall (0 : Vec 11) r0,
      ‖fderiv ℝ (fderiv ℝ (M4.aFam Z L M m)) x‖ ≤ A2)
    (hLAb : ∀ m : Fin 49, ∀ x ∈ Metric.closedBall (0 : Vec 11) r0,
      ∀ z ∈ Metric.closedBall (0 : Vec 11) r0,
        ‖fderiv ℝ (fderiv ℝ (M4.aFam Z L M m)) x -
          fderiv ℝ (fderiv ℝ (M4.aFam Z L M m)) z‖ ≤ LA * ‖x - z‖)
    (hpos : ∀ s ∈ K, ∀ v : Vec 11,
      (∀ i : IF Z M, fderiv ℝ (M4.aFam Z L M i.1) 0 v = 0) →
        c1 * ‖v‖ ^ 2 ≤ hessAt (fun x => M4.gFam Z L s x +
          ∑ i : IF Z M, lam hsurj s i * M4.aFam Z L M i.1 x) 0 v) :
    let CA : ℝ := G2 + 49 * lmax0 * A2
    ∃ D : LocalData 11 49,
      D.K = K ∧ D.I = IF Z M ∧ D.c = c ∧
      D.g = (fun s x => M4.gFam Z L s x) ∧
      D.a = (fun m x => M4.aFam Z L M m x) ∧
      D.r0 = r0 ∧ D.G2 = G2 ∧ D.LG = LG ∧ D.A1 = A1 ∧ D.A2 = A2 ∧ D.LA = LA ∧
      D.lmin = lmin0 ∧ D.lmax = lmax0 ∧ D.c1 = c1 ∧
      D.Kcoer = (c1 / 2 + (2 * CA ^ 2 / c1 + CA)) * (‖RJI‖ + 1) ^ 2 := by
  classical
  let CA : ℝ := G2 + 49 * lmax0 * A2
  -- the comparison vector `y(s)` from the controlled right inverse
  let yfun : ℝ → Vec 11 := fun s =>
    RJI (fun i : IF Z M => Real.log (lam hsurj s i / c))
  have hJI_y : ∀ s ∈ K, JI Z L M (yfun s) =
      fun i : IF Z M => Real.log (lam hsurj s i / c) := by
    intro s hs
    exact hRJI _
  have hderiv_y : ∀ s ∈ K, ∀ i : IF Z M,
      fderiv ℝ (M4.aFam Z L M i.1) 0 (yfun s) =
        Real.log (lam hsurj s i / c) := by
    intro s hs i
    have h := congrFun (hJI_y s hs) i
    simpa [JI_apply] using h
  have hweight_eq : ∀ s ∈ K, ∀ i : IF Z M,
      c * Real.exp (fderiv ℝ (M4.aFam Z L M i.1) 0 (yfun s)) = lam hsurj s i := by
    intro s hs i
    rw [hderiv_y s hs i]
    have hposi : 0 < lam hsurj s i := lt_of_lt_of_le hlmin0 (hlam_bounds s hs i).1
    rw [Real.exp_log (div_pos hposi hc)]
    field_simp
  -- norm bound for `yfun`
  let Mlog : ℝ := max |Real.log (lmin0 / c)| |Real.log (lmax0 / c)|
  have hMlog_nn : 0 ≤ Mlog := le_max_of_le_left (abs_nonneg _)
  let Y0 : ℝ := ‖RJI‖ * Mlog + 1
  have hY0_nn : 0 ≤ Y0 := by
    dsimp [Y0]
    have h1 : 0 ≤ ‖RJI‖ * Mlog := mul_nonneg (norm_nonneg _) hMlog_nn
    linarith
  have hy_bound : ∀ s ∈ K, ‖yfun s‖ ≤ Y0 := by
    intro s hs
    have hnorm := RJI.le_opNorm (fun i : IF Z M => Real.log (lam hsurj s i / c))
    have hlog_norm : ‖(fun i : IF Z M => Real.log (lam hsurj s i / c))‖ ≤ Mlog := by
      rw [pi_norm_le_iff_of_nonneg hMlog_nn]
      intro i
      have hb := hlam_bounds s hs i
      have hcpos : 0 < c := hc
      have ha : 0 < lmin0 / c := div_pos hlmin0 hcpos
      have hbpos : 0 < lmax0 / c := div_pos hlmax0 hcpos
      have h1 : lmin0 / c ≤ lam hsurj s i / c :=
        div_le_div_of_nonneg_right hb.1 hcpos.le
      have h2 : lam hsurj s i / c ≤ lmax0 / c :=
        div_le_div_of_nonneg_right hb.2 hcpos.le
      have := M2Final.abs_log_le_max ha h1 h2 hbpos
      simpa only [Real.norm_eq_abs] using this
    have h1 : ‖yfun s‖ ≤ ‖RJI‖ *
        ‖(fun i : IF Z M => Real.log (lam hsurj s i / c))‖ := hnorm
    have h2 : ‖RJI‖ * ‖(fun i : IF Z M => Real.log (lam hsurj s i / c))‖
        ≤ ‖RJI‖ * Mlog :=
      mul_le_mul_of_nonneg_left hlog_norm (norm_nonneg _)
    dsimp [Y0]
    linarith [h1, h2]
  -- inactive gap
  have inactive_lt : ∀ i : Fin 49, i ∉ IF Z M → M4.aFam Z L M i 0 < 0 := by
    intro i hi
    rw [M2Final.aFam_zero_eq]
    by_cases hltp : (pairIdx i).1 < (pairIdx i).2
    · simp only [hltp, ite_true]
      have hle := hZmax (pairIdx i).1 (pairIdx i).2 hltp
      have hne' : ⟪Z (pairIdx i).1, Z (pairIdx i).2⟫ ≠ M := by
        intro heq
        exact hi ((M2Final.mem_IF_iff (Z := Z) (M := M) i).mpr ⟨hltp, heq⟩)
      exact sub_neg.mpr (lt_of_le_of_ne hle hne')
    · simp [hltp]
  obtain ⟨eta, heta_pos, hneg_inactive⟩ : ∃ eta > 0, ∀ i ∉ IF Z M, M4.aFam Z L M i 0 ≤ -eta := by
    classical
    let S : Finset (Fin 49) := Finset.univ.filter (fun i : Fin 49 => i ∉ IF Z M)
    by_cases hS : S.Nonempty
    · obtain ⟨i0, hi0S, hmax⟩ := Finset.exists_max_image S (fun i : Fin 49 => M4.aFam Z L M i 0) hS
      have hi0not : i0 ∉ IF Z M := (Finset.mem_filter.mp hi0S).2
      refine ⟨-M4.aFam Z L M i0 0, by linarith [inactive_lt i0 hi0not], fun i hi => ?_⟩
      have hiS : i ∈ S := by simp [S, hi]
      have hle := hmax i hiS
      linarith
    · refine ⟨1, one_pos, fun i hi => ?_⟩
      exfalso
      apply hS
      exact ⟨i, by simp [S, hi]⟩
  -- smoothness on the ball
  have hxlt_of_mem : ∀ x ∈ Metric.closedBall (0 : Vec 11) r0, ∀ i : Fin 7,
      ‖L x i‖ < 1 := fun x hx i => M4.L_apply_norm_lt hr0L hx i
  have hgC2_D : ∀ s ∈ K, ∀ x ∈ Metric.closedBall (0 : Vec 11) r0,
      ContDiffAt ℝ 2 (M4.gFam Z L s) x := by
    intro s hs x hx
    have h := M4.gFam_joint_contDiffAt (n := 2) Z L (s := s) (x := x)
      (hKpos s hs).ne' (hxlt_of_mem x hx)
    exact h.comp x (contDiffAt_const.prodMk contDiffAt_id)
  have haC2_D : ∀ i : Fin 49, ∀ x ∈ Metric.closedBall (0 : Vec 11) r0,
      ContDiffAt ℝ 2 (M4.aFam Z L M i) x := by
    intro i x hx
    have h := M4.aFam_joint_contDiffAt (n := 2) Z L M i (s := 0) (x := x)
      (hxlt_of_mem x hx)
    exact h.comp x (contDiffAt_const.prodMk contDiffAt_id)
  -- stationarity
  have hkill : ∀ s ∈ K, ∀ v : Vec 11, JI Z L M v = 0 →
      fderiv ℝ (M4.gFam Z L s) 0 v = 0 := by
    intro s hs v hv
    obtain ⟨W, hW⟩ := hpc s hs
    have htan : Tangent Z (L v) := (normal_of_range hLrange v).1
    have h1 := hW.2.1 (L v) htan
    rw [M4.gFam_fderiv_zero hZc.2 L (hKpos s hs).ne']
    have hsum0 : (∑ p : Fin 7, ∑ q ∈ Finset.univ.filter (fun q : Fin 7 => p < q),
        W p q * edgeD Z (L v) p q) = 0 := by
      rw [M2Final.sum_act_filter_eq_sum_IF (Z := Z) (M := M)
        (fun p q => W p q * edgeD Z (L v) p q)]
      · refine Finset.sum_eq_zero fun i _ => ?_
        have h0 : JI Z L M v i = 0 := congrFun hv i
        rw [M2Final.JI_apply_edgeD hZc.2 v i] at h0
        rw [h0, mul_zero]
      · intro p q hpq hne
        have hz := (hW.1 p q hpq).2 hne
        rw [hz, zero_mul]
    linarith
  have hstat_D : ∀ s ∈ K, ∀ v : Vec 11,
      fderiv ℝ (M4.gFam Z L s) 0 v +
        ∑ i ∈ IF Z M,
          (c * Real.exp (fderiv ℝ (M4.aFam Z L M i) 0 (yfun s))) *
            fderiv ℝ (M4.aFam Z L M i) 0 v = 0 := by
    intro s hs v
    have hspec := lam_spec (Z := Z) (L := L) (M := M) hsurj (hkill s hs) v
    rw [← Finset.sum_coe_sort (s := IF Z M)
      (f := fun i : Fin 49 => (c * Real.exp (fderiv ℝ (M4.aFam Z L M i) 0 (yfun s))) *
        fderiv ℝ (M4.aFam Z L M i) 0 v)]
    have hcongr : (∑ i : IF Z M,
        (c * Real.exp (fderiv ℝ (M4.aFam Z L M i.1) 0 (yfun s))) *
          fderiv ℝ (M4.aFam Z L M i.1) 0 v) =
        ∑ i : IF Z M, lam hsurj s i * JI Z L M v i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hweight_eq s hs i]
      rfl
    rw [hcongr, hspec]
    ring
  -- Hessian bound on the chart Lagrangian
  have hwt_nn : ∀ s ∈ K, ∀ i : IF Z M, 0 ≤ lam hsurj s i := by
    intro s hs i
    exact le_trans hlmin0.le (hlam_bounds s hs i).1
  have hwt_le : ∀ s ∈ K, ∀ i : IF Z M, lam hsurj s i ≤ lmax0 := by
    intro s hs i
    exact (hlam_bounds s hs i).2
  have hA_bound := M5.chart_hessian_op_bound (Z := Z) (L := L) (M := M) (K := K)
    (wt := fun s i => lam hsurj s i) (r0 := r0) (G2 := G2) (A2 := A2) (lmax := lmax0)
    hr0.le hr0L (fun s hs => (hKpos s hs).ne') hG2b hA2b hG2nn hA2nn hlmax0.le
    hwt_nn hwt_le
  have hcard_le : (Fintype.card (IF Z M) : ℝ) ≤ 49 := by
    have hcard : (IF Z M).card ≤ 49 := by
      have := Finset.card_le_univ (IF Z M)
      simpa using this
    have hcard' : Fintype.card (IF Z M) = (IF Z M).card := by
      simp [Fintype.card_coe]
    exact_mod_cast (by omega : Fintype.card (IF Z M) ≤ 49)
  have hCA_nn : 0 ≤ CA := by
    dsimp [CA]
    have h49 : 0 ≤ 49 * lmax0 * A2 := by
      have : 0 ≤ 49 * lmax0 := mul_nonneg (by norm_num) hlmax0.le
      exact mul_nonneg this hA2nn
    linarith
  let Fs : ℝ → Vec 11 → ℝ := fun s x =>
    M4.gFam Z L s x + ∑ i ∈ IF Z M,
      (c * Real.exp (fderiv ℝ (M4.aFam Z L M i) 0 (yfun s))) * M4.aFam Z L M i x
  have hFs_exp : ∀ s ∈ K, Fs s = fun x =>
      M4.gFam Z L s x + ∑ i : IF Z M, lam hsurj s i * M4.aFam Z L M i.1 x := by
    intro s hs
    funext x
    dsimp [Fs]
    congr 1
    rw [← Finset.sum_coe_sort (s := IF Z M)
      (f := fun i : Fin 49 =>
        (c * Real.exp (fderiv ℝ (M4.aFam Z L M i) 0 (yfun s))) * M4.aFam Z L M i x)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hweight_eq s hs i]
  have hA_Fs : ∀ s ∈ K, ∀ u w : Vec 11,
      |(fderiv ℝ (fderiv ℝ (Fs s)) 0) u w| ≤ CA * ‖u‖ * ‖w‖ := by
    intro s hs u w
    have h := hA_bound s hs u w
    have hfun : Fs s = fun x => M4.gFam Z L s x +
        ∑ i : IF Z M, lam hsurj s i * M4.aFam Z L M i.1 x := hFs_exp s hs
    have h' : |(fderiv ℝ (fderiv ℝ (fun x => M4.gFam Z L s x +
        ∑ i : IF Z M, lam hsurj s i * M4.aFam Z L M i.1 x)) 0) u w| ≤
        (G2 + (Fintype.card (IF Z M) : ℝ) * lmax0 * A2) * ‖u‖ * ‖w‖ := h
    have hcoef : (G2 + (Fintype.card (IF Z M) : ℝ) * lmax0 * A2) ≤ CA := by
      dsimp [CA]
      have hmul : (Fintype.card (IF Z M) : ℝ) * lmax0 * A2 ≤ 49 * lmax0 * A2 := by
        have hnn : 0 ≤ lmax0 * A2 := mul_nonneg hlmax0.le hA2nn
        have := mul_le_mul_of_nonneg_right hcard_le hnn
        nlinarith
      linarith
    have hprod : (G2 + (Fintype.card (IF Z M) : ℝ) * lmax0 * A2) * ‖u‖ * ‖w‖ ≤
        CA * ‖u‖ * ‖w‖ := by
      have hnn : 0 ≤ ‖u‖ * ‖w‖ := mul_nonneg (norm_nonneg u) (norm_nonneg w)
      have := mul_le_mul_of_nonneg_right hcoef hnn
      nlinarith
    calc |(fderiv ℝ (fderiv ℝ (Fs s)) 0) u w|
        = |(fderiv ℝ (fderiv ℝ (fun x => M4.gFam Z L s x +
            ∑ i : IF Z M, lam hsurj s i * M4.aFam Z L M i.1 x)) 0) u w| := by
          rw [hfun]
      _ ≤ CA * ‖u‖ * ‖w‖ := h'.trans hprod
  have hpos_Fs : ∀ s ∈ K, ∀ v : Vec 11,
      (∀ i : IF Z M, fderiv ℝ (M4.aFam Z L M i.1) 0 v = 0) →
        c1 * ‖v‖ ^ 2 ≤ hessAt (Fs s) 0 v := by
    intro s hs v hv
    have h := hpos s hs v hv
    rw [← hFs_exp s hs] at h
    exact h
  -- coercivity
  obtain ⟨hKcoer_pos, hcoerc_D⟩ :=
    coercivity_of_RJI (Z := Z) (L := L) (M := M) (K := K) hsurj RJI hRJI Fs
      hc1 hCA_nn hpos_Fs hA_Fs
  let Kcoer : ℝ := (c1 / 2 + (2 * CA ^ 2 / c1 + CA)) * (‖RJI‖ + 1) ^ 2
  have hcoerc_D' : ∀ s ∈ K, ∀ v : Vec 11,
      (c1 / 8) * ‖v‖ ^ 2 ≤
        (1 / 2) * hessAt (Fs s) 0 v +
          Kcoer * ∑ i : IF Z M, (fderiv ℝ (M4.aFam Z L M i.1) 0 v) ^ 2 := by
    intro s hs v
    exact hcoerc_D s hs v
  -- assemble the data
  let D : LocalData 11 49 :=
    { K := K
      hKne := hKne
      g := fun s x => M4.gFam Z L s x
      a := fun i x => M4.aFam Z L M i x
      c := c
      hc := hc
      I := IF Z M
      hIne := hIne
      hk := by norm_num
      y := yfun
      r0 := r0
      G2 := G2
      LG := LG
      A1 := A1
      A2 := A2
      LA := LA
      η := eta
      Y0 := Y0
      lmin := lmin0
      lmax := lmax0
      c1 := c1
      Kcoer := Kcoer
      hr0 := hr0
      hη := heta_pos
      hLG := hLGnn
      hLA := hLAnn
      hA1 := hA1nn
      hA2 := hA2nn
      hG2 := hG2nn
      hY0 := hY0_nn
      hlmin := hlmin0
      hlmax := hlmax0
      hc1 := hc1
      hKcoer := hKcoer_pos
      haI := by
        intro i
        rw [M2Final.aFam_zero_eq_zero_iff (Z := Z) (L := L) (M := M)]
        exact (M2Final.mem_IF_iff (Z := Z) (M := M) i).symm
      ha_neg := by
        intro i hi
        exact hneg_inactive i hi
      hgC2 := hgC2_D
      hg2 := by
        intro s hs x hx
        exact hG2b s hs x hx
      hgLip := by
        intro s hs x hx z hz
        exact hLGb s hs x hx z hz
      haC2 := haC2_D
      ha1 := by
        intro i x hx
        exact hA1b i x hx
      ha2 := by
        intro i x hx
        exact hA2b i x hx
      haLip := by
        intro i x hx z hz
        exact hLAb i x hx z hz
      hy := hy_bound
      hlam := by
        intro s hs i hi
        rw [hweight_eq s hs ⟨i, hi⟩]
        exact hlam_bounds s hs ⟨i, hi⟩
      hstat := by
        intro s hs v
        exact hstat_D s hs v
      hpos := by
        intro s hs v hv
        have h := hpos_Fs s hs v (fun i => hv i.1 i.2)
        simpa [Fs] using h
      hcoerc := by
        intro s hs v
        have hsum : (∑ i ∈ IF Z M, (fderiv ℝ (M4.aFam Z L M i) 0 v) ^ 2) =
            ∑ i : IF Z M, (fderiv ℝ (M4.aFam Z L M i.1) 0 v) ^ 2 := by
          rw [← Finset.sum_coe_sort (s := IF Z M)
            (f := fun i : Fin 49 => (fderiv ℝ (M4.aFam Z L M i) 0 v) ^ 2)]
        have h := hcoerc_D' s hs v
        rw [hsum]
        simpa [Fs] using h }
  exact ⟨D, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Sphere.Proofs.M528Work.M5CP
