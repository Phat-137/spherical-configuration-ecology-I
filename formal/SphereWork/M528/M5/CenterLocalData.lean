import SphereWork.M528.M5.ChartLocalData
import SphereWork.M528.M5.CoercivityAssembly
import SphereWork.M528.M5.ChartHessianBound
import SphereWork.M528.M5.WitnessUnique
import SphereWork.M528.M3Win.WindowKKTData
import SphereWork.M528.M3Win.WindowGeometry
import SphereWork.M528.M3Win.WindowCenterContact

/-!
# Local criterion data on the centre branch
-/

set_option maxHeartbeats 8000000

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set

namespace Sphere.Proofs.M528Work.M5

open Sphere Sphere.Tasks Sphere.Proofs.M528Work.M3P Sphere.Proofs.M528Work.M4
open Sphere.Proofs.M528Work.D3

/-- First variation identity for the centre weights. -/
lemma centerW_first_order
    {δ : ℝ} (hδ : 0 < δ) (hM1 : codeM + δ < 1 / 4)
    {s : ℝ} (hs : 0 < s) {v : Points 7}
    (hv : Tangent (Sphere.Work.M529.centerZ δ) v) :
    firstVar (softExp s) (Sphere.Work.M529.centerZ δ) v +
      ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
        Sphere.Work.M529.centerW s δ i j *
          edgeD (Sphere.Work.M529.centerZ δ) v i j = 0 := by
  simpa [Sphere.Work.M529.centerW] using
    (Sphere.Proofs.M529Work.M3.center_first_order (δ := δ) hδ hM1 (s := s) hs hv)

/-- The centre weights vanish off the nine active contacts. -/
lemma centerW_zero_inactive
    {δ : ℝ} (hδ : 0 < δ) (hM1 : codeM + δ < 1 / 4)
    {s : ℝ} {i j : Fin 7} (hij : i < j)
    (hne : ⟪Sphere.Work.M529.centerZ δ i, Sphere.Work.M529.centerZ δ j⟫ ≠ codeM + δ) :
    Sphere.Work.M529.centerW s δ i j = 0 := by
  have hnot : ¬ ((i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 3) ∨ (i = 0 ∧ j = 5) ∨
      (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 6) ∨ (i = 2 ∧ j = 3) ∨
      (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 6)) := by
    intro h
    exact hne ((Sphere.Proofs.M529Work.M3.center_active_iff hδ hM1 i j hij).mpr h)
  simpa [Sphere.Work.M529.centerW] using
    Sphere.Work.M529.wCenter_eq_zero_of_not_active
      (s := s) (M := codeM + δ) (b := Sphere.Proofs.M529Work.M3.centerB (codeM + δ))
      (x := Real.sqrt (1 - Sphere.Proofs.M529Work.M3.centerB (codeM + δ) ^ 2) /
        Real.sqrt (1 - (codeM + δ) ^ 2))
      (y := Real.sqrt (1 - (codeM + δ) ^ 2) /
        Real.sqrt (1 - Sphere.Proofs.M529Work.M3.centerB (codeM + δ) ^ 2))
      (r := Real.sqrt (1 - (codeM + δ) ^ 2))
      (R := Real.sqrt (1 - Sphere.Proofs.M529Work.M3.centerB (codeM + δ) ^ 2)) hnot

/-- The centre weights vanish on non-upper-triangular pairs. -/
lemma centerW_zero_not_lt {δ s : ℝ} {i j : Fin 7} (hij : ¬ i < j) :
    Sphere.Work.M529.centerW s δ i j = 0 := by
  unfold Sphere.Work.M529.centerW
  apply Sphere.Work.M529.wCenter_eq_zero_of_not_active
  intro h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hij (by decide)

/-- Local criterion data for the centre branch, given the uniform second
variation bound on the window. -/
theorem center_localData
    (hM521 : M521) (hM523 : M523)
    {δ ρL ρU c0 c : ℝ} (hδ : 0 < δ) (hδM : codeM + δ < 1 / 4) (hc : 0 < c)
    (hs1pos : 0 < sevenThreshold + ρL * δ)
    (hρle : ρL ≤ ρU) (hc0 : 0 < c0)
    (hcfg : Configuration (Sphere.Work.M529.centerZ δ))
    (hmax : MaxLe (Sphere.Work.M529.centerZ δ) (codeM + δ))
    (hfull : FullRank (Sphere.Work.M529.centerZ δ))
    (hrow : RowFull (Sphere.Work.M529.centerZ δ) (codeM + δ))
    (hpc : ∀ s ∈ Set.Icc (sevenThreshold + ρL * δ) (sevenThreshold + ρU * δ),
      positiveContact7 (Sphere.Work.M529.centerZ δ) (codeM + δ) (softExp s))
    (hsecond : ∀ ρ ∈ Set.Icc ρL ρU,
      let s := sevenThreshold + ρ * δ
      ∀ v : Points 7, Tangent (Sphere.Work.M529.centerZ δ) v →
        normalSlice (Sphere.Work.M529.centerZ δ) v →
        (∀ i j : Fin 7, i < j → ⟪Sphere.Work.M529.centerZ δ i,
          Sphere.Work.M529.centerZ δ j⟫ = codeM + δ →
            edgeD (Sphere.Work.M529.centerZ δ) v i j = 0) →
        c0 * δ * ‖v‖ ^ 2 ≤
          secondVar (softExp s) (Sphere.Work.M529.centerZ δ) v +
            ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
              Sphere.Work.M529.centerW s δ i j *
                (2 * ⟪v i, v j⟫ - (codeM + δ) * (‖v i‖ ^ 2 + ‖v j‖ ^ 2))) :
    ∃ (L : Vec 11 →ₗ[ℝ] Points 7), Function.Injective L ∧
      Set.range L = {v | normalSlice (Sphere.Work.M529.centerZ δ) v} ∧
      ∃ D : LocalData 11 49,
        D.K = Set.Icc (sevenThreshold + ρL * δ) (sevenThreshold + ρU * δ) ∧
        D.g = gFam (Sphere.Work.M529.centerZ δ) L ∧
        D.a = aFam (Sphere.Work.M529.centerZ δ) L (codeM + δ) ∧
        D.c = c := by
  classical
  let Z := Sphere.Work.M529.centerZ δ
  let M := codeM + δ
  let K := Set.Icc (sevenThreshold + ρL * δ) (sevenThreshold + ρU * δ)
  obtain ⟨L, hLinj, hLrange⟩ := shape_coordinates (n := 7) hcfg hfull
  have hsurj : Function.Surjective (JI Z L M) :=
    JI_surjective hcfg hfull hLrange hrow
  -- positive multipliers and uniform bounds
  have hposlam : ∀ s ∈ K, ∀ i : IF Z M, 0 < M4.lam hsurj s i := by
    intro s hs i
    have hsne : s ≠ 0 := by
      linarith [hs1pos, hs.1]
    exact lam_eq_witness_pos hcfg hfull hLrange hrow hsurj hsne (hpc s hs) i
  obtain ⟨lmin, lmax, hlminpos, hlmaxpos, hlam_bounds⟩ :=
    lam_uniform_bounds (M := M) hcfg.2 hsurj isCompact_Icc
      ⟨sevenThreshold + ρL * δ, Set.left_mem_Icc.mpr (by
        have := mul_le_mul_of_nonneg_right hρle hδ.le; linarith)⟩
      (fun s hs => by linarith [hs1pos, hs.1]) hposlam
  -- antilipschitz constant of L
  obtain ⟨Kanti, hKantipos, hKanti⟩ :=
    L.exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr hLinj)
  let CL : ℝ := (Kanti : ℝ)
  have hCLpos : 0 < CL := by exact_mod_cast hKantipos
  have hCL : ∀ x : Vec 11, ‖x‖ ≤ CL * ‖L x‖ := fun x =>
    hKanti.le_mul_norm (map_zero L) x
  -- radius and chart derivative bounds for coercivity
  let r0 : ℝ := 1 / (2 * (‖L.toContinuousLinearMap‖ + 1))
  have hr0 : 0 ≤ r0 := by dsimp [r0]; positivity
  have hrL : ‖L.toContinuousLinearMap‖ * r0 < 1 := by
    dsimp [r0]
    have hnn : 0 ≤ ‖L.toContinuousLinearMap‖ := norm_nonneg _
    have hden : 0 < 2 * (‖L.toContinuousLinearMap‖ + 1) := by positivity
    rw [mul_one_div, div_lt_iff₀ hden]
    nlinarith
  obtain ⟨G2, hG2nn, hG2b⟩ := gFam_dx2_bound (Z := Z) (L := L) (K := K) isCompact_Icc
    (fun s hs => by linarith [hs1pos, hs.1])
    (r0 := r0) hrL
  have hA2ex : ∀ m : Fin 49, ∃ A2 : ℝ, 0 ≤ A2 ∧
      ∀ x ∈ Metric.closedBall (0 : Vec 11) r0,
        ‖fderiv ℝ (fderiv ℝ (aFam Z L M m)) x‖ ≤ A2 :=
    fun m => aFam_dx2_bound Z L M m (r0 := r0) hrL
  choose a2 ha2nn ha2b using hA2ex
  let A2 : ℝ := ∑ m : Fin 49, a2 m
  have hA2nn : 0 ≤ A2 := Finset.sum_nonneg fun m _ => ha2nn m
  have hA2b : ∀ m : Fin 49, ∀ x ∈ Metric.closedBall (0 : Vec 11) r0,
      ‖fderiv ℝ (fderiv ℝ (aFam Z L M m)) x‖ ≤ A2 := by
    intro m x hx
    have hs : a2 m ≤ A2 :=
      Finset.single_le_sum (f := a2) (fun i _ => ha2nn i) (Finset.mem_univ m)
    exact (ha2b m x hx).trans hs
  -- uniform Hessian bound for the chart Lagrangian
  have hA_bound := chart_hessian_op_bound (Z := Z) (L := L) (M := M) (K := K)
    (wt := fun s i => M4.lam hsurj s i) (r0 := r0) (G2 := G2) (A2 := A2) (lmax := lmax)
    hr0 hrL (fun s hs => by linarith [hs1pos, hs.1]) hG2b hA2b hG2nn hA2nn hlmaxpos.le
    (fun s hs i => (hposlam s hs i).le)
    (fun s hs i => (hlam_bounds s hs i).2)
  -- the active-kernel Hessian lower bound from the centre second variation
  let c1 : ℝ := c0 * δ / CL ^ 2
  have hc1 : 0 < c1 := by dsimp [c1]; positivity
  have hpos : ∀ s ∈ K, ∀ v : Vec 11,
      (∀ i : IF Z M, fderiv ℝ (aFam Z L M i.1) 0 v = 0) →
        c1 * ‖v‖ ^ 2 ≤ hessAt (fun x => gFam Z L s x +
          ∑ i : IF Z M, M4.lam hsurj s i * aFam Z L M i.1 x) 0 v := by
    intro s hs v hvker
    have hs0 : 0 < s := lt_of_lt_of_le hs1pos hs.1
    have hsne : s ≠ 0 := hs0.ne'
    let ρ : ℝ := (s - sevenThreshold) / δ
    have hs_eq : s = sevenThreshold + ρ * δ := by
      dsimp [ρ]; field_simp [hδ.ne']; ring
    have hρmem : ρ ∈ Set.Icc ρL ρU := by
      dsimp [ρ]
      constructor
      · rw [le_div_iff₀ hδ]; linarith [hs.1]
      · rw [div_le_iff₀ hδ]; linarith [hs.2]
    -- lam agrees with centerW on active contacts
    have hlam_eq_centerW : ∀ i : IF Z M,
        M4.lam hsurj s i =
          Sphere.Work.M529.centerW s δ (pairIdx i.1).1 (pairIdx i.1).2 := by
      intro i
      have hpc_s := hpc s hs
      rw [lam_eq_witness hcfg hfull hLrange hrow hsurj hsne hpc_s i]
      let W : Fin 7 → Fin 7 → ℝ := Classical.choose hpc_s
      have hW := Classical.choose_spec hpc_s
      have hWz : ∀ i j, i < j → ⟪Z i, Z j⟫ ≠ M → W i j = 0 := by
        intro i j hij hne
        have hpair : (⟪Z i, Z j⟫ = M → 0 < W i j) ∧ (⟪Z i, Z j⟫ ≠ M → W i j = 0) := by
          simpa [W] using hW.1 i j hij
        exact hpair.2 hne
      have hWfirst : ∀ v : Points 7, Tangent Z v →
          firstVar (softExp s) Z v +
            ∑ i, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
              W i j * edgeD Z v i j = 0 := by
        intro v hv
        simpa [W] using hW.2.1 v hv
      have hCz : ∀ i j, i < j → ⟪Z i, Z j⟫ ≠ M →
          Sphere.Work.M529.centerW s δ i j = 0 := by
        intro i j hij hne
        exact centerW_zero_inactive (s := s) hδ hδM hij hne
      have hCfirst : ∀ v : Points 7, Tangent Z v →
          firstVar (softExp s) Z v +
            ∑ i, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
              Sphere.Work.M529.centerW s δ i j * edgeD Z v i j = 0 := by
        intro v hv
        exact centerW_first_order hδ hδM hs0 hv
      let p : Act Z M := ⟨((pairIdx i.1).1, (pairIdx i.1).2), by
        have hi := (mem_IF_iff (Z := Z) (M := M) i.1).mp i.2
        exact hi⟩
      have hWeq := witness_eq_on_active_of_RowFull hrow hWz hCz hWfirst hCfirst p
      simpa [W, p] using hWeq
    -- equality of the two Lagrangians
    have hlagr_eq : (fun x => gFam Z L s x +
        ∑ i : IF Z M, M4.lam hsurj s i * aFam Z L M i.1 x) =
        lagr Z L M s (Sphere.Work.M529.centerW s δ) := by
      funext x
      unfold lagr
      congr 1
      have hGz : ∀ i j, i < j → ⟪Z i, Z j⟫ ≠ M → Sphere.Work.M529.centerW s δ i j = 0 :=
        fun i j hij hne => centerW_zero_inactive (s := s) hδ hδM hij hne
      have hsum := sum_act_filter_eq_sum_IF (Z := Z) (M := M)
        (fun i j => Sphere.Work.M529.centerW s δ i j *
          (if i < j then aFam Z L M (pairIdx.symm (i, j)) x else 0))
        (fun i j hij hne => by
          rw [hGz i j hij hne, zero_mul])
      calc (∑ i : IF Z M, M4.lam hsurj s i * aFam Z L M i.1 x)
          = ∑ i : IF Z M, Sphere.Work.M529.centerW s δ (pairIdx i.1).1
              (pairIdx i.1).2 * aFam Z L M i.1 x := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [hlam_eq_centerW i]
        _ = ∑ i : IF Z M, Sphere.Work.M529.centerW s δ (pairIdx i.1).1
              (pairIdx i.1).2 *
              (if (pairIdx i.1).1 < (pairIdx i.1).2 then
                aFam Z L M (pairIdx.symm ((pairIdx i.1).1, (pairIdx i.1).2)) x else 0) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              have hji : (pairIdx i.1).1 < (pairIdx i.1).2 :=
                ((mem_IF_iff (Z := Z) (M := M) i.1).mp i.2).1
              simp [hji, Equiv.symm_apply_apply]
        _ = ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
              Sphere.Work.M529.centerW s δ i j *
                (if i < j then aFam Z L M (pairIdx.symm (i, j)) x else 0) := hsum.symm
    have hess_eq : hessAt (fun x => gFam Z L s x +
          ∑ i : IF Z M, M4.lam hsurj s i * aFam Z L M i.1 x) 0 v =
        hessAt (lagr Z L M s (Sphere.Work.M529.centerW s δ)) 0 v := by
      rw [hlagr_eq]
    rw [hess_eq]
    rw [hessAt_lagr_zero hcfg.2 L M hsne (Sphere.Work.M529.centerW s δ)
      (fun i j hij => centerW_zero_not_lt hij) v]
    -- replace ⟪Z i,Z j⟫ by M using support of centerW
    have hsumM : (∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
          Sphere.Work.M529.centerW s δ i j *
            (2 * ⟪L v i, L v j⟫ - ⟪Z i, Z j⟫ * (‖L v i‖ ^ 2 + ‖L v j‖ ^ 2))) =
        ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
          Sphere.Work.M529.centerW s δ i j *
            (2 * ⟪L v i, L v j⟫ - M * (‖L v i‖ ^ 2 + ‖L v j‖ ^ 2)) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
      have hij : i < j := (Finset.mem_filter.mp hj).2
      by_cases heq : ⟪Z i, Z j⟫ = M
      · rw [heq]
      · have hz := centerW_zero_inactive (s := s) hδ hδM hij heq
        rw [hz, zero_mul, zero_mul]
    rw [hsumM]
    -- apply the second variation lower bound at L v
    have hLv_tan : Tangent Z (L v) := (normal_of_range hLrange v).1
    have hLv_norm : normalSlice Z (L v) := normal_of_range hLrange v
    have hLv_act : ∀ i j : Fin 7, i < j → ⟪Z i, Z j⟫ = M → edgeD Z (L v) i j = 0 := by
      intro i j hij heq
      have hmem : pairIdx.symm (i, j) ∈ IF Z M := by
        rw [mem_IF_iff]
        simpa [actF, Equiv.apply_symm_apply] using ⟨hij, heq⟩
      have hzero := hvker ⟨pairIdx.symm (i, j), hmem⟩
      have hpair : pairIdx (pairIdx.symm (i, j)) = (i, j) := Equiv.apply_symm_apply _ _
      rw [aFam_fderiv_zero hcfg.2 L M (pairIdx.symm (i, j)) (by
        simpa [hpair] using hij) v] at hzero
      simpa [hpair] using hzero
    have hbound := hsecond ρ hρmem (L v) hLv_tan hLv_norm hLv_act
    have hs_eq' : sevenThreshold + ρ * δ = s := hs_eq.symm
    rw [hs_eq'] at hbound
    -- convert ‖v‖² to ‖L v‖²
    have hnorm_le : ‖v‖ ≤ CL * ‖L v‖ := hCL v
    have hsq_le : ‖v‖ ^ 2 ≤ CL ^ 2 * ‖L v‖ ^ 2 := by
      have h1 : ‖v‖ ^ 2 ≤ (CL * ‖L v‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg v) hnorm_le 2
      nlinarith
    have hc1_le : c1 * ‖v‖ ^ 2 ≤ c0 * δ * ‖L v‖ ^ 2 := by
      dsimp [c1]
      have hposc : 0 ≤ c0 * δ := mul_nonneg hc0.le hδ.le
      have hCL2 : 0 < CL ^ 2 := sq_pos_of_pos hCLpos
      calc (c0 * δ / CL ^ 2) * ‖v‖ ^ 2
          ≤ (c0 * δ / CL ^ 2) * (CL ^ 2 * ‖L v‖ ^ 2) := by
            exact mul_le_mul_of_nonneg_left hsq_le (by positivity)
        _ = c0 * δ * ‖L v‖ ^ 2 := by
            field_simp [hCL2.ne']
    linarith
  -- derive the coercivity inequality
  obtain ⟨Kcoer, hKcoerpos, hcoerc⟩ :=
    coercivity_of_hpos (CA := G2 + (Fintype.card (IF Z M) : ℝ) * lmax * A2)
      hsurj hc1 (by positivity) (fun s x => gFam Z L s x +
      ∑ i : IF Z M, M4.lam hsurj s i * aFam Z L M i.1 x)
      (fun s => rfl) hpos hA_bound
  -- assemble LocalData
  obtain ⟨D, hDK, hDg, hDa, hDc⟩ := exists_localData isCompact_Icc
    ⟨sevenThreshold + ρL * δ, by
      constructor
      · exact le_rfl
      · have := mul_le_mul_of_nonneg_right hρle hδ.le; linarith⟩
    (fun s hs => by linarith [hs1pos, hs.1])
    hcfg hmax hfull hLinj hLrange hrow hsurj hpc
    (by
      refine ⟨pairIdx.symm (0, 1), ?_⟩
      rw [mem_IF_iff (Z := Z) (M := M)]
      have h01 : ⟪Z 0, Z 1⟫ = M := by
        dsimp [Z, M]
        exact (Sphere.Proofs.M529Work.M3.center_active_iff hδ hδM 0 1 (by norm_num)).mpr
          (Or.inl (And.intro rfl rfl))
      simp [actF, Equiv.apply_symm_apply, h01])
    hc hc1 hKcoerpos hpos hcoerc
  refine ⟨L, hLinj, hLrange, D, ?_, ?_, ?_, ?_⟩
  · simpa [K] using hDK
  · simpa [Z, M] using hDg
  · simpa [Z, M] using hDa
  · exact hDc

end Sphere.Proofs.M528Work.M5
