import SphereWork.M528.M5.MultiplierBounds
import SphereWork.M528.D3.CriterionFinal
import SphereWork.M528.D3.Coercivity
import SphereWork.M528.M4.ChartBounds
import SphereWork.M528.M4.ChartAlgebra
import SphereWork.M528.M3P.Sym

/-!
# Constructing `D3.LocalData` from a positive-contact chart configuration

This assembles the abstract local criterion data at a configuration `Z` with
controlled slice parametrization `L`, on a compact exponent window `K`.
-/

set_option maxHeartbeats 6000000

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set

namespace Sphere.Proofs.M528Work.M5

open Sphere Sphere.Tasks Sphere.Proofs.M528Work.M3P Sphere.Proofs.M528Work.M4
open Sphere.Proofs.M528Work.D3

/-- The active constraint indices for `aFam` coincide with `IF`. -/
lemma I_eq_IF (Z : Points 7) (L : Vec 11 →ₗ[ℝ] Points 7) (M : ℝ) :
    (Finset.univ.filter (fun m : Fin 49 => aFam Z L M m 0 = 0)) = IF Z M := by
  ext m
  rw [Finset.mem_filter, mem_IF_iff, aFam_zero_eq_zero_iff]
  simp

/-- Absolute logarithm bound from a positive interval. -/
lemma abs_log_div_le {x c lmin lmax : ℝ} (hc : 0 < c) (hx : 0 < x)
    (hl : 0 < lmin) (hm : 0 < lmax)
    (h1 : lmin ≤ x) (h2 : x ≤ lmax) :
    |Real.log (x / c)| ≤ max |Real.log (lmin / c)| |Real.log (lmax / c)| := by
  have h1pos : 0 < lmin / c := div_pos hl hc
  have h2pos : 0 < x / c := div_pos hx hc
  have h3pos : 0 < lmax / c := div_pos hm hc
  have hge : Real.log (lmin / c) ≤ Real.log (x / c) :=
    Real.log_le_log h1pos (div_le_div_of_nonneg_right h1 hc.le)
  have hle : Real.log (x / c) ≤ Real.log (lmax / c) :=
    Real.log_le_log h2pos (div_le_div_of_nonneg_right h2 hc.le)
  rw [abs_le]
  constructor
  · have := neg_abs_le (Real.log (lmin / c))
    have := le_max_left |Real.log (lmin / c)| |Real.log (lmax / c)|
    linarith
  · have := le_abs_self (Real.log (lmax / c))
    have := le_max_right |Real.log (lmin / c)| |Real.log (lmax / c)|
    linarith

/-- Positive-contact first-order relation implies the canonical multiplier
`lam` is positive. -/
lemma lam_eq_witness_pos
    {Z : Points 7} {L : Vec 11 →ₗ[ℝ] Points 7} {M : ℝ}
    (hZc : Configuration Z) (hfull : FullRank Z)
    (hLrange : Set.range L = {v | normalSlice Z v}) (hrow : RowFull Z M)
    (hsurj : Function.Surjective (JI Z L M)) {s : ℝ} (hs : s ≠ 0)
    (hpc : positiveContact7 Z M (softExp s)) (i : IF Z M) :
    0 < M4.lam hsurj s i := by
  rw [lam_eq_witness hZc hfull hLrange hrow hsurj hs hpc i]
  let W : Fin 7 → Fin 7 → ℝ := Classical.choose hpc
  have hW := Classical.choose_spec hpc
  have hi := (mem_IF_iff (Z := Z) (M := M) i.1).mp i.2
  have hpair : (⟪Z (pairIdx i.1).1, Z (pairIdx i.1).2⟫ = M → 0 < W (pairIdx i.1).1 (pairIdx i.1).2) ∧
      (⟪Z (pairIdx i.1).1, Z (pairIdx i.1).2⟫ ≠ M → W (pairIdx i.1).1 (pairIdx i.1).2 = 0) := by
    simpa [W] using hW.1 (pairIdx i.1).1 (pairIdx i.1).2 hi.1
  simpa [W] using hpair.1 hi.2

/-- If the active constraint derivatives vanish, then so does the first
variation of the chart energy. -/
lemma gFam_fderiv_eq_zero_of_JI_eq_zero
    {Z : Points 7} {L : Vec 11 →ₗ[ℝ] Points 7} {M : ℝ} {s : ℝ}
    (hZc : Configuration Z) (hLrange : Set.range L = {v | normalSlice Z v})
    (hs : s ≠ 0) (hpc : positiveContact7 Z M (softExp s)) :
    ∀ v : Vec 11, JI Z L M v = 0 → fderiv ℝ (gFam Z L s) 0 v = 0 := by
  intro v hv
  let W : Fin 7 → Fin 7 → ℝ := Classical.choose hpc
  have hW := Classical.choose_spec hpc
  have hWz : ∀ i j, i < j → ⟪Z i, Z j⟫ ≠ M → W i j = 0 := by
    intro i j hij hne
    have hpair : (⟪Z i, Z j⟫ = M → 0 < W i j) ∧ (⟪Z i, Z j⟫ ≠ M → W i j = 0) := by
      simpa [W] using hW.1 i j hij
    exact hpair.2 hne
  have hWfirst : ∀ u : Points 7, Tangent Z u →
      firstVar (softExp s) Z u +
        ∑ i, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j), W i j * edgeD Z u i j = 0 := by
    intro u hu
    simpa [W] using hW.2.1 u hu
  have htan : Tangent Z (L v) := (normal_of_range hLrange v).1
  have hfirst := hWfirst (L v) htan
  have hsum0 : (∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
      W i j * edgeD Z (L v) i j) = 0 := by
    rw [sum_act_filter_eq_sum_IF (Z := Z) (M := M)
      (fun i j => W i j * edgeD Z (L v) i j) (fun i j hij hne => by
        rw [hWz i j hij hne, zero_mul])]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hJI : JI Z L M v j = 0 := by rw [hv]; rfl
    rw [JI_apply_edgeD hZc.2] at hJI
    rw [hJI, mul_zero]
  rw [gFam_fderiv_zero hZc.2 L hs]
  linarith

/-- Assemble `D3.LocalData` for a chart configuration `Z`, slice map `L`, and
compact exponent window `K`.  `c1` and `Kcoer` are the uniform Hessian and
coercivity constants on the active constraint kernel. -/
theorem exists_localData
    {Z : Points 7} {L : Vec 11 →ₗ[ℝ] Points 7} {M c : ℝ} {K : Set ℝ}
    (hKcomp : IsCompact K) (hKne : K.Nonempty) (hK0 : ∀ s ∈ K, s ≠ 0)
    (hZc : Configuration Z) (hZmax : MaxLe Z M) (hfull : FullRank Z)
    (hLinj : Function.Injective L) (hLrange : Set.range L = {v | normalSlice Z v})
    (hrow : RowFull Z M)
    (hsurj : Function.Surjective (JI Z L M))
    (hpc : ∀ s ∈ K, positiveContact7 Z M (softExp s))
    (hIne : (IF Z M).Nonempty)
    (hc : 0 < c)
    {c1 Kcoer : ℝ} (hc1 : 0 < c1) (hKcoer : 0 < Kcoer)
    (hpos : ∀ s ∈ K, ∀ v : Vec 11,
      (∀ i : IF Z M, fderiv ℝ (aFam Z L M i.1) 0 v = 0) →
        c1 * ‖v‖ ^ 2 ≤ hessAt (fun x => gFam Z L s x +
          ∑ i : IF Z M, M4.lam hsurj s i * aFam Z L M i.1 x) 0 v)
    (hcoerc : ∀ s ∈ K, ∀ v : Vec 11,
      (c1 / 8) * ‖v‖ ^ 2 ≤
        (1 / 2) * hessAt (fun x => gFam Z L s x +
          ∑ i : IF Z M, M4.lam hsurj s i * aFam Z L M i.1 x) 0 v +
        Kcoer * ∑ i : IF Z M, (fderiv ℝ (aFam Z L M i.1) 0 v) ^ 2) :
    ∃ D : LocalData 11 49, D.K = K ∧ D.g = gFam Z L ∧ D.a = aFam Z L M ∧ D.c = c := by
  classical
  let I0 : Finset (Fin 49) := Finset.univ.filter (fun m : Fin 49 => aFam Z L M m 0 = 0)
  have hI0 : I0 = IF Z M := I_eq_IF Z L M
  -- small chart radius
  let r0 : ℝ := 1 / (2 * (‖L.toContinuousLinearMap‖ + 1))
  have hr0 : 0 < r0 := by
    dsimp [r0]
    positivity
  have hrL : ‖L.toContinuousLinearMap‖ * r0 < 1 := by
    dsimp [r0]
    have hnn : 0 ≤ ‖L.toContinuousLinearMap‖ := norm_nonneg _
    have hden : 0 < 2 * (‖L.toContinuousLinearMap‖ + 1) := by positivity
    rw [mul_one_div, div_lt_iff₀ hden]
    nlinarith
  -- derivative bounds
  obtain ⟨G2, hG2nn, hG2b⟩ := gFam_dx2_bound (Z := Z) (L := L) (K := K) hKcomp hK0 hrL
  obtain ⟨LG, hLGnn, hLGb⟩ := gFam_dx2_lip (Z := Z) (L := L) (K := K) hKcomp hK0 hr0.le hrL
  have hA1ex : ∀ m : Fin 49, ∃ A1 : ℝ, 0 ≤ A1 ∧
      ∀ x ∈ Metric.closedBall (0 : Vec 11) r0,
        ‖fderiv ℝ (aFam Z L M m) x‖ ≤ A1 :=
    fun m => aFam_dx1_bound Z L M m (r0 := r0) hrL
  choose a1 ha1nn ha1b using hA1ex
  let A1 : ℝ := ∑ m : Fin 49, a1 m
  have hA1nn : 0 ≤ A1 := Finset.sum_nonneg fun m _ => ha1nn m
  have hA1b : ∀ m : Fin 49, ∀ x ∈ Metric.closedBall (0 : Vec 11) r0,
      ‖fderiv ℝ (aFam Z L M m) x‖ ≤ A1 := by
    intro m x hx
    have hs : a1 m ≤ A1 :=
      Finset.single_le_sum (f := a1) (fun i _ => ha1nn i) (Finset.mem_univ m)
    exact (ha1b m x hx).trans hs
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
  have hLAex : ∀ m : Fin 49, ∃ LA : ℝ, 0 ≤ LA ∧
      ∀ x ∈ Metric.closedBall (0 : Vec 11) r0, ∀ z ∈ Metric.closedBall (0 : Vec 11) r0,
        ‖fderiv ℝ (fderiv ℝ (aFam Z L M m)) x - fderiv ℝ (fderiv ℝ (aFam Z L M m)) z‖ ≤
          LA * ‖x - z‖ :=
    fun m => aFam_dx2_lip Z L M m (r0 := r0) hrL
  choose aL haLnn haLb using hLAex
  let LA : ℝ := ∑ m : Fin 49, aL m
  have hLAnn : 0 ≤ LA := Finset.sum_nonneg fun m _ => haLnn m
  have hLAb : ∀ m : Fin 49, ∀ x ∈ Metric.closedBall (0 : Vec 11) r0,
      ∀ z ∈ Metric.closedBall (0 : Vec 11) r0,
        ‖fderiv ℝ (fderiv ℝ (aFam Z L M m)) x - fderiv ℝ (fderiv ℝ (aFam Z L M m)) z‖ ≤
          LA * ‖x - z‖ := by
    intro m x hx z hz
    have hs : aL m ≤ LA :=
      Finset.single_le_sum (f := aL) (fun i _ => haLnn i) (Finset.mem_univ m)
    exact (haLb m x hx z hz).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
  -- inactive gap
  have ha0_nonpos : ∀ m : Fin 49, aFam Z L M m 0 ≤ 0 := by
    intro m
    rw [aFam_zero_eq]
    by_cases h : (pairIdx m).1 < (pairIdx m).2
    · simp only [h, if_true]
      have hle := hZmax (pairIdx m).1 (pairIdx m).2 h
      linarith
    · simp [h]
  let ηterm : Fin 49 → ℝ := fun m => if m ∈ I0 then 1 else -(aFam Z L M m 0) / 2
  have hηtermpos : ∀ m : Fin 49, 0 < ηterm m := by
    intro m
    dsimp [ηterm]
    by_cases hm : m ∈ I0
    · simp [hm]
    · simp only [hm, if_false]
      have hne : aFam Z L M m 0 ≠ 0 := by
        intro h
        apply hm
        simp [I0, h]
      have hlt : aFam Z L M m 0 < 0 := lt_of_le_of_ne (ha0_nonpos m) hne
      linarith
  let ηden : Fin 49 → ℝ := fun m =>
    if m ∈ I0 then 1 else (-(aFam Z L M m 0))⁻¹
  have hηdenpos : ∀ m : Fin 49, 0 < ηden m := by
    intro m
    dsimp [ηden]
    by_cases hm : m ∈ I0
    · simp [hm]
    · simp only [hm, if_false]
      have hne : aFam Z L M m 0 ≠ 0 := by
        intro h
        apply hm
        simp [I0, h]
      have hlt : aFam Z L M m 0 < 0 := lt_of_le_of_ne (ha0_nonpos m) hne
      exact inv_pos.mpr (by linarith)
  let ηD : ℝ := ∑ m : Fin 49, ηden m
  have hηDpos : 0 < ηD :=
    Finset.sum_pos (fun m _ => hηdenpos m) ⟨0, Finset.mem_univ 0⟩
  let η : ℝ := 1 / ηD
  have hηpos : 0 < η := div_pos one_pos hηDpos
  have hη_le_inactive : ∀ m : Fin 49, m ∉ I0 → η ≤ -(aFam Z L M m 0) := by
    intro m hm
    have hsingle : ηden m ≤ ηD :=
      Finset.single_le_sum (f := ηden) (fun i _ => (hηdenpos i).le) (Finset.mem_univ m)
    have hterm : ηden m = (-(aFam Z L M m 0))⁻¹ := by
      dsimp [ηden]; simp [hm]
    have hne : aFam Z L M m 0 ≠ 0 := by
      intro h; apply hm; simp [I0, h]
    have hlt : aFam Z L M m 0 < 0 := lt_of_le_of_ne (ha0_nonpos m) hne
    have hposm : 0 < -(aFam Z L M m 0) := by linarith
    have hDge : (-(aFam Z L M m 0))⁻¹ ≤ ηD := by
      simpa [hterm] using hsingle
    dsimp [η]
    calc 1 / ηD ≤ 1 / ((-(aFam Z L M m 0))⁻¹) :=
          one_div_le_one_div_of_le (inv_pos.mpr hposm) hDge
      _ = -(aFam Z L M m 0) := by field_simp [hposm.ne']
  -- canonical multipliers and their bounds
  have hposlam : ∀ s ∈ K, ∀ i : IF Z M, 0 < M4.lam hsurj s i := by
    intro s hs i
    exact lam_eq_witness_pos hZc hfull hLrange hrow hsurj (hK0 s hs) (hpc s hs) i
  obtain ⟨lmin, lmax, hlminpos, hlmaxpos, hlam_bounds⟩ :=
    lam_uniform_bounds (M := M) hZc.2 hsurj hKcomp hKne hK0 hposlam
  let yfun : ℝ → Vec 11 := fun s =>
    Rinv hsurj (fun i : IF Z M => Real.log (M4.lam hsurj s i / c))
  let K_R : ℝ := ‖(Rinv hsurj).toContinuousLinearMap‖
  let Mlog : ℝ := max |Real.log (lmin / c)| |Real.log (lmax / c)|
  let Y0 : ℝ := K_R * Mlog + 1
  have hMlognn : 0 ≤ Mlog := by
    dsimp [Mlog]
    exact le_trans (abs_nonneg _) (le_max_left _ _)
  have hY0nn : 0 ≤ Y0 := by
    dsimp [Y0]
    have hK : 0 ≤ K_R := norm_nonneg _
    positivity
  have hYbound : ∀ s ∈ K, ‖yfun s‖ ≤ Y0 := by
    intro s hs
    have ht_norm : ‖(fun i : IF Z M => Real.log (M4.lam hsurj s i / c))‖ ≤ Mlog := by
      refine (pi_norm_le_iff_of_nonneg hMlognn).mpr fun i => ?_
      rw [Real.norm_eq_abs]
      exact abs_log_div_le hc (hposlam s hs i) hlminpos hlmaxpos
        (hlam_bounds s hs i).1 (hlam_bounds s hs i).2
    have hR := ContinuousLinearMap.le_opNorm ((Rinv hsurj).toContinuousLinearMap)
      (fun i : IF Z M => Real.log (M4.lam hsurj s i / c))
    have hR' : ‖yfun s‖ ≤ K_R *
        ‖(fun i : IF Z M => Real.log (M4.lam hsurj s i / c))‖ := by
      simpa [yfun, K_R] using hR
    have hstep : K_R * ‖(fun i : IF Z M => Real.log (M4.lam hsurj s i / c))‖ ≤ K_R * Mlog :=
      mul_le_mul_of_nonneg_left ht_norm (norm_nonneg _)
    calc ‖yfun s‖ ≤ K_R * ‖(fun i : IF Z M => Real.log (M4.lam hsurj s i / c))‖ := hR'
      _ ≤ K_R * Mlog := hstep
      _ ≤ Y0 := by dsimp [Y0]; linarith
  -- weight identity
  have hJI_apply_eq : ∀ (s : ℝ) (hs : s ∈ K) (j : IF Z M),
      fderiv ℝ (aFam Z L M j.1) 0 (yfun s) = Real.log (M4.lam hsurj s j / c) := by
    intro s hs j
    have ht : JI Z L M (yfun s) j = Real.log (M4.lam hsurj s j / c) := by
      simpa [yfun] using
        (congrFun (JI_Rinv hsurj (fun i : IF Z M => Real.log (M4.lam hsurj s i / c))) j)
    rw [← JI_apply (Z := Z) (L := L) (M := M) (yfun s) j]
    exact ht
  have hweight_eq : ∀ (s : ℝ) (hs : s ∈ K) (m : Fin 49) (hm : m ∈ IF Z M),
      c * Real.exp (fderiv ℝ (aFam Z L M m) 0 (yfun s)) = M4.lam hsurj s ⟨m, hm⟩ := by
    intro s hs m hm
    have hderiv : fderiv ℝ (aFam Z L M m) 0 (yfun s) =
        Real.log (M4.lam hsurj s ⟨m, hm⟩ / c) := hJI_apply_eq s hs ⟨m, hm⟩
    have hposm : 0 < M4.lam hsurj s ⟨m, hm⟩ := hposlam s hs ⟨m, hm⟩
    rw [hderiv, Real.exp_log (div_pos hposm hc)]
    field_simp [hc.ne']
  have hsum_weight : ∀ (s : ℝ) (hs : s ∈ K) (f : Fin 49 → ℝ),
      (∑ i ∈ I0, (c * Real.exp (fderiv ℝ (aFam Z L M i) 0 (yfun s))) * f i) =
        ∑ j : IF Z M, M4.lam hsurj s j * f j.1 := by
    intro s hs f
    let g : Fin 49 → ℝ := fun m =>
      (c * Real.exp (fderiv ℝ (aFam Z L M m) 0 (yfun s))) * f m
    calc (∑ i ∈ I0, (c * Real.exp (fderiv ℝ (aFam Z L M i) 0 (yfun s))) * f i)
        = ∑ i ∈ IF Z M, g i := by rw [hI0]
      _ = ∑ j : IF Z M, g j.1 := (Finset.sum_coe_sort (IF Z M) g).symm
      _ = ∑ j : IF Z M, M4.lam hsurj s j * f j.1 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [show g j.1 = c * Real.exp (fderiv ℝ (aFam Z L M j.1) 0 (yfun s)) * f j.1 from rfl,
            ← hweight_eq s hs j.1 j.2]
  have hfun_eq : ∀ (s : ℝ) (hs : s ∈ K),
      (fun x => gFam Z L s x +
        ∑ i ∈ I0, (c * Real.exp (fderiv ℝ (aFam Z L M i) 0 (yfun s))) * aFam Z L M i x) =
      (fun x => gFam Z L s x +
        ∑ j : IF Z M, M4.lam hsurj s j * aFam Z L M j.1 x) := by
    intro s hs
    funext x
    congr 1
    exact hsum_weight s hs (fun i => aFam Z L M i x)
  -- assemble the record
  refine ⟨{
    K := K
    hKne := hKne
    g := gFam Z L
    a := aFam Z L M
    c := c
    hc := hc
    I := I0
    hIne := by rwa [hI0]
    hk := by norm_num
    y := yfun
    r0 := r0
    G2 := G2
    LG := LG
    A1 := A1
    A2 := A2
    LA := LA
    η := η
    Y0 := Y0
    lmin := lmin
    lmax := lmax
    c1 := c1
    Kcoer := Kcoer
    hr0 := hr0
    hη := hηpos
    hLG := hLGnn
    hLA := hLAnn
    hA1 := hA1nn
    hA2 := hA2nn
    hG2 := hG2nn
    hY0 := hY0nn
    hlmin := hlminpos
    hlmax := hlmaxpos
    hc1 := hc1
    hKcoer := hKcoer
    haI := by
      intro i
      simp [I0]
    ha_neg := by
      intro m hm
      have hle := hη_le_inactive m hm
      linarith
    hgC2 := by
      intro s hs x hx
      have hx' : ∀ i : Fin 7, ‖L x i‖ < 1 := L_apply_norm_lt hrL hx
      exact (gFam_joint_contDiffAt (n := 2) Z L (s := s) (x := x) (hK0 s hs) hx').comp x
        (contDiffAt_const.prodMk contDiffAt_id)
    hg2 := by
      intro s hs x hx
      exact hG2b s hs x hx
    hgLip := by
      intro s hs x hx z hz
      exact hLGb s hs x hx z hz
    haC2 := by
      intro i x hx
      have hx' : ∀ j : Fin 7, ‖L x j‖ < 1 := L_apply_norm_lt hrL hx
      exact (aFam_joint_contDiffAt (n := 2) Z L M i (s := 0) (x := x) hx').comp x
        (contDiffAt_const.prodMk contDiffAt_id)
    ha1 := by
      intro i x hx
      exact hA1b i x hx
    ha2 := by
      intro i x hx
      exact hA2b i x hx
    haLip := by
      intro i x hx z hz
      exact hLAb i x hx z hz
    hy := by
      intro s hs
      exact hYbound s hs
    hlam := by
      intro s hs i hi
      have hiIF : i ∈ IF Z M := by rwa [hI0] at hi
      have hw := hweight_eq s hs i hiIF
      have hb := hlam_bounds s hs ⟨i, hiIF⟩
      rw [hw]
      exact hb
    hstat := by
      intro s hs v
      have hkill := gFam_fderiv_eq_zero_of_JI_eq_zero hZc hLrange (hK0 s hs) (hpc s hs)
      have hspec := lam_spec (Z := Z) (L := L) (M := M) hsurj hkill v
      have hspec' : (∑ j : IF Z M, M4.lam hsurj s j * fderiv ℝ (aFam Z L M j.1) 0 v) =
          - fderiv ℝ (gFam Z L s) 0 v := by
        simpa [JI_apply] using hspec
      rw [hsum_weight s hs (fun i => fderiv ℝ (aFam Z L M i) 0 v)]
      rw [hspec']
      ring
    hpos := by
      intro s hs v hv
      have hk : ∀ j : IF Z M, fderiv ℝ (aFam Z L M j.1) 0 v = 0 := by
        intro j
        exact hv j.1 (by rw [hI0]; exact j.2)
      have h := hpos s hs v hk
      rw [hfun_eq s hs]
      exact h
    hcoerc := by
      intro s hs v
      rw [hfun_eq s hs]
      have hsumsq : (∑ i ∈ I0, (fderiv ℝ (aFam Z L M i) 0 v) ^ 2) =
          ∑ j : IF Z M, (fderiv ℝ (aFam Z L M j.1) 0 v) ^ 2 := by
        rw [hI0]
        exact (Finset.sum_coe_sort (IF Z M)
          (fun m : Fin 49 => (fderiv ℝ (aFam Z L M m) 0 v) ^ 2)).symm
      rw [hsumsq]
      exact hcoerc s hs v
  }, rfl, rfl, rfl, rfl⟩

end Sphere.Proofs.M528Work.M5
