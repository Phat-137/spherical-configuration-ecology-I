import SphereWork.M528.M529reuse.ContactV.Final
import SphereWork.M528.M529reuse.ContactV.Limit

/-!
# Vertex contact weight existence and uniformity
-/

set_option maxHeartbeats 400000

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set Finset

namespace Sphere.Proofs.M528Work.M3Win

open Sphere Sphere.Tasks Sphere.Work.M529
open Sphere.Proofs.M529Work.Geo

lemma edgeMap_tangent {X : Points 7} (hX : UnitPoints X) (u : S11Idx → ℝ) :
    Tangent X (edgeMap X u) := by
  intro k
  have h0 : pInner (edgeMap X u) (fun j => if j = k then X k else 0) = 0 := by
    rw [pInner_edgeMap]
    -- tangentProj of a purely radial coordinate vector is zero
    have htp : tangentProj X (fun j => if j = k then X k else 0) = 0 := by
      funext j
      by_cases hj : j = k
      · subst hj
        simp [tangentProj, real_inner_self_eq_norm_sq, hX j]
      · simp [tangentProj, hj]
    rw [htp]
    simp [edgeD]
  have hp : pInner (edgeMap X u) (fun j => if j = k then X k else 0) =
      ⟪edgeMap X u k, X k⟫ := by
    unfold pInner
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; simp at h
  rw [real_inner_comm]
  simpa [hp] using h0

lemma firstRiesz_tangent {s : ℝ} {X : Points 7} (hX : UnitPoints X) :
    Tangent X (firstRiesz s X) := by
  intro k
  have h0 : pInner (firstRiesz s X) (fun j => if j = k then X k else 0) = 0 := by
    rw [inner_firstRiesz]
    have htp : tangentProj X (fun j => if j = k then X k else 0) = 0 := by
      funext j
      by_cases hj : j = k
      · subst hj
        simp [tangentProj, real_inner_self_eq_norm_sq, hX j]
      · simp [tangentProj, hj]
    rw [htp]
    simp [firstVar, edgeD]
  have hp : pInner (firstRiesz s X) (fun j => if j = k then X k else 0) =
      ⟪firstRiesz s X k, X k⟫ := by
    unfold pInner
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; simp at h
  rw [real_inner_comm]
  simpa [hp] using h0

/-- Existence of contact weights solving the first-order equation for any
configuration whose eleven vertex rows are surjective. -/
lemma exists_vertex_weights {f : ℝ → ℝ} {X : Points 7}
    (hcfg : Configuration X) (hfull : FullRank X)
    (hsurj : Function.Surjective (rowMap11 X))
    (hrot0 : ∀ a : E, firstVar f X (rot X a) = 0) :
    ∃ u : S11Idx → ℝ,
      ∀ v : Points 7, Tangent X v →
        firstVar f X v + ∑ q : S11Idx, u q * edgeD X v q.1.1 q.1.2 = 0 := by
  classical
  let J : tanSub X →ₗ[ℝ] (S11Idx → ℝ) := rowMap11 X
  let g : tanSub X →ₗ[ℝ] ℝ :=
    (-(firstVarLinear f X)).comp (Submodule.subtype (tanSub X))
  have hJker : ∀ v : tanSub X, J v = 0 → g v = 0 := by
    intro v hv
    have hvK : v ∈ K11 X := hv
    rw [K11_eq_rotSub hcfg hfull hsurj] at hvK
    rw [LinearMap.mem_range] at hvK
    obtain ⟨a, ha⟩ := hvK
    have hval : v.1 = rot X a := by
      have := congrArg (fun u : tanSub X => u.1) ha
      simpa [rotSub] using this.symm
    simp [g, LinearMap.comp_apply, firstVarLinear, hval, hrot0 a]
  obtain ⟨Slin, hS⟩ := LinearMap.exists_rightInverse_of_surjective J
    (LinearMap.range_eq_top.mpr hsurj)
  let S : (S11Idx → ℝ) →ₗ[ℝ] tanSub X := Slin
  have hJS : ∀ t, J (S t) = t := by
    intro t
    have h := congrArg (fun F : (S11Idx → ℝ) →ₗ[ℝ] (S11Idx → ℝ) => F t) hS
    simpa [S] using h
  let e : S11Idx → (S11Idx → ℝ) := fun q j => if q = j then 1 else 0
  let u : S11Idx → ℝ := fun q => g (S (e q))
  refine ⟨u, ?_⟩
  intro v hv
  let vt : tanSub X := ⟨v, hv⟩
  have hexp : g (S (J vt)) = ∑ q : S11Idx, (J vt) q * u q := by
    have hpi := LinearMap.pi_apply_eq_sum_univ S (J vt)
    calc g (S (J vt)) = g (∑ q : S11Idx, (J vt) q • S (e q)) := by
          rw [hpi]
      _ = ∑ q : S11Idx, (J vt) q * g (S (e q)) := by
          rw [map_sum]; refine Finset.sum_congr rfl fun q _ => ?_
          rw [map_smul, smul_eq_mul]
      _ = ∑ q : S11Idx, (J vt) q * u q := rfl
  have hdiff : S (J vt) - vt ∈ LinearMap.ker J := by
    rw [LinearMap.mem_ker, map_sub, hJS, sub_self]
  have hge : g (S (J vt)) = g vt := by
    have := hJker (S (J vt) - vt) hdiff
    rw [map_sub] at this
    exact sub_eq_zero.mp this
  have hgv : g vt = - firstVar f X v := rfl
  have hvJ : ∀ q : S11Idx, (J vt) q = edgeD X v q.1.1 q.1.2 := fun q => rfl
  have hsum : ∑ q : S11Idx, edgeD X v q.1.1 q.1.2 * u q = - firstVar f X v := by
    have hexp' := hexp
    simp only [hvJ] at hexp'
    rw [← hexp', hge]
    rfl
  have hsum' : ∑ q : S11Idx, u q * edgeD X v q.1.1 q.1.2 =
      ∑ q : S11Idx, edgeD X v q.1.1 q.1.2 * u q :=
    Finset.sum_congr rfl fun q _ => mul_comm _ _
  rw [hsum', hsum]
  ring

/-- The weights also solve the exact ambient Riesz-vector equation. -/
lemma edgeMap_eq_of_weights {f : ℝ → ℝ} {X : Points 7} (hcfg : Configuration X)
    {s : ℝ} (u : S11Idx → ℝ)
    (hu : ∀ v : Points 7, Tangent X v →
      firstVar f X v + ∑ q : S11Idx, u q * edgeD X v q.1.1 q.1.2 = 0)
    (hf : f = softExp s) :
    edgeMap X u = - firstRiesz s X := by
  subst hf
  have hvec : edgeMap X u + firstRiesz s X = 0 := by
    apply pInner_eq_zero_of_forall
    intro w
    rw [pInner_add_left, pInner_edgeMap, inner_firstRiesz]
    have hw := hu (tangentProj X w) (tangentProj_tangent hcfg w)
    linarith
  exact eq_neg_of_add_eq_zero_left hvec




/-! ## Joint continuity of `firstRiesz` -/

lemma firstRiesz_joint_continuousAt {s0 : ℝ} (hs0 : s0 ≠ 0) (X0 : Points 7) :
    ContinuousAt (fun p : ℝ × Points 7 => firstRiesz p.1 p.2) (s0, X0) := by
  have hev : (fun p : ℝ × Points 7 => firstRiesz p.1 p.2) =ᶠ[𝓝 (s0, X0)]
      (fun p : ℝ × Points 7 =>
        ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j),
          Real.exp (p.1 * ⟪p.2 i, p.2 j⟫) • edgeRiesz p.2 i j) := by
    filter_upwards [(isOpen_ne.preimage continuous_fst).mem_nhds (by simpa using hs0)]
      with p hp
    rw [firstRiesz_eq_sum_edgeRiesz, deriv_softExp_eq hp]
  refine ContinuousAt.congr ?_ hev.symm
  apply ContinuousAt.finset_sum' Finset.univ
  intro i _
  apply ContinuousAt.finset_sum'
  intro j hj
  have hij : i < j := (Finset.mem_filter.mp hj).2
  have h1 : ContinuousAt (fun p : ℝ × Points 7 => Real.exp (p.1 * ⟪p.2 i, p.2 j⟫))
      (s0, X0) := by fun_prop
  have h2 : ContinuousAt (fun p : ℝ × Points 7 => edgeRiesz p.2 i j) (s0, X0) := by
    have h := ContinuousAt.comp (g := fun X : Points 7 => edgeRiesz X i j)
      (f := fun p : ℝ × Points 7 => p.2) (x := (s0, X0))
      (continuousAt_edgeRiesz X0 (ne_of_lt hij)) continuous_snd.continuousAt
    simpa [Function.comp_def] using h
  exact h1.smul h2

/-- For small `δ`, every solution of the eleven-row vertex equation has strictly
positive weight at a fixed old contact `q ∈ S9f`, uniformly for `|s-s7|<1`. -/
theorem vertex_weights_S9_pos_one (hM521 : M521) (q0 : S11Idx) (hq0 : q0.1 ∈ S9f) :
    ∃ δ0 > 0, ∀ δ, 0 < δ → δ < δ0 → ∀ s : ℝ,
      |s - sevenThreshold| < 1 → ∀ u : S11Idx → ℝ,
        edgeMap (vertexZ δ) u = - firstRiesz s (vertexZ δ) → 0 < u q0 := by
  have hs7pos : 0 < sevenThreshold := by
    have hlow : (3.6015637 : ℝ) < sevenThreshold :=
      Sphere.Proofs.M529Work.M3.internal_M523.1
    linarith
  have hs7ne : sevenThreshold ≠ 0 := hs7pos.ne'
  have hXlim : Tendsto vertexZ (𝓝[>] (0 : ℝ)) (𝓝 optSeven) := vertexZ_tendsto
  have hK : IsCompact (Set.Icc (sevenThreshold - 1) (sevenThreshold + 1)) := isCompact_Icc
  have hs7gt1 : (1 : ℝ) < sevenThreshold := by
    have hlow2 : (3.6015637 : ℝ) < sevenThreshold :=
      Sphere.Proofs.M529Work.M3.internal_M523.1
    linarith
  have hContF : ContinuousOn (fun p : ℝ × Points 7 => firstRiesz p.1 p.2)
      (Set.Icc (sevenThreshold - 1) (sevenThreshold + 1) ×ˢ Metric.closedBall optSeven 1) := by
    intro p hp
    have hspos : p.1 ≠ 0 := by
      have h1 := hp.1.1
      linarith
    exact (firstRiesz_joint_continuousAt hspos p.2).continuousWithinAt
  obtain ⟨C, hCbound⟩ :=
    (hK.prod (isCompact_closedBall optSeven 1)).exists_bound_of_continuousOn hContF
  have hCnn : 0 ≤ C := by
    have hmem0 : (sevenThreshold, optSeven) ∈
        Set.Icc (sevenThreshold - 1) (sevenThreshold + 1) ×ˢ Metric.closedBall optSeven 1 := by
      simp [Metric.mem_closedBall]
    have hb := hCbound (sevenThreshold, optSeven) hmem0
    exact le_trans (norm_nonneg _) hb
  let C' : ℝ := C + 1
  have hC'pos : 0 < C' := by dsimp [C']; linarith
  have hinj : Function.Injective (edgeMap optSeven) := edgeMap_optSeven_injective
  have hker : LinearMap.ker (edgeMap optSeven).toLinearMap = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro u hu
    apply hinj
    simpa using hu
  obtain ⟨Kanti, hKanti, hKle⟩ :=
    (edgeMap optSeven).toLinearMap.exists_antilipschitzWith hker
  let cA : ℝ := 1 / (Kanti : ℝ)
  have hKantiR : 0 < (Kanti : ℝ) := by positivity
  have hcApos : 0 < cA := by positivity
  have hA0lower : ∀ u : S11Idx → ℝ, cA * ‖u‖ ≤ ‖edgeMap optSeven u‖ := by
    intro u
    have h := hKle.le_mul_norm (map_zero (edgeMap optSeven).toLinearMap) u
    have h2 : ‖u‖ / (Kanti : ℝ) ≤ ‖edgeMap optSeven u‖ := by
      rw [div_le_iff₀ hKantiR, mul_comm]
      exact h
    have hc : cA * ‖u‖ = ‖u‖ / (Kanti : ℝ) := by
      dsimp [cA]; field_simp
    rw [hc]
    exact h2
  by_contra hcon
  have hcon' : ∀ δ0 : ℝ, 0 < δ0 → ∃ δ, 0 < δ ∧ δ < δ0 ∧
      ∃ s, |s - sevenThreshold| < 1 ∧ ∃ u : S11Idx → ℝ,
        edgeMap (vertexZ δ) u = - firstRiesz s (vertexZ δ) ∧ u q0 ≤ 0 := by
    intro δ0 hδ0
    by_contra hno
    apply hcon
    refine ⟨δ0, hδ0, ?_⟩
    intro δ hδ hδlt s hs u hu
    by_contra hle
    exact hno ⟨δ, hδ, hδlt, s, hs, u, hu, le_of_not_gt hle⟩
  have hfreq : ∀ n : ℕ, ∃ δ, 0 < δ ∧ δ < 1 / (n + 1 : ℝ) ∧
      ∃ s, |s - sevenThreshold| < 1 ∧ ∃ u : S11Idx → ℝ,
        edgeMap (vertexZ δ) u = - firstRiesz s (vertexZ δ) ∧ u q0 ≤ 0 := by
    intro n
    have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    exact hcon' (1 / (n + 1 : ℝ)) hpos
  choose δ hδpos hδlt s hs u hu hle using hfreq
  have hδtend : Tendsto δ atTop (𝓝[>] (0 : ℝ)) := by
    have hδ0 : Tendsto δ atTop (𝓝 (0 : ℝ)) := by
      have hlim : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0) := by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have hnorm : Tendsto (fun n : ℕ => ‖δ n - 0‖) atTop (𝓝 0) := by
        refine squeeze_zero' (f := fun n : ℕ => ‖δ n - 0‖)
          (g := fun n : ℕ => (1 : ℝ) / (n + 1 : ℝ))
          (Eventually.of_forall fun n => norm_nonneg _) ?_ hlim
        filter_upwards with n
        rw [Real.norm_eq_abs, sub_zero, abs_of_pos (hδpos n)]
        exact le_of_lt (hδlt n)
      exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm
    exact tendsto_nhdsWithin_iff.mpr ⟨hδ0, Eventually.of_forall hδpos⟩
  have hXu : Tendsto (fun n => vertexZ (δ n)) atTop (𝓝 optSeven) := hXlim.comp hδtend
  have hop : Tendsto (fun n => ‖edgeMap (vertexZ (δ n)) - edgeMap optSeven‖) atTop (𝓝 0) := by
    have h := (tendsto_iff_norm_sub_tendsto_zero.mp tendsto_edgeMap_vertexZ).comp hδtend
    simpa [Function.comp_def] using h
  -- eventual uniform bound
  have hevbound : ∀ᶠ n in atTop, ‖u n‖ ≤ 2 * C' / cA := by
    filter_upwards [hXu.eventually (Metric.ball_mem_nhds optSeven zero_lt_one),
      hop.eventually (Iio_mem_nhds (by linarith [hcApos] : (0:ℝ) < cA / 2))]
      with n hXb hopn
    have hXcb : vertexZ (δ n) ∈ Metric.closedBall optSeven 1 :=
      Metric.ball_subset_closedBall hXb
    have hFb : ‖firstRiesz (s n) (vertexZ (δ n))‖ ≤ C := by
      have hmem : (s n, vertexZ (δ n)) ∈
          Set.Icc (sevenThreshold - 1) (sevenThreshold + 1) ×ˢ Metric.closedBall optSeven 1 := by
        refine ⟨?_, hXcb⟩
        have := abs_lt.mp (hs n)
        constructor <;> linarith
      exact hCbound (s n, vertexZ (δ n)) hmem
    have hA0u : ‖edgeMap optSeven (u n)‖ ≤ ‖edgeMap (vertexZ (δ n)) (u n)‖ +
        ‖edgeMap optSeven (u n) - edgeMap (vertexZ (δ n)) (u n)‖ := by
      have h := norm_add_le (edgeMap (vertexZ (δ n)) (u n))
        (edgeMap optSeven (u n) - edgeMap (vertexZ (δ n)) (u n))
      simpa [sub_add_cancel] using h
    have hdiff : ‖edgeMap optSeven (u n) - edgeMap (vertexZ (δ n)) (u n)‖ ≤
        (cA / 2) * ‖u n‖ := by
      have h1 : edgeMap optSeven (u n) - edgeMap (vertexZ (δ n)) (u n) =
          (edgeMap optSeven - edgeMap (vertexZ (δ n))) (u n) := rfl
      rw [h1]
      have h2 := ContinuousLinearMap.le_opNorm
        (edgeMap optSeven - edgeMap (vertexZ (δ n))) (u n)
      have hnorm : ‖edgeMap optSeven - edgeMap (vertexZ (δ n))‖ < cA / 2 := by
        simpa [norm_sub_rev] using hopn
      exact h2.trans (mul_le_mul_of_nonneg_right hnorm.le (norm_nonneg _))
    have hlow : cA * ‖u n‖ ≤ C + (cA / 2) * ‖u n‖ := by
      calc cA * ‖u n‖ ≤ ‖edgeMap optSeven (u n)‖ := hA0lower (u n)
        _ ≤ ‖edgeMap (vertexZ (δ n)) (u n)‖ + (cA / 2) * ‖u n‖ := by
              refine hA0u.trans (add_le_add ?_ hdiff)
              simpa [hu n] using hFb
        _ ≤ C + (cA / 2) * ‖u n‖ := by
              gcongr
              simpa [hu n] using hFb
    have hc : 0 < cA / 2 := by positivity
    have hb : (cA / 2) * ‖u n‖ ≤ C := by linarith [hlow]
    have hb2 := mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ (cA / 2)⁻¹)
    have heq : (cA / 2)⁻¹ * ((cA / 2) * ‖u n‖) = ‖u n‖ := by field_simp
    rw [heq] at hb2
    have hcalc : (cA / 2)⁻¹ * C = 2 * C / cA := by
      field_simp
    calc ‖u n‖ ≤ (cA / 2)⁻¹ * C := hb2
      _ = 2 * C / cA := hcalc
      _ ≤ 2 * C' / cA := by
            have : 0 < cA := hcApos
            gcongr
            dsimp [C']; linarith
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hevbound
  let B : ℝ := max (2 * C' / cA) (∑ k ∈ Finset.range (N + 1), ‖u k‖ + 1)
  have huB : ∀ n, ‖u n‖ ≤ B := by
    intro n
    by_cases hn : N ≤ n
    · exact le_trans (hN n hn) (le_max_left _ _)
    · have hmem : n ∈ Finset.range (N + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_lt (lt_of_not_ge hn))
      have hsum : ‖u n‖ ≤ ∑ k ∈ Finset.range (N + 1), ‖u k‖ :=
        Finset.single_le_sum (f := fun k => ‖u k‖) (fun k _ => norm_nonneg _) hmem
      refine le_trans hsum ?_
      have hnn : 0 ≤ ∑ k ∈ Finset.range (N + 1), ‖u k‖ :=
        Finset.sum_nonneg fun k _ => norm_nonneg _
      dsimp [B]
      linarith [le_max_right (2 * C' / cA) (∑ k ∈ Finset.range (N + 1), ‖u k‖ + 1)]
  -- extract a convergent subsequence of `(s n, u n)`
  let K3 : Set (ℝ × (S11Idx → ℝ)) :=
    Set.Icc (sevenThreshold - 1) (sevenThreshold + 1) ×ˢ Metric.closedBall (0 : S11Idx → ℝ) B
  have hK3 : IsCompact K3 := hK.prod (isCompact_closedBall _ _)
  have hmem3 : ∀ n, (s n, u n) ∈ K3 := by
    intro n
    constructor
    · have := abs_lt.mp (hs n); constructor <;> linarith
    · simpa [Metric.mem_closedBall] using huB n
  obtain ⟨⟨sstar, ustar⟩, hstar, φ, hφ, hlim⟩ := hK3.tendsto_subseq hmem3
  have hss : Tendsto (fun n => s (φ n)) atTop (𝓝 sstar) :=
    (continuous_fst.tendsto (sstar, ustar)).comp hlim
  have hUU : Tendsto (fun n => u (φ n)) atTop (𝓝 ustar) :=
    (continuous_snd.tendsto (sstar, ustar)).comp hlim
  have hδsub : Tendsto (fun n => δ (φ n)) atTop (𝓝[>] (0 : ℝ)) :=
    hδtend.comp hφ.tendsto_atTop
  have hXsub : Tendsto (fun n => vertexZ (δ (φ n))) atTop (𝓝 optSeven) := hXlim.comp hδsub
  have hsstar_pos : 0 < sstar := by
    have hlow := hstar.1.1
    have hgt : (2 : ℝ) < sevenThreshold := by
      have hlow2 : (3.6015637 : ℝ) < sevenThreshold :=
        Sphere.Proofs.M529Work.M3.internal_M523.1
      linarith
    linarith
  -- pass the equation to the limit
  have hleft : Tendsto (fun n => edgeMap (vertexZ (δ (φ n))) (u (φ n))) atTop
      (𝓝 (edgeMap optSeven ustar)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hopφ : Tendsto (fun n => ‖edgeMap (vertexZ (δ (φ n))) - edgeMap optSeven‖)
        atTop (𝓝 0) := hop.comp hφ.tendsto_atTop
    have hA0lim : Tendsto (fun n => edgeMap optSeven (u (φ n) - ustar)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => u (φ n) - ustar) atTop (𝓝 0) := by
        simpa using hUU.sub (tendsto_const_nhds (x := ustar))
      have hcont : Continuous (edgeMap optSeven : (S11Idx → ℝ) → Points 7) :=
        (edgeMap optSeven).continuous
      have h2 := hcont.tendsto (0 : S11Idx → ℝ)
      simpa [Function.comp_def, map_sub] using h2.comp h1
    have hA0limn : Tendsto (fun n => ‖edgeMap optSeven (u (φ n) - ustar)‖) atTop (𝓝 0) := by
      simpa using hA0lim.norm
    refine squeeze_zero
      (f := fun n => ‖edgeMap (vertexZ (δ (φ n))) (u (φ n)) - edgeMap optSeven ustar‖)
      (g := fun n => ‖edgeMap (vertexZ (δ (φ n))) - edgeMap optSeven‖ * B +
        ‖edgeMap optSeven (u (φ n) - ustar)‖)
      (fun n => norm_nonneg _) (fun n => ?_) ?_
    · have hsplit : edgeMap (vertexZ (δ (φ n))) (u (φ n)) - edgeMap optSeven ustar =
          (edgeMap (vertexZ (δ (φ n))) - edgeMap optSeven) (u (φ n)) +
            edgeMap optSeven (u (φ n) - ustar) := by
        simp only [ContinuousLinearMap.sub_apply, map_sub]; abel
      rw [hsplit]
      calc ‖(edgeMap (vertexZ (δ (φ n))) - edgeMap optSeven) (u (φ n)) +
            edgeMap optSeven (u (φ n) - ustar)‖
          ≤ ‖(edgeMap (vertexZ (δ (φ n))) - edgeMap optSeven) (u (φ n))‖ +
              ‖edgeMap optSeven (u (φ n) - ustar)‖ := norm_add_le _ _
        _ ≤ ‖edgeMap (vertexZ (δ (φ n))) - edgeMap optSeven‖ * ‖u (φ n)‖ +
              ‖edgeMap optSeven (u (φ n) - ustar)‖ := by
              gcongr
              exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖edgeMap (vertexZ (δ (φ n))) - edgeMap optSeven‖ * B +
              ‖edgeMap optSeven (u (φ n) - ustar)‖ := by
              gcongr
              exact huB (φ n)
    · have h1 : Tendsto (fun n => ‖edgeMap (vertexZ (δ (φ n))) - edgeMap optSeven‖ * B)
          atTop (𝓝 0) := by simpa using hopφ.mul_const B
      simpa using h1.add hA0limn
  have hright : Tendsto (fun n => -firstRiesz (s (φ n)) (vertexZ (δ (φ n)))) atTop
      (𝓝 (-firstRiesz sstar optSeven)) := by
    have hpair : Tendsto (fun n => (s (φ n), vertexZ (δ (φ n)))) atTop
        (𝓝 (sstar, optSeven)) := hss.prodMk_nhds hXsub
    exact ((firstRiesz_joint_continuousAt hsstar_pos.ne' optSeven).tendsto.comp hpair).neg
  have heq_lim : edgeMap optSeven ustar = - firstRiesz sstar optSeven := by
    have hright' : Tendsto (fun n => edgeMap (vertexZ (δ (φ n))) (u (φ n))) atTop
        (𝓝 (-firstRiesz sstar optSeven)) := by
      refine hright.congr' ?_
      filter_upwards with n
      exact (hu (φ n)).symm
    exact tendsto_nhds_unique hleft hright'
  -- compare with the limit solution at optSeven
  obtain ⟨a, b, ha, hb, hprops, hfirst⟩ := W0S11_solution hM521 hsstar_pos
  have hcfgOpt : Configuration optSeven := by
    have := Sphere.Proofs.M529Work.Numeric.M517_proved.2.2.1
    simpa using this
  have hWsol : edgeMap optSeven (W0S11 a b) = - firstRiesz sstar optSeven :=
    edgeMap_eq_of_weights hcfgOpt (W0S11 a b) hfirst rfl
  have hu_eq : ustar = W0S11 a b := edgeMap_optSeven_injective (heq_lim.trans hWsol.symm)
  have hpos_q : 0 < ustar q0 := by
    rw [hu_eq]
    exact (hprops q0).1 hq0
  have hlimq : Tendsto (fun n => u (φ n) q0) atTop (𝓝 (ustar q0)) :=
    (tendsto_pi_nhds.mp hUU) q0
  obtain ⟨n, hn⟩ := (hlimq.eventually (Ioi_mem_nhds hpos_q)).exists
  linarith [hle (φ n), hn]


/-- Uniform positivity of the nine old vertex multipliers for all solutions of
the eleven-row equation near the critical exponent. -/
theorem vertex_weights_S9_pos (hM521 : M521) :
    ∃ δ0 > 0, ∀ δ, 0 < δ → δ < δ0 → ∀ s : ℝ,
      |s - sevenThreshold| < 1 → ∀ u : S11Idx → ℝ,
        edgeMap (vertexZ δ) u = - firstRiesz s (vertexZ δ) →
        ∀ q : S11Idx, q.1 ∈ S9f → 0 < u q := by
  classical
  have hmain : ∀ S : Finset S11Idx, (∀ q ∈ S, q.1 ∈ S9f) →
      ∃ δ0 > 0, ∀ δ, 0 < δ → δ < δ0 → ∀ s : ℝ,
        |s - sevenThreshold| < 1 → ∀ u : S11Idx → ℝ,
          edgeMap (vertexZ δ) u = - firstRiesz s (vertexZ δ) →
          ∀ q ∈ S, 0 < u q := by
    intro S
    refine Finset.induction_on S ?base ?step
    · intro hS
      refine ⟨1, by norm_num, ?_⟩
      intro δ hδ hδlt s hs u hu q hq
      simp at hq
    · intro a T haT ih hsub
      have haS9 : a.1 ∈ S9f := hsub a (Finset.mem_insert_self a T)
      have hTsub : ∀ q ∈ T, q.1 ∈ S9f := fun q hq =>
        hsub q (Finset.mem_insert_of_mem hq)
      obtain ⟨δT, hδTpos, hT⟩ := ih hTsub
      obtain ⟨δa, hδapos, hapos⟩ := vertex_weights_S9_pos_one hM521 a haS9
      refine ⟨min δT δa, lt_min hδTpos hδapos, ?_⟩
      intro δ hδ hδlt s hs u hu q hq
      have hb := hδlt
      rw [lt_min_iff] at hb
      rcases Finset.mem_insert.mp hq with rfl | hqT
      · exact hapos δ hδ hb.2 s hs u hu
      · exact hT δ hδ hb.1 s hs u hu q hqT
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
    hmain (Finset.univ.filter (fun q : S11Idx => q.1 ∈ S9f))
      (fun q hq => (Finset.mem_filter.mp hq).2)

end Sphere.Proofs.M528Work.M3Win
