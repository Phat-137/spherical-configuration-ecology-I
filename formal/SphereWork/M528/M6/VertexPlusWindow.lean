import SphereWork.M528.M3Win.VertexSigns
import SphereWork.M528.Classification

/-!
# Uniform first-variation sign along the plus vertex curve on the window

The first variation along `vCurvePlus` is `-E'(-w)` where
`E(u) = Energy (dot (softExp s)) (gapLine (codeM+δ) u)` and `w = vertexWidth δ`.
A Taylor expansion of `E'` around `-w` expressed at `0` gives
`firstVarPlus = 2 c₂ w - 3 c₃ w² + O(w³)` with `c_j = sevenCoef j s (codeM+δ)`.
After dividing by `δ²` this converges to `L (2 (K + ρ A_s) - 3 L B₀)`.
-/

set_option maxHeartbeats 3200000

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set Finset

namespace Sphere.Proofs.M528Work.M6

open Sphere Sphere.Tasks Sphere.Work.M529
open Sphere.Proofs.M529Work.Geo Sphere.Proofs.M529Work.M3

/-- A bound on the fourth derivative of an analytic function near its centre
of analyticity. -/
private lemma analytic_fourth_deriv_bound {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {f : V → ℝ} {a : V} (ha : AnalyticAt ℝ f a) :
    ∃ R C : ℝ, 0 < R ∧ 0 ≤ C ∧ ∀ q ∈ Metric.ball a R,
      AnalyticAt ℝ f q ∧ ‖iteratedFDeriv ℝ 4 f q‖ ≤ C := by
  let C : ℝ := ‖iteratedFDeriv ℝ 4 f a‖ + 1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hcont : ContinuousAt (iteratedFDeriv ℝ 4 f) a :=
    ((ha.contDiffAt (n := 5)).differentiableAt_iteratedFDeriv (by norm_num)).continuousAt
  have hNorm : ∀ᶠ q in 𝓝 a, ‖iteratedFDeriv ℝ 4 f q‖ < C :=
    hcont.norm.eventually_lt_const (by dsimp [C]; linarith)
  obtain ⟨R, hR, hball⟩ :=
    Metric.eventually_nhds_iff_ball.mp (ha.eventually_analyticAt.and hNorm)
  exact ⟨R, C, hR, hC, fun q hq => ⟨(hball q hq).1, (hball q hq).2.le⟩⟩

/-- The degree-two Taylor polynomial evaluated at `x`. -/
private lemma taylor_eval_two {f : ℝ → ℝ} {x : ℝ} (hx : x ≠ 0)
    (hf : ∀ u ∈ Set.uIcc (0 : ℝ) x, ContDiffAt ℝ 3 f u) :
    taylorWithinEval f 2 (Set.uIcc (0 : ℝ) x) 0 x =
      f 0 + iteratedDeriv 1 f 0 * x + iteratedDeriv 2 f 0 * x ^ 2 / 2 := by
  have hmem0 : (0 : ℝ) ∈ Set.uIcc (0 : ℝ) x := by simp [Set.uIcc]
  have hcont0 : ContDiffAt ℝ 3 f 0 := hf 0 hmem0
  have hne : (0 : ℝ) ≠ x := Ne.symm hx
  rw [taylor_within_apply]
  change ∑ k ∈ Finset.range 3, (((k.factorial : ℕ) : ℝ)⁻¹ * (x - 0) ^ k) •
      iteratedDerivWithin k f (Set.uIcc (0 : ℝ) x) 0 = _
  have hk : ∀ k ∈ Finset.range 3,
      iteratedDerivWithin k f (Set.uIcc (0 : ℝ) x) 0 = iteratedDeriv k f 0 := by
    intro k hk
    have hkle : (k : WithTop ℕ∞) ≤ 3 := by
      have := Finset.mem_range.mp hk
      exact_mod_cast Nat.le_of_lt this
    exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne)
      (hcont0.of_le hkle) hmem0
  have hsum : (∑ k ∈ Finset.range 3, (((k.factorial : ℕ) : ℝ)⁻¹ * (x - 0) ^ k) •
      iteratedDerivWithin k f (Set.uIcc (0 : ℝ) x) 0) =
      ∑ k ∈ Finset.range 3, (((k.factorial : ℕ) : ℝ)⁻¹ * (x - 0) ^ k) •
        iteratedDeriv k f 0 :=
    Finset.sum_congr rfl fun k hk' => by rw [hk k hk']
  rw [hsum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, sub_zero, smul_eq_mul,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_mul, pow_zero,
    pow_one]
  norm_num [Nat.factorial]
  ring

set_option maxHeartbeats 4000000 in
/-- Sequence form of the scaled first-variation limit along the plus vertex curve. -/
private lemma firstVar_plus_scaled_seq (hM523 : M523) {ρ : ℝ} {rs δs : ℕ → ℝ}
    (hρ : Tendsto rs atTop (𝓝 ρ))
    (hδ : Tendsto δs atTop (𝓝[>] (0 : ℝ))) :
    Tendsto (fun n => firstVar (softExp (sevenThreshold + rs n * δs n)) (vertexZ (δs n))
        (cvel (vCurvePlus (δs n))) / (δs n) ^ 2) atTop
      (𝓝 (sevenL * (2 * (sevenK + ρ * sevenAs) -
        3 * sevenL * sevenCoef 3 sevenThreshold codeM))) := by
  have hδ0 : Tendsto δs atTop (𝓝 (0 : ℝ)) := hδ.mono_right nhdsWithin_le_nhds
  have hδpos : ∀ᶠ n in atTop, 0 < δs n := hδ.eventually self_mem_nhdsWithin
  have hs7pos : 0 < sevenThreshold := sevenThreshold_pos hM523
  have hLpos : 0 < sevenL := sevenL_pos
  have hsn : Tendsto (fun n => sevenThreshold + rs n * δs n) atTop (𝓝 sevenThreshold) := by
    have h1 : Tendsto (fun n => sevenThreshold + rs n * δs n) atTop
        (𝓝 (sevenThreshold + ρ * 0)) := tendsto_const_nhds.add (hρ.mul hδ0)
    simpa using h1
  have hspos : ∀ᶠ n in atTop, 0 < sevenThreshold + rs n * δs n :=
    hsn.eventually (Ioi_mem_nhds hs7pos)
  have hMlt : ∀ᶠ n in atTop, codeM + δs n < 1 / 4 := by
    have hq : (0 : ℝ) < 1 / 4 - codeM := by linarith [Sphere.Proofs.M526Work.codeM_quarter]
    filter_upwards [hδ0.eventually (Iio_mem_nhds hq)] with n hn
    linarith
  have hdep : ∀ᶠ n in atTop, ∀ i : Fin 3,
      0.68 < sectorDepth (codeM + δs n) (vertexGaps (δs n) i) ∧
        sectorDepth (codeM + δs n) (vertexGaps (δs n) i) < 0.689 :=
    hδ.eventually (Filter.eventually_all.mpr fun i =>
      Sphere.Proofs.M529Work.M2Types.eventually_vertex_depth_bounds i
        (w := vertexWidth) vertexWidth_lim)
  have hwpos : ∀ᶠ n in atTop, 0 < vertexWidth (δs n) := hδ.eventually vertexWidth_positive
  have hrs_bound : ∀ᶠ n in atTop, |rs n| ≤ |ρ| + 2 := by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hρ) 1 zero_lt_one
    filter_upwards [eventually_ge_atTop N] with n hn
    have h := hN n hn
    have h2 : |rs n - ρ| < 1 := by simpa [Real.dist_eq] using h
    have h4 := abs_le.mp (le_of_lt h2)
    have h5 := neg_abs_le ρ
    have h6 := le_abs_self ρ
    rw [abs_le]
    constructor <;> linarith [h4.1, h4.2, h5, h6]
  have hw_bound : ∀ᶠ n in atTop,
      |vertexWidth (δs n)| ≤ 2 * (sevenL + 1) * δs n := by
    have h1 : ∀ᶠ n in atTop, vertexWidth (δs n) / δs n < sevenL + 1 :=
      (vertexWidth_lim.comp hδ).eventually (Iio_mem_nhds (by linarith : sevenL < sevenL + 1))
    filter_upwards [h1, hwpos, hδpos] with n hn hw hpos
    rw [abs_of_pos hw]
    have := (div_lt_iff₀ hpos).mp hn
    nlinarith [hw]
  let F : Q3 → ℝ := fun q => Sphere.Proofs.M526Work.reducedEnergy q.1 (q.2.1, q.2.2)
  let a0 : Q3 := (sevenThreshold, codeM, (0 : Vec 3))
  have hF_an : AnalyticAt ℝ F a0 :=
    Sphere.Proofs.M528Work.reducedEnergy_analytic_joint (sevenThreshold_ne_zero hM523) codeM_pos
      codeM_quarter
  obtain ⟨R, C, hRpos, hCnn, hbound⟩ := analytic_fourth_deriv_bound hF_an
  let z0 : Vec 3 := planePoint 2 (-1)
  let v : Q3 := (0, (0, z0))
  have hv_le : ‖v‖ ≤ 3 := by
    have hz : ‖z0‖ ≤ 3 := by
      rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i
      fin_cases i <;> simp [z0, planePoint] <;> norm_num
    simpa [v] using hz
  let B : ℝ := |ρ| + 2
  have hBpos : 0 < B := by dsimp [B]; positivity
  let an : ℕ → Q3 := fun n =>
    (sevenThreshold + rs n * δs n, (codeM + δs n, (0 : Vec 3)))
  have han_bound : ∀ᶠ n in atTop, ‖an n - a0‖ ≤ B * δs n := by
    filter_upwards [hrs_bound, hδpos] with n hrs hpos
    have h1 : |rs n * δs n| ≤ B * δs n := by
      rw [abs_mul, abs_of_pos hpos]
      exact mul_le_mul_of_nonneg_right hrs hpos.le
    have h2 : |δs n| ≤ B * δs n := by
      rw [abs_of_pos hpos]
      have hB1 : 1 ≤ B := by dsimp [B]; linarith [abs_nonneg ρ]
      nlinarith [hpos]
    have h3 : ‖sevenThreshold + rs n * δs n - sevenThreshold‖ ≤ B * δs n := by
      rw [show sevenThreshold + rs n * δs n - sevenThreshold = rs n * δs n by ring]
      rwa [Real.norm_eq_abs]
    have h4 : ‖(codeM + δs n, (0 : Vec 3)) - (codeM, (0 : Vec 3))‖ ≤ B * δs n := by
      rw [show (codeM + δs n, (0 : Vec 3)) - (codeM, (0 : Vec 3)) = (δs n, (0 : Vec 3)) by
        ext <;> simp]
      rw [Prod.norm_def]
      simp only [norm_zero]
      rw [Real.norm_eq_abs]
      exact max_le h2 (le_of_lt (mul_pos hBpos hpos))
    have h5 : an n - a0 =
        ((sevenThreshold + rs n * δs n) - sevenThreshold,
          ((codeM + δs n, (0 : Vec 3)) - (codeM, (0 : Vec 3)))) := rfl
    rw [h5, Prod.norm_def]
    exact max_le h3 h4
  have hball_ev : ∀ᶠ n in atTop, ∀ u : ℝ, |u| ≤ 2 * (sevenL + 1) * δs n →
      an n + u • v ∈ Metric.ball a0 R := by
    have hsmall : ∀ᶠ n in atTop, δs n < R / (B + 6 * (sevenL + 1) + 1) := by
      have hden : 0 < B + 6 * (sevenL + 1) + 1 := by positivity
      exact hδ0.eventually (Iio_mem_nhds (div_pos hRpos hden))
    filter_upwards [han_bound, hsmall, hδpos] with n han hsmalln hpos
    intro u hu
    rw [Metric.mem_ball, dist_eq_norm]
    have hcalc : ‖an n + u • v - a0‖ ≤ (B + 6 * (sevenL + 1)) * δs n := by
      have hunn : ‖u • v‖ = |u| * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]
      have hpos2 : 0 ≤ 2 * (sevenL + 1) * δs n := by positivity
      calc ‖an n + u • v - a0‖ = ‖(an n - a0) + u • v‖ := by congr 1; abel
        _ ≤ ‖an n - a0‖ + ‖u • v‖ := norm_add_le _ _
        _ ≤ B * δs n + (2 * (sevenL + 1) * δs n) * 3 := by
            rw [hunn]
            exact add_le_add han (mul_le_mul hu hv_le (norm_nonneg _) hpos2)
        _ = (B + 6 * (sevenL + 1)) * δs n := by ring
    refine hcalc.trans_lt ?_
    have hpos2 : 0 < B + 6 * (sevenL + 1) + 1 := by positivity
    have hR' : δs n * (B + 6 * (sevenL + 1) + 1) < R := (lt_div_iff₀ hpos2).mp hsmalln
    nlinarith [hpos, hR']
  have hEn_eq : ∀ n u, Energy (dot (softExp (sevenThreshold + rs n * δs n)))
      (gapLine (codeM + δs n) u) = F (an n + u • v) := by
    intro n u
    let wvec : Vec 3 := u • planePoint 2 (-1)
    have hsum : (∑ i, wvec i) = 0 := by
      simp only [wvec, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, planePoint_sum, mul_zero]
    have h := Sphere.Proofs.M526Work.gapEnergy_reduced
      (softExp (sevenThreshold + rs n * δs n)) (codeM + δs n) wvec hsum
    have hgl : gapLine (codeM + δs n) u = gapPoints (codeM + δs n) wvec := by
      unfold gapLine
      congr 1
      funext i
      fin_cases i <;> simp [wvec, planePoint, Pi.smul_apply, smul_eq_mul] <;> ring
    have hpt : an n + u • v =
        (sevenThreshold + rs n * δs n, (codeM + δs n, wvec)) := by
      apply Prod.ext
      · simp [an, v]
      · apply Prod.ext
        · simp [an, v]
        · funext i
          simp [an, v, wvec, z0, Pi.add_apply, Pi.smul_apply]
    have hF : F (an n + u • v) = Sphere.Proofs.M526Work.gapEnergySym
        (softExp (sevenThreshold + rs n * δs n)) (codeM + δs n)
        (wvec 0) (wvec 1) (wvec 2) := by
      rw [hpt]
      rfl
    rw [hgl, h, hF]
  have hvCurve : ∀ n t, vCurvePlus (δs n) t =
      gapLine (codeM + δs n) (-(vertexWidth (δs n)) - t) := by
    intro n t
    unfold vCurvePlus gapLine
    congr 1
    funext i
    fin_cases i <;>
      simp [vertexGaps, facetPoint, gapDirPlus, Pi.smul_apply, Pi.add_apply, smul_eq_mul] <;> ring
  -- main eventual estimate
  have hmain : ∀ᶠ n in atTop,
      |firstVar (softExp (sevenThreshold + rs n * δs n)) (vertexZ (δs n))
          (cvel (vCurvePlus (δs n))) - (2 * sevenCoef 2 (sevenThreshold + rs n * δs n)
            (codeM + δs n) * vertexWidth (δs n) -
          3 * sevenCoef 3 (sevenThreshold + rs n * δs n) (codeM + δs n) *
            (vertexWidth (δs n)) ^ 2)| ≤
        C * ‖v‖ ^ 4 * (vertexWidth (δs n)) ^ 3 / 6 := by
    filter_upwards [hδpos, hspos, hMlt, hdep, hwpos, hw_bound, hball_ev] with n hδn hsn'
      hMltn hdepn hwn hwbd hballn
    set s := sevenThreshold + rs n * δs n
    set m := codeM + δs n
    set w := vertexWidth (δs n)
    let E : ℝ → ℝ := fun u => F (an n + u • v)
    have hEcurve : ∀ u : ℝ, Energy (dot (softExp s)) (gapLine m u) = E u := fun u => hEn_eq n u
    -- analyticity at all u in [-w, w]
    have hE_an : ∀ u : ℝ, |u| ≤ w → AnalyticAt ℝ E u := by
      intro u hu
      have hwle : w ≤ 2 * (sevenL + 1) * δs n := by
        rw [← abs_of_pos hwn]; exact hwbd
      have hu2 : |u| ≤ 2 * (sevenL + 1) * δs n := le_trans hu hwle
      have hmem : an n + u • v ∈ Metric.ball a0 R := hballn u hu2
      have hline : AnalyticAt ℝ (fun q : ℝ => an n + q • v) u := by
        let A : ℝ →L[ℝ] Q3 := (ContinuousLinearMap.id ℝ ℝ).smulRight v
        have h := (analyticAt_const (v := an n)).add (A.analyticAt u)
        have hfun : (fun q : ℝ => an n + q • v) = ((fun _ : ℝ => an n) + ⇑A) := by
          funext q
          simp [A]
        rw [hfun]
        exact h
      have := (hbound _ hmem).1.comp_of_eq hline rfl
      simpa [E, Function.comp_def] using this
    -- coefficient values at zero
    have hfunE : (fun v : ℝ => Energy (dot (softExp s)) (gapLine m v)) = E :=
      funext hEcurve
    have h7_1 : sevenCoef 1 s m = 0 := by
      rw [← planeCoef_match 1 s m]
      exact planeCoef_one s (by linarith [Sphere.Proofs.M526Work.codeM_pos, hδn]) hMltn 2 (-1)
    have hg0 : deriv E 0 = 0 := by
      have h := h7_1
      unfold sevenCoef at h
      rw [hfunE] at h
      have h' : iteratedDeriv 1 E 0 = 0 := by simpa [Nat.factorial] using h
      simpa [iteratedDeriv_one] using h'
    have hgd1 : iteratedDeriv 1 (deriv E) 0 = 2 * sevenCoef 2 s m := by
      have h : sevenCoef 2 s m = iteratedDeriv 2 E 0 / 2 := by
        unfold sevenCoef
        rw [hfunE]
        norm_num [Nat.factorial]
      have h2 : iteratedDeriv 2 E 0 = 2 * sevenCoef 2 s m := by rw [h]; ring
      have hd2 : iteratedDeriv 2 E 0 = deriv (deriv E) 0 := by
        have hh := congrFun (iteratedDeriv_succ (f := E) (n := 1)) 0
        rwa [iteratedDeriv_one] at hh
      rw [iteratedDeriv_one, ← h2, hd2]
    have hgd2 : iteratedDeriv 2 (deriv E) 0 = 6 * sevenCoef 3 s m := by
      have h : sevenCoef 3 s m = iteratedDeriv 3 E 0 / 6 := by
        unfold sevenCoef
        rw [hfunE]
        norm_num [Nat.factorial]
      have h3 : iteratedDeriv 3 E 0 = 6 * sevenCoef 3 s m := by rw [h]; ring
      have hd3 : iteratedDeriv 3 E 0 = iteratedDeriv 2 (deriv E) 0 :=
        congrFun (iteratedDeriv_succ' (f := E) (n := 2)) 0
      rw [← h3, hd3]
    -- differentiability and analyticity of deriv E on the interval
    have hcont : ∀ u ∈ Set.uIcc (0 : ℝ) (-w), ContDiffAt ℝ 3 (deriv E) u := by
      intro u hu
      have huabs : |u| ≤ w := by
        rw [Set.mem_uIcc] at hu
        rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          (rw [abs_le]; constructor <;> linarith)
      have hAn := hE_an u huabs
      exact (hAn.contDiffAt (n := 4)).derivWithin (m := 3) (by norm_num)
    obtain ⟨t, ht, hT⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
      (f := deriv E) (x := -w) (x₀ := 0) (n := 2) (by linarith [hwn] : (0 : ℝ) ≠ -w)
      (fun u hu => (hcont u hu).contDiffWithinAt)
    have htaylor := taylor_eval_two (f := deriv E) (x := -w) (by linarith [hwn]) hcont
    rw [htaylor] at hT
    -- bound the fourth derivative at t
    have ht_abs : |t| ≤ w := by
      simp only [Set.uIoo, Set.mem_Ioo,
        min_eq_right (by linarith [hwn] : -w ≤ 0),
        max_eq_left (by linarith [hwn] : -w ≤ 0)] at ht
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    have hwle : w ≤ 2 * (sevenL + 1) * δs n := by
      rw [← abs_of_pos hwn]; exact hwbd
    have hmem_t : an n + t • v ∈ Metric.ball a0 R :=
      hballn t (le_trans ht_abs hwle)
    have hder4 : |iteratedDeriv 4 E t| ≤ C * ‖v‖ ^ 4 := by
      have hAn' : AnalyticAt ℝ F (an n + t • v) := (hbound _ hmem_t).1
      have heq : iteratedDeriv 4 E t =
          iteratedFDeriv ℝ 4 F (an n + t • v) (fun _ => v) :=
        Sphere.Proofs.M526Work.analytic_line_deriv hAn' 4
      rw [heq, ← Real.norm_eq_abs]
      have hb := (iteratedFDeriv ℝ 4 F (an n + t • v)).le_opNorm (fun _ => v)
      have hFb := (hbound _ hmem_t).2
      calc ‖iteratedFDeriv ℝ 4 F (an n + t • v) (fun _ => v)‖
          ≤ ‖iteratedFDeriv ℝ 4 F (an n + t • v)‖ * ∏ _i : Fin 4, ‖v‖ := hb
        _ = ‖iteratedFDeriv ℝ 4 F (an n + t • v)‖ * ‖v‖ ^ 4 := by
              simp [Finset.prod_const]
        _ ≤ C * ‖v‖ ^ 4 := by gcongr
    -- firstVar equals -deriv E (-w)
    have hfv : firstVar (softExp s) (vertexZ (δs n)) (cvel (vCurvePlus (δs n))) =
        - deriv E (-w) := by
      have hcomp : ∀ i : Fin 7, HasDerivAt (fun t : ℝ => vCurvePlus (δs n) t i)
          (cvel (vCurvePlus (δs n)) i) 0 := by
        intro i
        change HasDerivAt (fun t : ℝ => gapPoints (codeM + δs n)
            (vertexGaps (δs n) + t • gapDirPlus) i)
          (cvel (fun t : ℝ => gapPoints (codeM + δs n)
            (vertexGaps (δs n) + t • gapDirPlus)) i) 0
        exact vCurve_component_hasDerivAt (δs n) hδn hMltn hdepn gapDirPlus i
      have hderEnergy := hasDerivAt_energy_curve_of_hasDerivAt (s := s) hsn' hcomp
      have h0eq : vCurvePlus (δs n) 0 = vertexZ (δs n) := by
        unfold vCurvePlus
        rw [zero_smul, add_zero]
        exact (vertexZ_eq_gapPoints (δs n)).symm
      have hderEnergy' : HasDerivAt
          (fun t : ℝ => Energy (dot (softExp s)) (vCurvePlus (δs n) t))
          (firstVar (softExp s) (vertexZ (δs n)) (cvel (vCurvePlus (δs n)))) 0 := by
        simpa [h0eq] using hderEnergy
      have hEn_diff : DifferentiableAt ℝ E (-w) :=
        (hE_an (-w) (by rw [abs_neg, abs_of_pos hwn])).differentiableAt
      have hg : HasDerivAt (fun t : ℝ => -w - t) (-1) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => t) (1 : ℝ) 0 := hasDerivAt_id 0
        have h2 := (hasDerivAt_const (0 : ℝ) (-w)).sub h1
        convert h2 using 1
        ring
      have hderEcurve : HasDerivAt (fun t : ℝ => E (-w - t)) (deriv E (-w) * (-1)) 0 := by
        have hE' : HasDerivAt E (deriv E (-w)) (-w - 0) := by
          simpa using hEn_diff.hasDerivAt
        have h := hE'.comp 0 hg
        simpa [Function.comp_def] using h
      have hfunEq : (fun t : ℝ => Energy (dot (softExp s)) (vCurvePlus (δs n) t)) =
          fun t : ℝ => E (-w - t) := by
        funext t
        rw [hvCurve n t, hEcurve]
      have hderEcurve' : HasDerivAt
          (fun t : ℝ => Energy (dot (softExp s)) (vCurvePlus (δs n) t))
          (deriv E (-w) * (-1)) 0 :=
        hderEcurve.congr_of_eventuallyEq (Eventually.of_forall fun t => congrFun hfunEq t)
      have huniq := hderEnergy'.unique hderEcurve'
      rw [huniq]
      ring
    -- Taylor expansion of deriv E at -w
    have hExp : deriv E (-w) = -2 * sevenCoef 2 s m * w + 3 * sevenCoef 3 s m * w ^ 2
        - iteratedDeriv 4 E t * w ^ 3 / 6 := by
      rw [hg0, hgd1, hgd2] at hT
      have hnegw : -w - 0 = -w := by ring
      have hd3 : iteratedDeriv 3 (deriv E) t = iteratedDeriv 4 E t :=
        (congrFun (iteratedDeriv_succ' (f := E) (n := 3)) t).symm
      rw [hd3, hnegw] at hT
      ring_nf at hT ⊢
      linarith
    rw [hfv, hExp]
    have halg : -(-2 * sevenCoef 2 s m * w + 3 * sevenCoef 3 s m * w ^ 2 -
          iteratedDeriv 4 E t * w ^ 3 / 6) -
        (2 * sevenCoef 2 s m * w - 3 * sevenCoef 3 s m * w ^ 2) =
        iteratedDeriv 4 E t * w ^ 3 / 6 := by ring
    rw [halg, abs_div, abs_mul, abs_pow, abs_of_pos hwn]
    have h6 : |(6 : ℝ)| = 6 := by norm_num
    rw [h6]
    gcongr
  -- pass to the limit
  have hc2 := sevenCoef_two_window_seq hM523 hρ hδ
  have hc3 := sevenCoef_three_window_seq hM523 hρ hδ
  have hwr : Tendsto (fun n => vertexWidth (δs n) / δs n) atTop (𝓝 sevenL) :=
    vertexWidth_lim.comp hδ
  have herr : Tendsto (fun n => C * ‖v‖ ^ 4 * (vertexWidth (δs n)) ^ 3 / 6 / (δs n) ^ 2)
      atTop (𝓝 0) := by
    have hq3 : Tendsto (fun n => (vertexWidth (δs n) / δs n) ^ 3) atTop (𝓝 (sevenL ^ 3)) :=
      hwr.pow 3
    have hprod : Tendsto (fun n => (C * ‖v‖ ^ 4 / 6) *
        ((vertexWidth (δs n) / δs n) ^ 3) * δs n)
        atTop (𝓝 ((C * ‖v‖ ^ 4 / 6) * sevenL ^ 3 * 0)) :=
      (tendsto_const_nhds.mul hq3).mul hδ0
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [hδpos] with n hpos
    field_simp [hpos.ne']
  have hmain2 : Tendsto (fun n => firstVar (softExp (sevenThreshold + rs n * δs n))
      (vertexZ (δs n)) (cvel (vCurvePlus (δs n))) / (δs n) ^ 2 -
      (2 * (sevenCoef 2 (sevenThreshold + rs n * δs n) (codeM + δs n) / δs n) *
          (vertexWidth (δs n) / δs n) -
        3 * sevenCoef 3 (sevenThreshold + rs n * δs n) (codeM + δs n) *
          (vertexWidth (δs n) / δs n) ^ 2)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ herr
    filter_upwards [hmain, hδpos] with n hn hpos
    rw [Real.norm_eq_abs]
    have hrew : firstVar (softExp (sevenThreshold + rs n * δs n)) (vertexZ (δs n))
          (cvel (vCurvePlus (δs n))) / (δs n) ^ 2 -
        (2 * (sevenCoef 2 (sevenThreshold + rs n * δs n) (codeM + δs n) / δs n) *
            (vertexWidth (δs n) / δs n) -
          3 * sevenCoef 3 (sevenThreshold + rs n * δs n) (codeM + δs n) *
            (vertexWidth (δs n) / δs n) ^ 2) =
        (firstVar (softExp (sevenThreshold + rs n * δs n)) (vertexZ (δs n))
          (cvel (vCurvePlus (δs n))) - (2 * sevenCoef 2 (sevenThreshold + rs n * δs n)
            (codeM + δs n) * vertexWidth (δs n) -
          3 * sevenCoef 3 (sevenThreshold + rs n * δs n) (codeM + δs n) *
            (vertexWidth (δs n)) ^ 2)) / (δs n) ^ 2 := by
      field_simp [hpos.ne']
    rw [hrew, abs_div, abs_of_pos (pow_pos hpos 2)]
    exact div_le_div_of_nonneg_right hn (pow_nonneg hpos.le 2)
  have hlim_main : Tendsto (fun n => 2 * (sevenCoef 2 (sevenThreshold + rs n * δs n)
        (codeM + δs n) / δs n) * (vertexWidth (δs n) / δs n) -
      3 * sevenCoef 3 (sevenThreshold + rs n * δs n) (codeM + δs n) *
        (vertexWidth (δs n) / δs n) ^ 2) atTop
      (𝓝 (sevenL * (2 * (sevenK + ρ * sevenAs) -
        3 * sevenL * sevenCoef 3 sevenThreshold codeM))) := by
    have h1 : Tendsto (fun n => 2 * (sevenCoef 2 (sevenThreshold + rs n * δs n)
          (codeM + δs n) / δs n) * (vertexWidth (δs n) / δs n)) atTop
        (𝓝 (2 * (sevenK + ρ * sevenAs) * sevenL)) :=
      (hc2.const_mul 2).mul hwr
    have h2 : Tendsto (fun n => 3 * sevenCoef 3 (sevenThreshold + rs n * δs n)
          (codeM + δs n) * (vertexWidth (δs n) / δs n) ^ 2) atTop
        (𝓝 (3 * sevenCoef 3 sevenThreshold codeM * sevenL ^ 2)) :=
      (hc3.const_mul 3).mul (hwr.pow 2)
    have hsub := h1.sub h2
    have htarget : sevenL * (2 * (sevenK + ρ * sevenAs) -
        3 * sevenL * sevenCoef 3 sevenThreshold codeM) =
        2 * (sevenK + ρ * sevenAs) * sevenL -
          3 * sevenCoef 3 sevenThreshold codeM * sevenL ^ 2 := by ring
    rw [htarget]
    exact hsub
  have hsum := hmain2.add hlim_main
  simpa [sub_add_cancel] using hsum


/-- Uniform strict negativity of the first variation along the plus vertex curve
on the critical window, from the scaled limit being negative at the right endpoint. -/
theorem firstVar_vertex_plus_window (hM523 : M523) {ρL ρU : ℝ}
    (hU2 : 2 * (sevenK + ρU * sevenAs) <
      3 * sevenL * sevenCoef 3 sevenThreshold codeM) :
    ∃ δ0 > 0, ∀ δ, 0 < δ → δ < δ0 → ∀ ρ ∈ Set.Icc ρL ρU,
      firstVar (softExp (sevenThreshold + ρ * δ)) (vertexZ δ)
        (cvel (vCurvePlus δ)) < 0 := by
  by_contra hcon
  have hfreq : ∀ n : ℕ, ∃ δ : ℝ, 0 < δ ∧ δ < 1 / (n + 1 : ℝ) ∧
      ∃ ρ ∈ Set.Icc ρL ρU,
        0 ≤ firstVar (softExp (sevenThreshold + ρ * δ)) (vertexZ δ)
          (cvel (vCurvePlus δ)) := by
    intro n
    have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    by_contra h
    push_neg at h
    apply hcon
    refine ⟨1 / (n + 1 : ℝ), hpos, fun δ hδ hlt ρ hρ => ?_⟩
    exact h δ hδ hlt ρ hρ
  choose δs hδpos hδsmall ρs hρmem hnonneg using hfreq
  have hδtend : Tendsto δs atTop (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · refine squeeze_zero' (g := fun n : ℕ => (1 : ℝ) / (n + 1 : ℝ))
        (Eventually.of_forall fun n => (hδpos n).le) ?_ ?_
      · filter_upwards with n using (hδsmall n).le
      · have : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0) := by
          simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        exact this
    · filter_upwards with n using hδpos n
  obtain ⟨ρ, hρI, ψ, hψ, hρlim0⟩ := isCompact_Icc.tendsto_subseq hρmem
  have hρlim : Tendsto (fun n => ρs (ψ n)) atTop (𝓝 ρ) := hρlim0
  have hδlim : Tendsto (fun n => δs (ψ n)) atTop (𝓝[>] (0 : ℝ)) :=
    hδtend.comp hψ.tendsto_atTop
  have hseq := firstVar_plus_scaled_seq (hM523 := hM523) (ρ := ρ)
    (rs := fun n => ρs (ψ n)) (δs := fun n => δs (ψ n)) hρlim hδlim
  have hAs := sevenAs_pos hM523
  have hlimneg : sevenL * (2 * (sevenK + ρ * sevenAs) -
      3 * sevenL * sevenCoef 3 sevenThreshold codeM) < 0 := by
    have hLpos : 0 < sevenL := sevenL_pos
    have hρle : ρ ≤ ρU := hρI.2
    have hle : sevenK + ρ * sevenAs ≤ sevenK + ρU * sevenAs := by
      have := mul_le_mul_of_nonneg_right hρle hAs.le
      linarith
    have hlt : 2 * (sevenK + ρ * sevenAs) <
        3 * sevenL * sevenCoef 3 sevenThreshold codeM := by linarith
    have := mul_neg_of_pos_of_neg hLpos (show
      2 * (sevenK + ρ * sevenAs) -
        3 * sevenL * sevenCoef 3 sevenThreshold codeM < 0 by linarith)
    linarith
  have hev := hseq.eventually (isOpen_Iio.mem_nhds hlimneg)
  obtain ⟨n, hn⟩ := hev.exists
  have hδnpos : 0 < δs (ψ n) := hδpos (ψ n)
  have hnn : 0 ≤ firstVar (softExp (sevenThreshold + ρs (ψ n) * δs (ψ n)))
      (vertexZ (δs (ψ n))) (cvel (vCurvePlus (δs (ψ n)))) / (δs (ψ n)) ^ 2 :=
    div_nonneg (hnonneg (ψ n)) (sq_nonneg _)
  exact not_lt_of_ge hnn hn

end Sphere.Proofs.M528Work.M6
