import SphereWork.M528.M522.Uniform
import SphereWork.M528.M1UniformTaylor
import SphereWork.M528.M2CriticalWindow
import SphereWork.M528.M527.VertexCap
import SphereWork.M528.M527.Triangle
import SphereWork.M528.M527.LowerSlopes
import SphereWork.M528.M526.Center
import SphereWork.M528.M526.Assembly
import SphereWork.M528.M526.Cap
import SphereWork.M528.M526.Comparison

noncomputable section
set_option maxHeartbeats 1600000
open scoped Topology BigOperators RealInnerProductSpace
namespace Sphere.Proofs.M528Work

open Sphere Sphere.Tasks Sphere.Proofs.M526Work Filter

/-- A differentiability statement at `(s0,m0)` gives the linear coefficient
limit along arbitrary sequences `s0 + r_n δ_n, m0 + δ_n`. -/
lemma fderiv_window_seq {F : P2 → ℝ} {s0 m0 : ℝ} {D : P2 →L[ℝ] ℝ}
    (hF : HasFDerivAt F D (s0, m0)) {ρ : ℝ} {rs δs : ℕ → ℝ}
    (hρ : Tendsto rs atTop (𝓝 ρ)) (hδ : Tendsto δs atTop (𝓝[>] (0 : ℝ))) :
    Tendsto (fun n => (F (s0 + rs n * δs n, m0 + δs n) - F (s0, m0)) / δs n)
      atTop (𝓝 (D (ρ, (1 : ℝ)))) := by
  let q : ℕ → P2 := fun n => (s0 + rs n * δs n, m0 + δs n)
  have hδ0 : Tendsto δs atTop (𝓝 (0 : ℝ)) := hδ.mono_right nhdsWithin_le_nhds
  have hδpos : ∀ᶠ n in atTop, 0 < δs n := hδ.eventually self_mem_nhdsWithin
  have hq : Tendsto q atTop (𝓝 (s0, m0)) := by
    have h1 : Tendsto (fun n => s0 + rs n * δs n) atTop (𝓝 (s0 + ρ * 0)) := by
      exact tendsto_const_nhds.add (hρ.mul hδ0)
    have h2 : Tendsto (fun n => m0 + δs n) atTop (𝓝 (m0 + 0)) :=
      tendsto_const_nhds.add hδ0
    simpa only [q, nhds_prod_eq, mul_zero, add_zero] using h1.prodMk h2
  have hlit := hF.isLittleO.comp_tendsto hq
  -- boundedness of rs
  have hrb : ∀ᶠ n in atTop, |rs n| ≤ |ρ| + 1 := by
    have hball : ∀ᶠ n in atTop, |rs n - ρ| < 1 := by
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hρ) 1 zero_lt_one
      filter_upwards [eventually_ge_atTop N] with n hn
      have := hN n hn
      simpa [Real.dist_eq] using this
    filter_upwards [hball] with n hn
    have := abs_le.mp (le_of_lt hn)
    rw [abs_le]
    constructor <;> linarith [abs_nonneg ρ, neg_abs_le ρ, le_abs_self ρ]
  -- remainder divided by δs tends to zero
  have hrem : Tendsto (fun n => (F (q n) - F (s0, m0) - D (q n - (s0, m0))) / δs n)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
    intro ε hε
    let K : ℝ := |ρ| + 3
    have hK : 0 < K := by dsimp [K]; positivity
    have hbound := hlit.bound (show (0 : ℝ) < ε / (2 * K) from div_pos hε (by positivity))
    have hev : ∀ᶠ n in atTop,
        dist ‖(F (q n) - F (s0, m0) - D (q n - (s0, m0))) / δs n‖ 0 < ε := by
      filter_upwards [hbound, hδpos, hrb] with n hn hδn hrn
      have hqdiff : ‖q n - (s0, m0)‖ ≤ K * δs n := by
        have hqeq : q n - (s0, m0) = (rs n * δs n, δs n) := by
          dsimp [q]; ext <;> simp
        rw [hqeq, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos hδn, abs_mul, abs_of_pos hδn]
        refine max_le ?_ ?_
        · calc |rs n| * δs n ≤ (|ρ| + 1) * δs n :=
                mul_le_mul_of_nonneg_right hrn hδn.le
            _ ≤ K * δs n := by
                gcongr
                dsimp [K]; linarith [abs_nonneg ρ]
        · dsimp [K]; nlinarith [abs_nonneg ρ, hδn]
      have hnorm : ‖F (q n) - F (s0, m0) - D (q n - (s0, m0))‖ ≤
          (ε / (2 * K)) * ‖q n - (s0, m0)‖ := by
        simpa [Real.norm_eq_abs] using hn
      have hdiv : ‖F (q n) - F (s0, m0) - D (q n - (s0, m0))‖ ≤
          (ε / (2 * K)) * (K * δs n) :=
        hnorm.trans (mul_le_mul_of_nonneg_left hqdiff (by positivity))
      have hle : ‖(F (q n) - F (s0, m0) - D (q n - (s0, m0))) / δs n‖ ≤ ε / 2 := by
        rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hδn]
        calc ‖F (q n) - F (s0, m0) - D (q n - (s0, m0))‖ / δs n
            ≤ ((ε / (2 * K)) * (K * δs n)) / δs n :=
              div_le_div_of_nonneg_right hdiv hδn.le
          _ = ε / 2 := by field_simp [hK.ne', hδn.ne']
      have hd : dist ‖(F (q n) - F (s0, m0) - D (q n - (s0, m0))) / δs n‖ 0 =
          ‖(F (q n) - F (s0, m0) - D (q n - (s0, m0))) / δs n‖ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
      rw [hd]
      linarith
    exact eventually_atTop.mp hev
  -- linear term divided by δs tends to D (ρ,1)
  have hlin : Tendsto (fun n => D (q n - (s0, m0)) / δs n) atTop
      (𝓝 (D (ρ, (1 : ℝ)))) := by
    have hpair : Tendsto (fun n => (rs n, (1 : ℝ))) atTop (𝓝 (ρ, (1 : ℝ))) := by
      simpa only [nhds_prod_eq] using hρ.prodMk tendsto_const_nhds
    have hlim : Tendsto (fun n => D (rs n, (1 : ℝ))) atTop (𝓝 (D (ρ, (1 : ℝ)))) :=
      D.continuous.continuousAt.tendsto.comp hpair
    refine hlim.congr' ?_
    filter_upwards [hδpos] with n hδn
    have hqeq : q n - (s0, m0) = δs n • (rs n, (1 : ℝ)) := by
      dsimp [q]; ext <;> simp [mul_comm]
    rw [hqeq, map_smul, smul_eq_mul]
    field_simp [hδn.ne']
  -- combine
  have hsum := hlin.add hrem
  have heq : ∀ᶠ n in atTop,
      (F (q n) - F (s0, m0)) / δs n =
        D (q n - (s0, m0)) / δs n +
          (F (q n) - F (s0, m0) - D (q n - (s0, m0))) / δs n := by
    filter_upwards [hδpos] with n hδn
    field_simp [hδn.ne']
    ring
  have hfinal := hsum.congr' (heq.mono fun n h => h.symm)
  simpa [q, add_sub_cancel_left] using hfinal

/-- Sequence form of the linear expansion of `sevenCoef 2` in the critical window. -/
lemma sevenCoef_two_window_seq (h523 : M523) {ρ : ℝ} {rs δs : ℕ → ℝ}
    (hρ : Tendsto rs atTop (𝓝 ρ)) (hδ : Tendsto δs atTop (𝓝[>] (0 : ℝ))) :
    Tendsto (fun n => sevenCoef 2 (sevenThreshold + rs n * δs n) (codeM + δs n) / δs n)
      atTop (𝓝 (sevenK + ρ * sevenAs)) := by
  let F : P2 → ℝ := fun q => sevenCoef 2 q.1 q.2
  have hs : sevenThreshold ≠ 0 := sevenThreshold_ne_zero h523
  have hF : HasFDerivAt F (fderiv ℝ F (sevenThreshold, codeM)) (sevenThreshold, codeM) :=
    sevenCoef_joint_hasFDerivAt 2 hs
  have hseq := fderiv_window_seq (F := F) (s0 := sevenThreshold) (m0 := codeM) hF hρ hδ
  have hval : fderiv ℝ F (sevenThreshold, codeM) (ρ, (1 : ℝ)) = sevenK + ρ * sevenAs := by
    rw [sevenCoef_two_joint_fderiv_apply hs ρ, sevenCoef_two_fderiv_fst hs,
      sevenCoef_two_fderiv_snd hs]
    dsimp [sevenK, sevenAs]
    ring
  rw [hval] at hseq
  have hF0 : F (sevenThreshold, codeM) = 0 := sevenCoef_two_threshold_zero h523
  refine hseq.congr' ?_
  filter_upwards with n
  change (sevenCoef 2 (sevenThreshold + rs n * δs n) (codeM + δs n) -
      sevenCoef 2 sevenThreshold codeM) / δs n =
    sevenCoef 2 (sevenThreshold + rs n * δs n) (codeM + δs n) / δs n
  rw [sevenCoef_two_threshold_zero h523, sub_zero]

/-- Sequence form of continuity of `sevenCoef 3` in the critical window. -/
lemma sevenCoef_three_window_seq (h523 : M523) {ρ : ℝ} {rs δs : ℕ → ℝ}
    (hρ : Tendsto rs atTop (𝓝 ρ)) (hδ : Tendsto δs atTop (𝓝[>] (0 : ℝ))) :
    Tendsto (fun n => sevenCoef 3 (sevenThreshold + rs n * δs n) (codeM + δs n))
      atTop (𝓝 (sevenCoef 3 sevenThreshold codeM)) := by
  have hs : sevenThreshold ≠ 0 := sevenThreshold_ne_zero h523
  have hδ0 : Tendsto δs atTop (𝓝 (0 : ℝ)) := hδ.mono_right nhdsWithin_le_nhds
  have hq : Tendsto (fun n => (sevenThreshold + rs n * δs n, codeM + δs n)) atTop
      (𝓝 (sevenThreshold, codeM)) := by
    have h1 : Tendsto (fun n => sevenThreshold + rs n * δs n) atTop
        (𝓝 (sevenThreshold + ρ * 0)) := tendsto_const_nhds.add (hρ.mul hδ0)
    have h2 : Tendsto (fun n => codeM + δs n) atTop (𝓝 (codeM + 0)) :=
      tendsto_const_nhds.add hδ0
    simpa only [nhds_prod_eq, mul_zero, add_zero] using h1.prodMk h2
  have hcont : ContinuousAt (fun q : P2 => sevenCoef 3 q.1 q.2) (sevenThreshold, codeM) :=
    (sevenCoef_joint_analytic 3 hs).continuousAt
  have h := hcont.tendsto.comp hq
  simpa [Function.comp_def] using h

lemma gapSquare_smul' (δ : ℝ) (x : Vec 3) :
    gapSquare (δ • x) = δ ^ 2 * gapSquare x := by
  unfold gapSquare
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

lemma gapProduct_smul (δ : ℝ) (x : Vec 3) :
    gapProduct (δ • x) = δ ^ 3 * gapProduct x := by
  simp only [gapProduct, Pi.smul_apply, smul_eq_mul, Fin.prod_univ_succ]
  ring

lemma continuous_gapSquare : Continuous (gapSquare : Vec 3 → ℝ) := by
  unfold gapSquare
  fun_prop

lemma continuous_gapProduct : Continuous (gapProduct : Vec 3 → ℝ) := by
  unfold gapProduct
  fun_prop

/-- Uniform fourth-order expansion, divided by `δ^3`, along a sequence with
`z = δ • x`. -/
lemma energy_expansion_seq (h523 : M523) {ρ : ℝ} {rs δs : ℕ → ℝ} {xs : ℕ → Vec 3} {x : Vec 3}
    (hρ : Tendsto rs atTop (𝓝 ρ)) (hδ : Tendsto δs atTop (𝓝[>] (0 : ℝ)))
    (hx : Tendsto xs atTop (𝓝 x)) (hsum : ∀ n, (∑ i, xs n i) = 0) :
    Tendsto (fun n =>
      (Energy (dot (softExp (sevenThreshold + rs n * δs n)))
          (gapPoints (codeM + δs n) (δs n • xs n)) -
        Energy (dot (softExp (sevenThreshold + rs n * δs n))) (center (codeM + δs n)))
        / (δs n) ^ 3)
      atTop (𝓝 ((sevenK + ρ * sevenAs) / 6 * gapSquare x +
        (sevenCoef 3 sevenThreshold codeM) / 2 * gapProduct x)) := by
  have hs : sevenThreshold ≠ 0 := sevenThreshold_ne_zero h523
  obtain ⟨r, C4, hr, hC4, hTaylor⟩ := trueEnergyTaylor_joint hs
  have hδ0 : Tendsto δs atTop (𝓝 (0 : ℝ)) := hδ.mono_right nhdsWithin_le_nhds
  have hδpos : ∀ᶠ n in atTop, 0 < δs n := hδ.eventually self_mem_nhdsWithin
  obtain ⟨K0, hK0⟩ := Metric.isBounded_iff_subset_closedBall (0 : Vec 3) |>.mp
    (Metric.isBounded_range_of_tendsto xs hx)
  have hxsbdd : ∀ n, ‖xs n‖ ≤ K0 := fun n => by
    have hmem : xs n ∈ Set.range xs := ⟨n, rfl⟩
    have h := hK0 hmem
    simpa [Metric.mem_closedBall, dist_eq_norm] using h
  let K : ℝ := max K0 0
  have hKnn : 0 ≤ K := le_max_right _ _
  have hxK : ∀ n, ‖xs n‖ ≤ K := fun n => (hxsbdd n).trans (le_max_left _ _)
  -- eventually Taylor hypotheses hold
  have hsr : ∀ᶠ n in atTop, |(sevenThreshold + rs n * δs n) - sevenThreshold| < r := by
    have hlim : Tendsto (fun n => (sevenThreshold + rs n * δs n) - sevenThreshold)
        atTop (𝓝 0) := by
      have := (hρ.mul hδ0)
      simpa [add_sub_cancel_left, mul_zero] using this
    have hball := hlim.eventually (Metric.ball_mem_nhds (0 : ℝ) hr)
    filter_upwards [hball] with n hn
    simpa [Real.dist_eq] using hn
  have hsm : ∀ᶠ n in atTop, |(codeM + δs n) - codeM| < r := by
    have hlim : Tendsto (fun n => (codeM + δs n) - codeM) atTop (𝓝 0) := by
      simpa using hδ0
    have hball := hlim.eventually (Metric.ball_mem_nhds (0 : ℝ) hr)
    filter_upwards [hball] with n hn
    simpa [Real.dist_eq] using hn
  have hsz : ∀ᶠ n in atTop, ‖δs n • xs n‖ < r := by
    have hlim : Tendsto (fun n => ‖δs n • xs n‖) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => |δs n| * K) atTop (𝓝 0) := by
        have := (continuous_abs.tendsto 0).comp hδ0
        simpa using this.mul_const K
      refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ h1
      filter_upwards with n
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hxK n) (abs_nonneg _)
    exact hlim.eventually (Iio_mem_nhds hr)
  have hspos : ∀ᶠ n in atTop, 0 < codeM + δs n := by
    have := hδ0
    have hlim : Tendsto (fun n => codeM + δs n) atTop (𝓝 (codeM + 0)) :=
      tendsto_const_nhds.add hδ0
    have hev := hlim.eventually (Ioi_mem_nhds (by simpa using codeM_pos))
    simpa using hev
  have hsmall : ∀ᶠ n in atTop, codeM + δs n < 1 / 4 := by
    have hlim : Tendsto (fun n => codeM + δs n) atTop (𝓝 (codeM + 0)) :=
      tendsto_const_nhds.add hδ0
    have hq : codeM < 1 / 4 := codeM_quarter
    have hev := hlim.eventually (Iio_mem_nhds (by simpa using hq))
    simpa using hev
  -- define the sequence of Taylor errors
  let An : ℕ → ℝ := fun n => sevenCoef 2 (sevenThreshold + rs n * δs n) (codeM + δs n)
  let Bn : ℕ → ℝ := fun n => sevenCoef 3 (sevenThreshold + rs n * δs n) (codeM + δs n)
  let zn : ℕ → Vec 3 := fun n => δs n • xs n
  have hsmallall : ∀ᶠ n in atTop,
      |(sevenThreshold + rs n * δs n) - sevenThreshold| < r ∧
      |(codeM + δs n) - codeM| < r ∧ ‖zn n‖ < r ∧
      0 < codeM + δs n ∧ codeM + δs n < 1 / 4 ∧ 0 < δs n := by
    filter_upwards [hsr, hsm, hsz, hspos, hsmall, hδpos] with n h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  have hsumz : ∀ n, (∑ i, zn n i) = 0 := by
    intro n
    simp only [zn, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hsum n, mul_zero]
  -- remainder tends to zero after division by δ^3
  have hrem : Tendsto (fun n =>
      (Energy (dot (softExp (sevenThreshold + rs n * δs n))) (gapPoints (codeM + δs n) (zn n)) -
        Energy (dot (softExp (sevenThreshold + rs n * δs n))) (center (codeM + δs n)) -
        An n / 6 * gapSquare (zn n) - Bn n / 2 * gapProduct (zn n)) / (δs n) ^ 3)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
    intro ε hε
    have habs : ∀ᶠ n in atTop,
        |Energy (dot (softExp (sevenThreshold + rs n * δs n))) (gapPoints (codeM + δs n) (zn n)) -
          Energy (dot (softExp (sevenThreshold + rs n * δs n))) (center (codeM + δs n)) -
          An n / 6 * gapSquare (zn n) - Bn n / 2 * gapProduct (zn n)|
          ≤ C4 * ‖zn n‖ ^ 4 / 24 := by
      filter_upwards [hsmallall] with n h
      exact hTaylor _ _ (zn n) h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 (hsumz n)
    have hlim : Tendsto (fun n => C4 * K ^ 4 * δs n / 24) atTop (𝓝 0) := by
      have h := hδ0.const_mul (C4 * K ^ 4 / 24)
      have hfun : (fun n => C4 * K ^ 4 * δs n / 24) =
          fun n => (C4 * K ^ 4 / 24) * δs n := by funext n; ring
      rw [hfun]
      simpa using h
    have hsmallε : ∀ᶠ n in atTop, C4 * K ^ 4 * δs n / 24 < ε :=
      hlim.eventually (Iio_mem_nhds hε)
    have hev : ∀ᶠ n in atTop,
        dist ‖(Energy (dot (softExp (sevenThreshold + rs n * δs n))) (gapPoints (codeM + δs n) (zn n)) -
          Energy (dot (softExp (sevenThreshold + rs n * δs n))) (center (codeM + δs n)) -
          An n / 6 * gapSquare (zn n) - Bn n / 2 * gapProduct (zn n)) / (δs n) ^ 3‖ 0 < ε := by
      filter_upwards [habs, hδpos, hsmallall, hsmallε] with n hb hδn hsmalln hbε
      have hrembound : ‖Energy (dot (softExp (sevenThreshold + rs n * δs n))) (gapPoints (codeM + δs n) (zn n)) -
          Energy (dot (softExp (sevenThreshold + rs n * δs n))) (center (codeM + δs n)) -
          An n / 6 * gapSquare (zn n) - Bn n / 2 * gapProduct (zn n)‖ ≤
          C4 * (K ^ 4) * δs n ^ 4 / 24 := by
        have h1 := hb
        rw [Real.norm_eq_abs]
        refine h1.trans ?_
        have hznorm : ‖zn n‖ ≤ K * δs n := by
          have htmp : ‖zn n‖ ≤ ‖xs n‖ * δs n := by
            simp only [zn, norm_smul, Real.norm_eq_abs, abs_of_pos hδn]
            exact le_of_eq (mul_comm _ _)
          exact htmp.trans (mul_le_mul_of_nonneg_right (hxK n) hδn.le)
        have hp4 : ‖zn n‖ ^ 4 ≤ (K * δs n) ^ 4 :=
          pow_le_pow_left₀ (norm_nonneg _) hznorm 4
        have hC4nn : 0 ≤ C4 := hC4
        calc C4 * ‖zn n‖ ^ 4 / 24 ≤ C4 * (K * δs n) ^ 4 / 24 := by
              gcongr
          _ = C4 * K ^ 4 * δs n ^ 4 / 24 := by ring
      have hδpow : 0 < (δs n) ^ 3 := pow_pos hδn 3
      have hdivle : ‖(Energy (dot (softExp (sevenThreshold + rs n * δs n))) (gapPoints (codeM + δs n) (zn n)) -
          Energy (dot (softExp (sevenThreshold + rs n * δs n))) (center (codeM + δs n)) -
          An n / 6 * gapSquare (zn n) - Bn n / 2 * gapProduct (zn n)) / (δs n) ^ 3‖
          ≤ C4 * K ^ 4 * δs n / 24 := by
        simp only [norm_div, Real.norm_eq_abs, abs_of_pos hδpow]
        calc _ ≤ (C4 * K ^ 4 * δs n ^ 4 / 24) / (δs n) ^ 3 :=
              div_le_div_of_nonneg_right hrembound hδpow.le
          _ = C4 * K ^ 4 * δs n / 24 := by
              field_simp [hδn.ne']
      have hd : dist ‖(Energy (dot (softExp (sevenThreshold + rs n * δs n))) (gapPoints (codeM + δs n) (zn n)) -
          Energy (dot (softExp (sevenThreshold + rs n * δs n))) (center (codeM + δs n)) -
          An n / 6 * gapSquare (zn n) - Bn n / 2 * gapProduct (zn n)) / (δs n) ^ 3‖ 0 =
          ‖(Energy (dot (softExp (sevenThreshold + rs n * δs n))) (gapPoints (codeM + δs n) (zn n)) -
          Energy (dot (softExp (sevenThreshold + rs n * δs n))) (center (codeM + δs n)) -
          An n / 6 * gapSquare (zn n) - Bn n / 2 * gapProduct (zn n)) / (δs n) ^ 3‖ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
      rw [hd]
      exact lt_of_le_of_lt hdivle hbε
    exact eventually_atTop.mp hev
  -- main term limit
  have hA := sevenCoef_two_window_seq h523 hρ hδ
  have hB := sevenCoef_three_window_seq h523 hρ hδ
  have hQ := (continuous_gapSquare.tendsto x).comp hx
  have hP := (continuous_gapProduct.tendsto x).comp hx
  have hmain : Tendsto (fun n => An n / (δs n) / 6 * gapSquare (xs n) +
        Bn n / 2 * gapProduct (xs n))
      atTop (𝓝 ((sevenK + ρ * sevenAs) / 6 * gapSquare x +
        sevenCoef 3 sevenThreshold codeM / 2 * gapProduct x)) := by
    have h1 : Tendsto (fun n => An n / (δs n) / 6 * gapSquare (xs n)) atTop
        (𝓝 ((sevenK + ρ * sevenAs) / 6 * gapSquare x)) := by
      have := (hA.div_const 6).mul hQ
      simpa [An] using this
    have h2 : Tendsto (fun n => Bn n / 2 * gapProduct (xs n)) atTop
        (𝓝 (sevenCoef 3 sevenThreshold codeM / 2 * gapProduct x)) := by
      have := (hB.div_const 2).mul hP
      simpa [Bn] using this
    exact h1.add h2
  -- identify the original quotient with main term + remainder
  have hcomb := hmain.add hrem
  have heq : ∀ᶠ n in atTop,
      (An n / (δs n) / 6 * gapSquare (xs n) + Bn n / 2 * gapProduct (xs n)) +
        (Energy (dot (softExp (sevenThreshold + rs n * δs n)))
            (gapPoints (codeM + δs n) (zn n)) -
          Energy (dot (softExp (sevenThreshold + rs n * δs n))) (center (codeM + δs n)) -
          An n / 6 * gapSquare (zn n) - Bn n / 2 * gapProduct (zn n)) / (δs n) ^ 3 =
      (Energy (dot (softExp (sevenThreshold + rs n * δs n)))
          (gapPoints (codeM + δs n) (δs n • xs n)) -
        Energy (dot (softExp (sevenThreshold + rs n * δs n))) (center (codeM + δs n)))
        / (δs n) ^ 3 := by
    filter_upwards [hsmallall] with n hsmalln
    have hδn : δs n ≠ 0 := hsmalln.2.2.2.2.2.ne'
    simp only [An, Bn, zn]
    field_simp [hδn]
    rw [gapSquare_smul', gapProduct_smul]
    ring
  have hfinal := hcomb.congr' heq
  simpa only [add_zero] using hfinal

lemma vertexGaps_coord (δ : ℝ) (i : Fin 3) :
    M527Work.vertexGaps δ i =
      if i = 0 then -2 * M527Work.vertexWidth δ else M527Work.vertexWidth δ := by
  fin_cases i <;> simp [M527Work.vertexGaps, M527Work.facetPoint] <;> ring

lemma inv_vertexGaps_tendsto :
    Tendsto (fun δ : ℝ => δ⁻¹ • M527Work.vertexGaps δ) (𝓝[>] (0 : ℝ))
      (𝓝 (M527Work.idealVertex sevenL 0)) := by
  rw [tendsto_pi_nhds]
  intro i
  have hv := M527Work.vertexWidth_lim
  have heq : (fun δ : ℝ => (δ⁻¹ • M527Work.vertexGaps δ) i) =ᶠ[𝓝[>] (0 : ℝ)]
      fun δ => (if i = 0 then (-2 : ℝ) else 1) * (M527Work.vertexWidth δ / δ) := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδpos : 0 < δ := hδ
    rw [Pi.smul_apply, smul_eq_mul, vertexGaps_coord]
    fin_cases i <;> simp
    all_goals field_simp [hδpos.ne']
  have hlim : Tendsto (fun δ : ℝ => (if i = 0 then (-2 : ℝ) else 1) *
      (M527Work.vertexWidth δ / δ)) (𝓝[>] (0 : ℝ))
      (𝓝 ((if i = 0 then (-2 : ℝ) else 1) * sevenL)) :=
    hv.const_mul _
  have hcomp := hlim.congr' (heq.mono fun δ h => h.symm)
  convert hcomp using 1
  fin_cases i <;> simp [M527Work.idealVertex]

lemma vertex_gap_energy_seq (h523 : M523) {ρ : ℝ} {rs δs : ℕ → ℝ}
    (hρ : Tendsto rs atTop (𝓝 ρ)) (hδ : Tendsto δs atTop (𝓝[>] (0 : ℝ))) :
    Tendsto (fun n =>
      (Energy (dot (softExp (sevenThreshold + rs n * δs n)))
          (gapPoints (codeM + δs n) (M527Work.vertexGaps (δs n))) -
        Energy (dot (softExp (sevenThreshold + rs n * δs n))) (center (codeM + δs n)))
        / (δs n) ^ 3)
      atTop (𝓝 ((sevenK + ρ * sevenAs) / 6 * gapSquare (M527Work.idealVertex sevenL 0) +
        (sevenCoef 3 sevenThreshold codeM) / 2 * gapProduct (M527Work.idealVertex sevenL 0))) := by
  let xs : ℕ → Vec 3 := fun n => (δs n)⁻¹ • M527Work.vertexGaps (δs n)
  have hx : Tendsto xs atTop (𝓝 (M527Work.idealVertex sevenL 0)) :=
    inv_vertexGaps_tendsto.comp hδ
  have hsum : ∀ n, (∑ i, xs n i) = 0 := by
    intro n
    simp only [xs, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    have hz : (∑ i, M527Work.vertexGaps (δs n) i) = 0 := by
      simpa [M527Work.vertexGaps] using
        M527Work.facetPoint_sum (M527Work.vertexWidth (δs n)) (M527Work.vertexWidth (δs n))
    rw [hz]
    ring
  have hmain := energy_expansion_seq h523 hρ hδ hx hsum
  refine hmain.congr' ?_
  filter_upwards [hδ.eventually self_mem_nhdsWithin] with n hδn
  have he : δs n • xs n = M527Work.vertexGaps (δs n) := by
    simp only [xs, smul_smul, mul_inv_cancel₀ hδn.ne', one_smul]
  simp only [he]

lemma eq_idealVertex_of_coord {L : ℝ} {x : Vec 3} (hsum : (∑ i, x i) = 0)
    (hcap : ∀ i, x i ≤ L) {i : Fin 3} (hi : x i = -2 * L) :
    x = M527Work.idealVertex L i := by
  funext j
  have hs : x 0 + x 1 + x 2 = 0 := by simpa [Fin.sum_univ_three] using hsum
  have hc0 := hcap 0
  have hc1 := hcap 1
  have hc2 := hcap 2
  fin_cases i <;> fin_cases j <;>
    simp_all [M527Work.idealVertex] <;> linarith [hcap 0, hcap 1, hcap 2]

/-- A point of the closed triangle whose value is no larger than both `0` and
the vertex `idealVertex L 0` is a minimizer, hence by M525 is `0` or a vertex. -/
lemma m525_min_of_two (h525 : M525) {L K B : ℝ} (hL : 0 < L) (hB : 0 < B)
    {x : Vec 3} (hsum : (∑ i, x i) = 0) (hcap : ∀ i, x i ≤ L)
    (h0 : K / 6 * gapSquare x + B / 2 * gapProduct x ≤ 0)
    (hv : K / 6 * gapSquare x + B / 2 * gapProduct x ≤
      K / 6 * gapSquare (M527Work.idealVertex L 0) +
        B / 2 * gapProduct (M527Work.idealVertex L 0)) :
    x = 0 ∨ ∃ i : Fin 3, x = M527Work.idealVertex L i := by
  let F : Vec 3 → ℝ := fun y => K / 6 * gapSquare y + B / 2 * gapProduct y
  have hF0 : F 0 = 0 := by simp [F, gapSquare, gapProduct]
  have hvert_sum : (∑ i, M527Work.idealVertex L 0 i) = 0 := by
    simp [M527Work.idealVertex, Fin.sum_univ_three]; ring
  have hvert_cap : ∀ i, M527Work.idealVertex L 0 i ≤ L := by
    intro i; fin_cases i <;> simp [M527Work.idealVertex] <;> linarith
  have hz0cap : ∀ i, (0 : Vec 3) i ≤ L := by intro i; simp [le_of_lt hL]
  rcases le_total (L * B) K with hLK | hKL
  · have hmin0 : ∀ y : Vec 3, (∑ i, y i) = 0 → (∀ i, y i ≤ L) → F 0 ≤ F y := by
      have hcond := (h525 L K B 0 hL hB (by simp) hz0cap).mpr (Or.inl ⟨rfl, hLK⟩)
      simpa [F, gapSquare, gapProduct] using hcond
    have hFx_le : F x ≤ F 0 := by
      rw [hF0]
      exact h0
    have hle : F 0 ≤ F x := hmin0 x hsum hcap
    have heq : F x = F 0 := le_antisymm hFx_le hle
    have hminx : ∀ y : Vec 3, (∑ i, y i) = 0 → (∀ i, y i ≤ L) → F x ≤ F y := by
      intro y hy hyc
      rw [heq]
      exact hmin0 y hy hyc
    have hcond := (h525 L K B x hL hB hsum hcap).mp (by simpa [F, gapSquare, gapProduct] using hminx)
    rcases hcond with ⟨hx0, -⟩ | ⟨-, i, hi⟩
    · exact Or.inl hx0
    · exact Or.inr ⟨i, eq_idealVertex_of_coord hsum hcap hi⟩
  · have hminv : ∀ y : Vec 3, (∑ i, y i) = 0 → (∀ i, y i ≤ L) →
        F (M527Work.idealVertex L 0) ≤ F y := by
      have hcond := (h525 L K B (M527Work.idealVertex L 0) hL hB hvert_sum hvert_cap).mpr
        (Or.inr ⟨hKL, ⟨0, by simp [M527Work.idealVertex]⟩⟩)
      simpa [F, gapSquare, gapProduct] using hcond
    have hFx_le : F x ≤ F (M527Work.idealVertex L 0) := hv
    have hle : F (M527Work.idealVertex L 0) ≤ F x := hminv x hsum hcap
    have heq : F x = F (M527Work.idealVertex L 0) := le_antisymm hFx_le hle
    have hminx : ∀ y : Vec 3, (∑ i, y i) = 0 → (∀ i, y i ≤ L) → F x ≤ F y := by
      intro y hy hyc
      rw [heq]
      exact hminv y hy hyc
    have hcond := (h525 L K B x hL hB hsum hcap).mp (by simpa [F, gapSquare, gapProduct] using hminx)
    rcases hcond with ⟨hx0, -⟩ | ⟨-, i, hi⟩
    · exact Or.inl hx0
    · exact Or.inr ⟨i, eq_idealVertex_of_coord hsum hcap hi⟩

/-- On a compact critical window `s = sevenThreshold + ρ δ`, every cap-minimal
configuration is `C δ`-close in gap coordinates to the center (`z = 0`) or to
one of the three mirror vertices.  This is the uniform approximate
classification needed for the finite-penalty coexistence argument. -/
theorem uniform_capMin_near (hM518 : M518) (hM520 : M520) (hM521 : M521)
    (hM523 : M523) (hM524 : M524) (hM525 : M525)
    {rho1 rho2 : ℝ} (hrho : rho1 ≤ rho2) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∀ ρ ∈ Set.Icc rho1 rho2, ∀ X : Points 7,
        capMin (softExp (sevenThreshold + ρ * δ)) (codeM + δ) X →
          ∃ z : Vec 3, (∑ i, z i) = 0 ∧ ‖z‖ ≤ C * δ ∧
            shape X = shape (gapPoints (codeM + δ) z) ∧
            (‖δ⁻¹ • z‖ < ε ∨ ∃ i : Fin 3,
              ‖δ⁻¹ • z - M527Work.idealVertex sevenL i‖ < ε) := by
  have hs7pos : 0 < sevenThreshold := sevenThreshold_pos hM523
  have hs7ne : sevenThreshold ≠ 0 := hs7pos.ne'
  obtain ⟨C, hC, hloc⟩ := M522.uniform_capMin_localization hM518 hM520 hM521
    (sMin := sevenThreshold / 2) (sMax := 2 * sevenThreshold)
    (by positivity) (by linarith)
  refine ⟨C, hC, fun ε hε => ?_⟩
  let P : ℝ → Prop := fun δ => ∀ ρ ∈ Set.Icc rho1 rho2, ∀ X : Points 7,
    capMin (softExp (sevenThreshold + ρ * δ)) (codeM + δ) X →
      ∃ z : Vec 3, (∑ i, z i) = 0 ∧ ‖z‖ ≤ C * δ ∧
        shape X = shape (gapPoints (codeM + δ) z) ∧
        (‖δ⁻¹ • z‖ < ε ∨ ∃ i : Fin 3,
          ‖δ⁻¹ • z - M527Work.idealVertex sevenL i‖ < ε)
  change ∀ᶠ δ in 𝓝[>] (0 : ℝ), P δ
  by_contra hbad
  rw [Filter.not_eventually] at hbad
  obtain ⟨rT, C4, hrT, hC4, hTaylor⟩ := trueEnergyTaylor_joint hs7ne
  have hB0pos : 0 < sevenCoef 3 sevenThreshold codeM :=
    (threshold_coeff_margin hM523 hM524).2.1
  have hLpos : 0 < sevenL := M527Work.sevenL_pos
  let Mρ : ℝ := max |rho1| |rho2|
  have hMρnn : 0 ≤ Mρ := le_trans (abs_nonneg _) (le_max_left _ _)
  let Good : ℝ → Prop := fun δ =>
    0 < δ ∧ δ < 1 / 4 - codeM ∧
    (∀ ρ ∈ Set.Icc rho1 rho2,
      sevenThreshold + ρ * δ ∈ Set.Icc (sevenThreshold / 2) (2 * sevenThreshold)) ∧
    (∀ ρ ∈ Set.Icc rho1 rho2, |(sevenThreshold + ρ * δ) - sevenThreshold| < rT) ∧
    |(codeM + δ) - codeM| < rT ∧ C * δ < rT ∧
    (Configuration (gapPoints (codeM + δ) (M527Work.vertexGaps δ)) ∧
      MaxLe (gapPoints (codeM + δ) (M527Work.vertexGaps δ)) (codeM + δ)) ∧
    (∀ s ∈ Set.Icc (sevenThreshold / 2) (2 * sevenThreshold), ∀ X : Points 7,
      capMin (softExp s) (codeM + δ) X →
        ∃ z : Vec 3, (∑ i, z i) = 0 ∧ ‖z‖ ≤ C * δ ∧
          shape X = shape (gapPoints (codeM + δ) z))
  have hgood : ∀ᶠ δ in 𝓝[>] (0 : ℝ), Good δ := by
    have hδsmall1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < 1 / 4 - codeM := by
      have hpos : 0 < 1 / 4 - codeM := sub_pos.mpr codeM_quarter
      exact nhdsWithin_le_nhds (Iio_mem_nhds hpos)
    have hδsmall2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < sevenThreshold / (2 * (Mρ + 1)) := by
      have hpos : 0 < sevenThreshold / (2 * (Mρ + 1)) := by
        have hM1 : 0 < Mρ + 1 := by linarith
        positivity
      exact nhdsWithin_le_nhds (Iio_mem_nhds hpos)
    have hδsmall3 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < rT / (Mρ + 1) := by
      have hM1 : 0 < Mρ + 1 := by linarith
      exact nhdsWithin_le_nhds (Iio_mem_nhds (div_pos hrT hM1))
    have hδsmall4 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < rT / (C + 1) := by
      have hC1 : 0 < C + 1 := by linarith
      exact nhdsWithin_le_nhds (Iio_mem_nhds (div_pos hrT hC1))
    have hδsmall5 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < rT :=
      nhdsWithin_le_nhds (Iio_mem_nhds hrT)
    filter_upwards [hloc, self_mem_nhdsWithin, hδsmall1, hδsmall2, hδsmall3,
      hδsmall4, hδsmall5, M527Work.vertex_true_cap] with δ hlocδ hδpos hm_small
      hδs2 hδs3 hδs4 hδs5 hvert
    have hδpos' : 0 < δ := hδpos
    refine ⟨hδpos', hm_small, ?_, ?_, ?_, ?_, hvert, ?_⟩
    · intro ρ hρ
      have hρabs : |ρ| ≤ Mρ := by
        refine abs_le.mpr ⟨?_, ?_⟩
        · have h1 : -Mρ ≤ ρ := by
            have := neg_abs_le rho1
            have h2 : |rho1| ≤ Mρ := le_max_left _ _
            linarith [hρ.1]
          exact h1
        · have h2 : ρ ≤ Mρ := by
            have := le_abs_self rho2
            have h3 : |rho2| ≤ Mρ := le_max_right _ _
            linarith [hρ.2]
          exact h2
      have hprod : |ρ * δ| ≤ Mρ * δ := by
        rw [abs_mul, abs_of_pos hδpos']
        exact mul_le_mul_of_nonneg_right hρabs hδpos'.le
      have hsmall : Mρ * δ < sevenThreshold / 2 := by
        have hM1 : 0 < Mρ + 1 := by linarith
        have := (lt_div_iff₀ (by positivity : (0:ℝ) < 2 * (Mρ + 1))).mp hδs2
        nlinarith [hMρnn, hδpos', this]
      have hlt : ρ * δ < sevenThreshold / 2 := lt_of_le_of_lt (le_abs_self _ |>.trans hprod) hsmall
      have hgt : -(sevenThreshold / 2) < ρ * δ := by
        have := (abs_le.mp hprod).1
        linarith
      constructor <;> linarith
    · intro ρ hρ
      have hρabs : |ρ| ≤ Mρ := by
        refine abs_le.mpr ⟨?_, ?_⟩
        · have h1 : -Mρ ≤ ρ := by
            have := neg_abs_le rho1
            have h2 : |rho1| ≤ Mρ := le_max_left _ _
            linarith [hρ.1]
          exact h1
        · have h2 : ρ ≤ Mρ := by
            have := le_abs_self rho2
            have h3 : |rho2| ≤ Mρ := le_max_right _ _
            linarith [hρ.2]
          exact h2
      have hprod : |ρ * δ| ≤ Mρ * δ := by
        rw [abs_mul, abs_of_pos hδpos']
        exact mul_le_mul_of_nonneg_right hρabs hδpos'.le
      have hsmall : Mρ * δ < rT := by
        have hM1 : 0 < Mρ + 1 := by linarith
        have := (lt_div_iff₀ hM1).mp hδs3
        nlinarith [hMρnn, hδpos', this]
      have hsub : sevenThreshold + ρ * δ - sevenThreshold = ρ * δ := by ring
      rw [hsub]
      exact lt_of_le_of_lt hprod hsmall
    · have hsub : codeM + δ - codeM = δ := by ring
      rw [hsub, abs_of_pos hδpos']
      exact hδs5
    · have hC1 : 0 < C + 1 := by linarith
      have := (lt_div_iff₀ hC1).mp hδs4
      nlinarith [hC, hδpos', this]
    · intro s hs X hX
      exact hlocδ s hs X hX
  -- choose a bad sequence
  have hfreq := hbad.and_eventually hgood
  obtain ⟨δs, hδtend, hseq⟩ := Filter.exists_seq_forall_of_frequently hfreq
  have hchoose : ∀ n, ∃ ρ ∈ Set.Icc rho1 rho2, ∃ X : Points 7,
      capMin (softExp (sevenThreshold + ρ * δs n)) (codeM + δs n) X ∧
      ∀ z : Vec 3, (∑ i, z i) = 0 → ‖z‖ ≤ C * δs n →
        shape X = shape (gapPoints (codeM + δs n) z) →
        ε ≤ ‖(δs n)⁻¹ • z‖ ∧ ∀ i : Fin 3,
          ε ≤ ‖(δs n)⁻¹ • z - M527Work.idealVertex sevenL i‖ := by
    intro n
    have hnot := (hseq n).1
    simp only [P] at hnot
    push_neg at hnot
    exact hnot
  choose ρs hρs Xs hcap hno using hchoose
  have hzs_ex : ∀ n, ∃ z : Vec 3, (∑ i, z i) = 0 ∧ ‖z‖ ≤ C * δs n ∧
      shape (Xs n) = shape (gapPoints (codeM + δs n) z) := by
    intro n
    have hG := (hseq n).2
    rcases hG with ⟨hδn, hm_small, hsint, hts, htm, htz, hvert, hlocG⟩
    exact hlocG _ (hsint (ρs n) (hρs n)) (Xs n) (hcap n)
  choose zs hzs_sum hzs_norm hzs_shape using hzs_ex
  let xs : ℕ → Vec 3 := fun n => (δs n)⁻¹ • zs n
  have hxs_sum : ∀ n, (∑ i, xs n i) = 0 := by
    intro n
    simp only [xs, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hzs_sum n, mul_zero]
  have hxs_norm : ∀ n, ‖xs n‖ ≤ C := by
    intro n
    have hδn : 0 < δs n := (hseq n).2.1
    have h1 : ‖xs n‖ = (δs n)⁻¹ * ‖zs n‖ := by
      simp only [xs, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδn)]
    rw [h1]
    have h2 : (δs n)⁻¹ * ‖zs n‖ ≤ (δs n)⁻¹ * (C * δs n) :=
      mul_le_mul_of_nonneg_left (hzs_norm n) (inv_pos.mpr hδn).le
    have h3 : (δs n)⁻¹ * (C * δs n) = C := by field_simp [hδn.ne']
    linarith
  have hxs_no : ∀ n, ε ≤ ‖xs n‖ ∧ ∀ i : Fin 3,
      ε ≤ ‖xs n - M527Work.idealVertex sevenL i‖ := by
    intro n
    have hnot := hno n (zs n) (hzs_sum n) (hzs_norm n) (hzs_shape n)
    simpa only [xs] using hnot
  -- extract a convergent subsequence of (ρs, xs)
  let pts : ℕ → ℝ × Vec 3 := fun n => (ρs n, xs n)
  have hmem : ∀ n, pts n ∈ Set.Icc rho1 rho2 ×ˢ Metric.closedBall (0 : Vec 3) C := by
    intro n
    refine ⟨hρs n, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hxs_norm n
  have hcompact : IsCompact (Set.Icc rho1 rho2 ×ˢ Metric.closedBall (0 : Vec 3) C) :=
    isCompact_Icc.prod (isCompact_closedBall 0 C)
  obtain ⟨⟨ρ, x⟩, hρx, ψ, hψ, hlim⟩ := hcompact.tendsto_subseq hmem
  have hψtop : Tendsto ψ atTop atTop := hψ.tendsto_atTop
  have hlim' : Tendsto (pts ∘ ψ) atTop (𝓝 ρ ×ˢ 𝓝 x) := by
    simpa only [nhds_prod_eq] using hlim
  have hρlim : Tendsto (fun n => ρs (ψ n)) atTop (𝓝 ρ) := by
    have := (tendsto_fst.comp hlim')
    simpa [pts, Function.comp_def] using this
  have hxlim : Tendsto (fun n => xs (ψ n)) atTop (𝓝 x) := by
    have := (tendsto_snd.comp hlim')
    simpa [pts, Function.comp_def] using this
  have hδlim : Tendsto (fun n => δs (ψ n)) atTop (𝓝[>] (0 : ℝ)) :=
    hδtend.comp hψtop
  have hρmem : ρ ∈ Set.Icc rho1 rho2 := hρx.1
  have hxnormC : ‖x‖ ≤ C := by
    have h := hρx.2
    rwa [Metric.mem_closedBall, dist_zero_right] at h
  -- sum and triangle cap for the limit x
  have hxsum : (∑ i, x i) = 0 := by
    have hlimsum : Tendsto (fun n => ∑ i, xs (ψ n) i) atTop (𝓝 (∑ i, x i)) :=
      tendsto_finsetSum Finset.univ fun i _ => ((continuous_apply i).continuousAt.tendsto).comp hxlim
    have hzero : (fun n => ∑ i, xs (ψ n) i) = fun _ => 0 := funext fun n => hxs_sum (ψ n)
    rw [hzero] at hlimsum
    exact tendsto_nhds_unique hlimsum tendsto_const_nhds
  have hxcap : ∀ i, x i ≤ sevenL := by
    intro i
    by_contra hgt
    push_neg at hgt
    let η : ℝ := (x i - sevenL) / 2
    have hη : 0 < η := by dsimp [η]; linarith
    have htriη := M527Work.eventual_triangle (C := C) hC.le hη
    have hev_tri := hδlim.eventually htriη
    have hev_lim : ∀ᶠ n in atTop, sevenL + η < xs (ψ n) i := by
      have hmemI : Set.Ioi (sevenL + η) ∈ 𝓝 (x i) := by
        apply Ioi_mem_nhds
        dsimp [η]; linarith
      exact (((continuous_apply i).continuousAt.tendsto).comp hxlim).eventually hmemI
    obtain ⟨n, hn_tri, hn_lim⟩ := (hev_tri.and hev_lim).exists
    have hG := (hseq (ψ n)).2
    have hδn : 0 < δs (ψ n) := hG.1
    have hzs_n : (∑ j, zs (ψ n) j) = 0 := hzs_sum (ψ n)
    have hzn_norm : ‖zs (ψ n)‖ ≤ C * δs (ψ n) := hzs_norm (ψ n)
    have hshn : shape (gapPoints (codeM + δs (ψ n)) (zs (ψ n))) =
        shape (Xs (ψ n)) := (hzs_shape (ψ n)).symm
    have hmaxLe : MaxLe (gapPoints (codeM + δs (ψ n)) (zs (ψ n)))
        (codeM + δs (ψ n)) :=
      maxLe_of_shape hshn (hcap (ψ n)).2.1
    have hle := hn_tri (zs (ψ n)) hzs_n hzn_norm hmaxLe i
    have hzeq : zs (ψ n) i = δs (ψ n) * xs (ψ n) i := by
      simp only [xs, Pi.smul_apply, smul_eq_mul]
      field_simp [hδn.ne']
    rw [hzeq] at hle
    have : xs (ψ n) i ≤ sevenL + η := by
      have hle' : δs (ψ n) * xs (ψ n) i ≤ δs (ψ n) * (sevenL + η) := by nlinarith [hle]
      exact le_of_mul_le_mul_left hle' hδn
    linarith
  -- energy comparison: F_rho(x) <= 0 and <= F_rho(vertex)
  let sseq : ℕ → ℝ := fun n => sevenThreshold + ρs (ψ n) * δs (ψ n)
  let mseq : ℕ → ℝ := fun n => codeM + δs (ψ n)
  let zseq : ℕ → Vec 3 := fun n => zs (ψ n)
  let δseq : ℕ → ℝ := fun n => δs (ψ n)
  let ρseq : ℕ → ℝ := fun n => ρs (ψ n)
  let xseq : ℕ → Vec 3 := fun n => xs (ψ n)
  have hδseqlim : Tendsto δseq atTop (𝓝[>] (0 : ℝ)) := hδlim
  have hρseqlim : Tendsto ρseq atTop (𝓝 ρ) := hρlim
  have hxseqlim : Tendsto xseq atTop (𝓝 x) := hxlim
  have hsumseq : ∀ n, (∑ i, xseq n i) = 0 := fun n => hxs_sum (ψ n)
  have hzx : ∀ n, zseq n = δseq n • xseq n := by
    intro n
    have hδn : 0 < δs (ψ n) := (hseq (ψ n)).2.1
    simp only [zseq, δseq, xseq, xs, smul_smul, mul_inv_cancel₀ hδn.ne', one_smul]
  have hLlim := energy_expansion_seq hM523 hρseqlim hδseqlim hxseqlim hsumseq
  have hVlim := vertex_gap_energy_seq hM523 hρseqlim hδseqlim
  -- pointwise inequalities
  have hEcenter_le : ∀ n,
      (Energy (dot (softExp (sseq n))) (gapPoints (mseq n) (δseq n • xseq n)) -
        Energy (dot (softExp (sseq n))) (center (mseq n))) / (δseq n) ^ 3 ≤ 0 := by
    intro n
    have hG := (hseq (ψ n)).2
    rcases hG with ⟨hδn, hm_small, hsint, hts, htm, htz, hvert, hlocG⟩
    have hδpos : 0 < δseq n := hδn
    have hmcode : codeM ≤ mseq n := by dsimp [mseq]; linarith
    have hmq : mseq n < 1 / 4 := by dsimp [mseq]; linarith
    have hcfgC : Configuration (center (mseq n)) :=
      configOfCap (center_units (codeM_pos.trans_le hmcode) hmq) (center_cap hmcode hmq)
        (by linarith)
    have hcapC : MaxLe (center (mseq n)) (mseq n) := center_cap hmcode hmq
    have hle := (hcap (ψ n)).2.2 (center (mseq n)) hcfgC hcapC
    have hshape' : shape (Xs (ψ n)) = shape (gapPoints (mseq n) (δseq n • xseq n)) := by
      rw [← hzx n]
      exact hzs_shape (ψ n)
    have heq := (M526Work.energy_eq_of_shape hshape' (softExp (sseq n)))
    have hden : 0 < (δseq n) ^ 3 := pow_pos hδpos 3
    have hsub : Energy (dot (softExp (sseq n))) (gapPoints (mseq n) (δseq n • xseq n)) -
        Energy (dot (softExp (sseq n))) (center (mseq n)) ≤ 0 := by
      rw [← heq]
      exact sub_nonpos.mpr hle
    exact div_nonpos_of_nonpos_of_nonneg hsub hden.le
  have hEvertex_le : ∀ n,
      (Energy (dot (softExp (sseq n))) (gapPoints (mseq n) (δseq n • xseq n)) -
        Energy (dot (softExp (sseq n))) (center (mseq n))) / (δseq n) ^ 3 ≤
      (Energy (dot (softExp (sseq n))) (gapPoints (mseq n) (M527Work.vertexGaps (δseq n))) -
        Energy (dot (softExp (sseq n))) (center (mseq n))) / (δseq n) ^ 3 := by
    intro n
    have hG := (hseq (ψ n)).2
    rcases hG with ⟨hδn, hm_small, hsint, hts, htm, htz, hvert, hlocG⟩
    have hδpos : 0 < δseq n := hδn
    have hle := (hcap (ψ n)).2.2 (gapPoints (mseq n) (M527Work.vertexGaps (δseq n)))
      hvert.1 hvert.2
    have hshape' : shape (Xs (ψ n)) = shape (gapPoints (mseq n) (δseq n • xseq n)) := by
      rw [← hzx n]
      exact hzs_shape (ψ n)
    have heq := (M526Work.energy_eq_of_shape hshape' (softExp (sseq n)))
    have hden : 0 < (δseq n) ^ 3 := pow_pos hδpos 3
    have hsub : Energy (dot (softExp (sseq n))) (gapPoints (mseq n) (δseq n • xseq n)) -
        Energy (dot (softExp (sseq n))) (center (mseq n)) ≤
        Energy (dot (softExp (sseq n))) (gapPoints (mseq n) (M527Work.vertexGaps (δseq n))) -
        Energy (dot (softExp (sseq n))) (center (mseq n)) := by
      rw [← heq]
      linarith
    exact div_le_div_of_nonneg_right hsub hden.le
  have hF0le : (sevenK + ρ * sevenAs) / 6 * gapSquare x +
      sevenCoef 3 sevenThreshold codeM / 2 * gapProduct x ≤ 0 :=
    le_of_tendsto hLlim (Eventually.of_forall hEcenter_le)
  have hFvle : (sevenK + ρ * sevenAs) / 6 * gapSquare x +
      sevenCoef 3 sevenThreshold codeM / 2 * gapProduct x ≤
      (sevenK + ρ * sevenAs) / 6 * gapSquare (M527Work.idealVertex sevenL 0) +
        sevenCoef 3 sevenThreshold codeM / 2 * gapProduct (M527Work.idealVertex sevenL 0) := by
    have hdiff : Tendsto (fun n =>
        (Energy (dot (softExp (sseq n))) (gapPoints (mseq n) (δseq n • xseq n)) -
          Energy (dot (softExp (sseq n))) (center (mseq n))) / (δseq n) ^ 3 -
        (Energy (dot (softExp (sseq n))) (gapPoints (mseq n) (M527Work.vertexGaps (δseq n))) -
          Energy (dot (softExp (sseq n))) (center (mseq n))) / (δseq n) ^ 3)
        atTop (𝓝 ((sevenK + ρ * sevenAs) / 6 * gapSquare x +
          sevenCoef 3 sevenThreshold codeM / 2 * gapProduct x -
          ((sevenK + ρ * sevenAs) / 6 * gapSquare (M527Work.idealVertex sevenL 0) +
            sevenCoef 3 sevenThreshold codeM / 2 * gapProduct (M527Work.idealVertex sevenL 0)))) :=
      hLlim.sub hVlim
    have hle : (sevenK + ρ * sevenAs) / 6 * gapSquare x +
        sevenCoef 3 sevenThreshold codeM / 2 * gapProduct x -
        ((sevenK + ρ * sevenAs) / 6 * gapSquare (M527Work.idealVertex sevenL 0) +
          sevenCoef 3 sevenThreshold codeM / 2 * gapProduct (M527Work.idealVertex sevenL 0)) ≤ 0 :=
      le_of_tendsto hdiff (Eventually.of_forall fun n => sub_nonpos.mpr (hEvertex_le n))
    linarith
  have hclass := m525_min_of_two hM525 hLpos hB0pos hxsum hxcap hF0le hFvle
  -- contradiction with the bad sequence
  rcases hclass with hx0 | ⟨i, hi⟩
  · have hsmall : ∀ᶠ n in atTop, ‖xs (ψ n)‖ < ε := by
      have hcont : Tendsto (fun n => ‖xs (ψ n)‖) atTop (𝓝 ‖x‖) :=
        continuous_norm.continuousAt.tendsto.comp hxlim
      rw [hx0, norm_zero] at hcont
      exact hcont.eventually (Iio_mem_nhds hε)
    obtain ⟨n, hn⟩ := hsmall.exists
    have := (hxs_no (ψ n)).1
    linarith
  · have hsmall : ∀ᶠ n in atTop, ‖xs (ψ n) - M527Work.idealVertex sevenL i‖ < ε := by
      have hcont : Tendsto (fun n => ‖xs (ψ n) - M527Work.idealVertex sevenL i‖) atTop
          (𝓝 ‖x - M527Work.idealVertex sevenL i‖) :=
        (continuous_norm.comp (continuous_id.sub continuous_const)).continuousAt.tendsto.comp hxlim
      rw [hi, sub_self, norm_zero] at hcont
      exact hcont.eventually (Iio_mem_nhds hε)
    obtain ⟨n, hn⟩ := hsmall.exists
    have := (hxs_no (ψ n)).2 i
    linarith

end Sphere.Proofs.M528Work
