import SphereWork.M528.M2WindowBase
import SphereWork.M528.M527.VertexCap
import SphereWork.M528.M527.SlackChart
import SphereWork.M528.M527.QuadLimit
import SphereWork.M528.M527.FacetEnergy

noncomputable section
set_option maxHeartbeats 800000
open scoped Topology BigOperators RealInnerProductSpace
namespace Sphere.Proofs.M528Work

open Sphere Sphere.Tasks Sphere.Proofs.M526Work Filter

/-- The reduced energy at `z = 0` is the energy of the center configuration. -/
lemma reducedEnergy_zero_eq (s m : ℝ) :
    reducedEnergy s (m, (0 : Vec 3)) = Energy (dot (softExp s)) (center m) := by
  rw [center_eq_gap_zero]
  have h := gapEnergy_reduced (softExp s) m (0 : Vec 3) (by simp)
  simpa [reducedEnergy] using h.symm

/-- The reduced energy at the vertex gap vector is the energy of the vertex configuration. -/
lemma reducedEnergy_vertexGaps_eq (s m δ : ℝ) :
    reducedEnergy s (m, M527Work.vertexGaps δ) =
      Energy (dot (softExp s)) (gapLine m (-(M527Work.vertexWidth δ))) := by
  rw [← M527Work.vertexGaps_line]
  have hsum : (∑ i, M527Work.vertexGaps δ i) = 0 := by
    unfold M527Work.vertexGaps
    exact M527Work.facetPoint_sum _ _
  exact (gapEnergy_reduced (softExp s) m (M527Work.vertexGaps δ) hsum).symm

/-- Taylor expansion of the vertex-minus-center energy in the critical window. -/
lemma energy_vertex_center_expansion (h523 : M523) (ρ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      |(Energy (dot (softExp (sevenThreshold + ρ * δ)))
            (gapLine (codeM + δ) (-(M527Work.vertexWidth δ))) -
          Energy (dot (softExp (sevenThreshold + ρ * δ))) (center (codeM + δ))) -
        (sevenCoef 2 (sevenThreshold + ρ * δ) (codeM + δ) * (M527Work.vertexWidth δ) ^ 2 -
          sevenCoef 3 (sevenThreshold + ρ * δ) (codeM + δ) * (M527Work.vertexWidth δ) ^ 3)|
      ≤ C * (2 * (sevenL + 1) * δ) ^ 4 / 24 := by
  have hs7 : sevenThreshold ≠ 0 := sevenThreshold_ne_zero h523
  let f : Q3 → ℝ := fun q => reducedEnergy q.1 (q.2.1, q.2.2)
  have hf : AnalyticAt ℝ f (sevenThreshold, codeM, (0 : Vec 3)) :=
    reducedEnergy_analytic_joint (s0 := sevenThreshold) hs7 codeM_pos codeM_quarter
  obtain ⟨r0, C, hr0, hC, hTaylor⟩ := localAnalyticTaylor4 hf
  refine ⟨C, hC, ?_⟩
  have hpb : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ δ < 1/4 - codeM := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr codeM_quarter))] with δ hδ h1
    exact ⟨hδ, h1⟩
  have hsmallp : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ‖((sevenThreshold + ρ * δ, codeM + δ, (0 : Vec 3)) : Q3) -
        (sevenThreshold, codeM, (0 : Vec 3))‖ < r0 := by
    let B : ℝ := |ρ| + 2
    have hB : 0 < B := by positivity
    have hδb : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < r0 / B :=
      nhdsWithin_le_nhds (Iio_mem_nhds (div_pos hr0 hB))
    filter_upwards [self_mem_nhdsWithin, hδb] with δ hδ hδsmall
    have hp : 0 < δ := hδ
    have hle : ‖((sevenThreshold + ρ * δ, codeM + δ, (0 : Vec 3)) : Q3) -
        (sevenThreshold, codeM, (0 : Vec 3))‖ ≤ B * δ := by
      have hdiff : ((sevenThreshold + ρ * δ, codeM + δ, (0 : Vec 3)) : Q3) -
          (sevenThreshold, codeM, (0 : Vec 3)) = (ρ * δ, (δ, (0 : Vec 3))) := by
        ext <;> simp <;> ring
      rw [hdiff, Prod.norm_def, Prod.norm_def]
      have h1 : ‖ρ * δ‖ ≤ B * δ := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hp]
        have : |ρ| ≤ B := by dsimp [B]; linarith [abs_nonneg ρ]
        nlinarith [hp]
      have h2 : ‖δ‖ ≤ B * δ := by
        rw [Real.norm_eq_abs, abs_of_pos hp]
        have : (1:ℝ) ≤ B := by dsimp [B]; linarith [abs_nonneg ρ]
        nlinarith [hp]
      refine max_le h1 (max_le h2 ?_)
      simp [norm_nonneg, mul_nonneg hB.le hp.le]
    exact hle.trans_lt (by
      have := (lt_div_iff₀ hB).mp hδsmall
      simpa [B, mul_comm] using this)
  have hsmallv : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ‖((0 : ℝ), (0 : ℝ), M527Work.vertexGaps δ)‖ < r0 := by
    have hv := M527Work.vertexGap_norm_control
    have hδb : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < r0 / (2 * (sevenL + 1)) := by
      have hpos : 0 < 2 * (sevenL + 1) := by linarith [M527Work.sevenL_pos]
      exact nhdsWithin_le_nhds (Iio_mem_nhds (div_pos hr0 hpos))
    filter_upwards [hv, hδb] with δ hvδ hδsmall
    have hnorm : ‖((0 : ℝ), (0 : ℝ), M527Work.vertexGaps δ)‖ = ‖M527Work.vertexGaps δ‖ := by
      rw [Prod.norm_def, Prod.norm_def]; simp
    rw [hnorm]
    exact hvδ.trans_lt (by
      have h := (lt_div_iff₀ (by linarith [M527Work.sevenL_pos] : (0:ℝ) < 2 * (sevenL + 1))).mp hδsmall
      linarith)
  filter_upwards [hpb, hsmallp, hsmallv, M527Work.vertexGap_norm_control] with δ hδ hsp hsv hv
  have hp : 0 < δ := hδ.1
  let s := sevenThreshold + ρ * δ
  let m := codeM + δ
  let w := M527Work.vertexWidth δ
  let p : Q3 := (s, m, (0 : Vec 3))
  let v : Q3 := (0, (0, M527Work.vertexGaps δ))
  let G : ℝ → ℝ := fun t => f (p + t • v)
  have hG0 : G 0 = Energy (dot (softExp s)) (center m) := by
    have h : G 0 = reducedEnergy s (m, (0 : Vec 3)) := by
      dsimp only [G, f, p, v]
      rw [zero_smul, add_zero]
    rw [h]
    exact reducedEnergy_zero_eq s m
  have hG1 : G 1 = Energy (dot (softExp s)) (gapLine m (-w)) := by
    have h : G 1 = reducedEnergy s (m, M527Work.vertexGaps δ) := by
      dsimp only [G, f, p, v]
      rw [one_smul]
      simp only [Prod.mk_add_mk, add_zero, zero_add]
    rw [h]
    exact reducedEnergy_vertexGaps_eq s m δ
  have hm0 : 0 < m := by dsimp [m]; exact add_pos codeM_pos hp
  have hm0' : m < 1/4 := by dsimp [m]; linarith [codeM_quarter, hδ.2]
  have hGline : ∀ t : ℝ, G t = planeLine s m (-2 * w) w t := by
    intro t
    have hvec : t • M527Work.vertexGaps δ = t • planePoint (-2 * w) w := by
      funext i
      fin_cases i <;> simp [M527Work.vertexGaps, M527Work.facetPoint, planePoint, w] <;> try ring_nf
      all_goals simp
    have h1 : G t = reducedEnergy s (m, t • M527Work.vertexGaps δ) := by
      simp only [G, f, p, v, Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul, zero_mul,
        zero_add, add_zero, mul_zero]
    rw [h1]
    show reducedEnergy s (m, t • M527Work.vertexGaps δ) =
      reducedEnergy s (m, t • planePoint (-2 * w) w)
    rw [hvec]
  have hGfun : G = planeLine s m (-2 * w) w := funext hGline
  have hd1 : iteratedDeriv 1 G 0 = 0 := by
    rw [hGfun]
    have h := planeCoef_one s hm0 hm0' (-2 * w) w
    unfold planeCoef at h
    simpa [Nat.factorial] using h
  have hd2 : iteratedDeriv 2 G 0 / 2 = sevenCoef 2 s m * w ^ 2 := by
    rw [hGfun]
    have h := planeCoef_two s hm0 hm0' (-2 * w) w
    unfold planeCoef at h
    have hfac : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [hfac] at h
    rw [h]
    ring
  have hd3 : iteratedDeriv 3 G 0 / 6 = - sevenCoef 3 s m * w ^ 3 := by
    rw [hGfun]
    have h := planeCoef_three s hm0 hm0' (-2 * w) w
    unfold planeCoef at h
    have hfac : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [hfac] at h
    rw [h]
    ring
  have hbound := hTaylor p v hsp hsv
  change |G 1 - (G 0 + iteratedDeriv 1 G 0 + iteratedDeriv 2 G 0 / 2 +
    iteratedDeriv 3 G 0 / 6)| ≤ C * ‖v‖ ^ 4 / 24 at hbound
  rw [hd1, hd2, hd3] at hbound
  have hvle : ‖v‖ ≤ 2 * (sevenL + 1) * δ := by
    change ‖((0 : ℝ), (0 : ℝ), M527Work.vertexGaps δ)‖ ≤ _
    rw [Prod.norm_def, Prod.norm_def]
    simpa using hv
  have hpow : ‖v‖ ^ 4 ≤ (2 * (sevenL + 1) * δ) ^ 4 :=
    pow_le_pow_left₀ (norm_nonneg v) hvle 4
  have hbound2 : |G 1 - (G 0 + (0 : ℝ) + sevenCoef 2 s m * w ^ 2 +
      (-sevenCoef 3 s m * w ^ 3))| ≤ C * (2 * (sevenL + 1) * δ) ^ 4 / 24 := by
    refine hbound.trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC) (by norm_num)
  rw [hG1, hG0] at hbound2
  have hEq : Energy (dot (softExp s)) (gapLine m (-w)) -
        (Energy (dot (softExp s)) (center m) + (0 : ℝ) + sevenCoef 2 s m * w ^ 2 +
          (-sevenCoef 3 s m * w ^ 3)) =
      Energy (dot (softExp s)) (gapLine m (-w)) - Energy (dot (softExp s)) (center m) -
        (sevenCoef 2 s m * w ^ 2 - sevenCoef 3 s m * w ^ 3) := by ring
  rw [hEq] at hbound2
  simpa only [s, m, w] using hbound2


/-- Continuity in the exponent `s > 0` of `softExp s t`. -/
lemma continuousOn_softExp (t : ℝ) :
    ContinuousOn (fun s : ℝ => softExp s t) (Set.Ioi (0 : ℝ)) := by
  unfold softExp
  refine ContinuousOn.div ?_ continuousOn_id ?_
  · exact ((Real.continuous_exp.comp (continuous_id.mul continuous_const)).sub
      continuous_const).continuousOn
  · intro x hx
    exact (Set.mem_Ioi.mp hx).ne'

/-- Continuity in `s > 0` of the energy of a fixed configuration. -/
lemma continuousOn_energy_softExp (X : Points 7) :
    ContinuousOn (fun s : ℝ => Energy (dot (softExp s)) X) (Set.Ioi (0 : ℝ)) := by
  unfold Energy dot
  refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
  have h := continuousOn_softExp (⟪X i, X j⟫)
  exact h.congr (fun s _ => rfl)

/-- The energy difference between vertex and center divided by `δ^3` has the
advertised critical limit. -/
lemma energy_diff_window_tendsto (h523 : M523) (h524 : M524) (ρ : ℝ) :
    Tendsto (fun δ : ℝ =>
        (Energy (dot (softExp (sevenThreshold + ρ * δ)))
            (gapLine (codeM + δ) (-(M527Work.vertexWidth δ))) -
          Energy (dot (softExp (sevenThreshold + ρ * δ))) (center (codeM + δ))) / δ ^ 3)
      (𝓝[>] (0 : ℝ))
      (𝓝 (sevenL ^ 2 * (sevenXi sevenThreshold + ρ * sevenAs))) := by
  obtain ⟨C, hC, hExp⟩ := energy_vertex_center_expansion h523 ρ
  -- main term limit
  have hA := sevenCoef_two_window_tendsto h523 ρ
  have hB := sevenCoef_three_window_tendsto h523 ρ
  have hW := M527Work.vertexWidth_lim
  have hmain : Tendsto (fun δ : ℝ =>
      (sevenCoef 2 (sevenThreshold + ρ * δ) (codeM + δ) / δ) *
          (M527Work.vertexWidth δ / δ) ^ 2 -
        sevenCoef 3 (sevenThreshold + ρ * δ) (codeM + δ) *
          (M527Work.vertexWidth δ / δ) ^ 3)
      (𝓝[>] (0 : ℝ))
      (𝓝 (sevenL ^ 2 * (sevenXi sevenThreshold + ρ * sevenAs))) := by
    have h1 := hA.mul (hW.pow 2)
    have h2 := hB.mul (hW.pow 3)
    have h3 := h1.sub h2
    convert h3 using 1
    simp only [sevenXi, sevenK, sevenAs]
    ring
  -- remainder tends to zero after division by δ^3
  have hrem : Tendsto (fun δ : ℝ =>
      ((Energy (dot (softExp (sevenThreshold + ρ * δ)))
            (gapLine (codeM + δ) (-(M527Work.vertexWidth δ))) -
          Energy (dot (softExp (sevenThreshold + ρ * δ))) (center (codeM + δ))) -
        (sevenCoef 2 (sevenThreshold + ρ * δ) (codeM + δ) *
            (M527Work.vertexWidth δ) ^ 2 -
          sevenCoef 3 (sevenThreshold + ρ * δ) (codeM + δ) *
            (M527Work.vertexWidth δ) ^ 3)) / δ ^ 3)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    let K : ℝ := C * (2 * (sevenL + 1)) ^ 4 / 24
    have hK : 0 ≤ K := by
      have hL := M527Work.sevenL_pos
      have : 0 ≤ 2 * (sevenL + 1) := by linarith
      exact div_nonneg (mul_nonneg hC (pow_nonneg this 4)) (by norm_num)
    have hbound : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        ‖((Energy (dot (softExp (sevenThreshold + ρ * δ)))
              (gapLine (codeM + δ) (-(M527Work.vertexWidth δ))) -
            Energy (dot (softExp (sevenThreshold + ρ * δ))) (center (codeM + δ))) -
          (sevenCoef 2 (sevenThreshold + ρ * δ) (codeM + δ) *
              (M527Work.vertexWidth δ) ^ 2 -
            sevenCoef 3 (sevenThreshold + ρ * δ) (codeM + δ) *
              (M527Work.vertexWidth δ) ^ 3)) / δ ^ 3‖ ≤ K * δ := by
      filter_upwards [hExp, self_mem_nhdsWithin] with δ hδ hp
      have hp0 : 0 < δ := hp
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hp0 3)]
      have hnum := hδ
      have hδ4 : 0 ≤ δ ^ 4 := pow_nonneg hp0.le 4
      calc |Energy (dot (softExp (sevenThreshold + ρ * δ)))
              (gapLine (codeM + δ) (-(M527Work.vertexWidth δ))) -
            Energy (dot (softExp (sevenThreshold + ρ * δ))) (center (codeM + δ)) -
          (sevenCoef 2 (sevenThreshold + ρ * δ) (codeM + δ) *
              (M527Work.vertexWidth δ) ^ 2 -
            sevenCoef 3 (sevenThreshold + ρ * δ) (codeM + δ) *
              (M527Work.vertexWidth δ) ^ 3)| / δ ^ 3
          ≤ (C * (2 * (sevenL + 1) * δ) ^ 4 / 24) / δ ^ 3 :=
            div_le_div_of_nonneg_right hnum (pow_nonneg hp0.le 3)
        _ = K * δ := by
            dsimp [K]
            field_simp [hp0.ne']
    have hzero : Tendsto (fun δ : ℝ => K * δ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h : Continuous (fun δ : ℝ => K * δ) := continuous_const.mul continuous_id
      have h0 : Tendsto (fun δ : ℝ => K * δ) (𝓝 (0 : ℝ)) (𝓝 (K * 0)) := h.tendsto 0
      rw [mul_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    refine (tendsto_zero_iff_norm_tendsto_zero).mpr ?_
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound hzero
  -- combine
  have hsum := hmain.add hrem
  have heq : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (Energy (dot (softExp (sevenThreshold + ρ * δ)))
            (gapLine (codeM + δ) (-(M527Work.vertexWidth δ))) -
          Energy (dot (softExp (sevenThreshold + ρ * δ))) (center (codeM + δ))) / δ ^ 3 =
        ((sevenCoef 2 (sevenThreshold + ρ * δ) (codeM + δ) / δ) *
            (M527Work.vertexWidth δ / δ) ^ 2 -
          sevenCoef 3 (sevenThreshold + ρ * δ) (codeM + δ) *
            (M527Work.vertexWidth δ / δ) ^ 3) +
        ((Energy (dot (softExp (sevenThreshold + ρ * δ)))
              (gapLine (codeM + δ) (-(M527Work.vertexWidth δ))) -
            Energy (dot (softExp (sevenThreshold + ρ * δ))) (center (codeM + δ))) -
          (sevenCoef 2 (sevenThreshold + ρ * δ) (codeM + δ) *
              (M527Work.vertexWidth δ) ^ 2 -
            sevenCoef 3 (sevenThreshold + ρ * δ) (codeM + δ) *
              (M527Work.vertexWidth δ) ^ 3)) / δ ^ 3 := by
    filter_upwards [self_mem_nhdsWithin] with δ hp
    have hp0 : 0 < δ := hp
    field_simp [hp0.ne']
    ring
  have hfinal := hsum.congr' (heq.mono fun δ h => h.symm)
  simpa using hfinal

/-- The critical value `ρ_0 = -Ξ / A_s` where the two branches exchange order. -/
def sevenRho0 (h523 : M523) (h524 : M524) : ℝ :=
  - sevenXi sevenThreshold / sevenAs

lemma sevenRho0_spec (h523 : M523) (h524 : M524) :
    sevenXi sevenThreshold + sevenRho0 h523 h524 * sevenAs = 0 := by
  have hA : sevenAs ≠ 0 := (sevenAs_pos h523).ne'
  unfold sevenRho0
  field_simp [hA]
  ring

/-- Eventually in `δ > 0`, the two explicit branches have equal soft energy at
some exponent `s > 0`. -/
theorem exists_softExp_energy_crossing (h523 : M523) (h524 : M524) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ s : ℝ, 0 < s ∧
      Energy (dot (softExp s)) (gapLine (codeM + δ) (-(M527Work.vertexWidth δ))) =
        Energy (dot (softExp s)) (center (codeM + δ)) := by
  let ρ0 := sevenRho0 h523 h524
  let ρ1 := ρ0 - 1
  let ρ2 := ρ0 + 1
  have hA := sevenAs_pos h523
  have hXi := sevenXi_pos h523 h524
  have hlim1 := energy_diff_window_tendsto h523 h524 ρ1
  have hlim2 := energy_diff_window_tendsto h523 h524 ρ2
  have hval1 : sevenL ^ 2 * (sevenXi sevenThreshold + ρ1 * sevenAs) < 0 := by
    have hL : 0 < sevenL ^ 2 := by
      have := M527Work.sevenL_pos; positivity
    have : sevenXi sevenThreshold + ρ1 * sevenAs = -sevenAs := by
      have h := sevenRho0_spec h523 h524
      dsimp [ρ1, ρ0]
      linarith
    rw [this]
    nlinarith [mul_neg_of_pos_of_neg hL (neg_neg_of_pos hA)]
  have hval2 : 0 < sevenL ^ 2 * (sevenXi sevenThreshold + ρ2 * sevenAs) := by
    have hL : 0 < sevenL ^ 2 := by
      have := M527Work.sevenL_pos; positivity
    have : sevenXi sevenThreshold + ρ2 * sevenAs = sevenAs := by
      have h := sevenRho0_spec h523 h524
      dsimp [ρ2, ρ0]
      linarith
    rw [this]
    exact mul_pos hL hA
  have hev1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (Energy (dot (softExp (sevenThreshold + ρ1 * δ)))
          (gapLine (codeM + δ) (-(M527Work.vertexWidth δ))) -
        Energy (dot (softExp (sevenThreshold + ρ1 * δ))) (center (codeM + δ))) < 0 := by
    have ht := hlim1.eventually (gt_mem_nhds hval1)
    filter_upwards [ht, self_mem_nhdsWithin] with δ hδ hp
    have hp0 : 0 < δ := hp
    have h3 : 0 < δ ^ 3 := pow_pos hp0 3
    have := (div_neg_iff.mp hδ) -- not needed
    by_contra hnonneg
    push_neg at hnonneg
    have hratio : 0 ≤ (Energy (dot (softExp (sevenThreshold + ρ1 * δ)))
          (gapLine (codeM + δ) (-(M527Work.vertexWidth δ))) -
        Energy (dot (softExp (sevenThreshold + ρ1 * δ))) (center (codeM + δ))) / δ ^ 3 :=
      div_nonneg hnonneg h3.le
    linarith
  have hev2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      0 < (Energy (dot (softExp (sevenThreshold + ρ2 * δ)))
          (gapLine (codeM + δ) (-(M527Work.vertexWidth δ))) -
        Energy (dot (softExp (sevenThreshold + ρ2 * δ))) (center (codeM + δ))) := by
    have ht := hlim2.eventually (lt_mem_nhds hval2)
    filter_upwards [ht, self_mem_nhdsWithin] with δ hδ hp
    have hp0 : 0 < δ := hp
    have h3 : 0 < δ ^ 3 := pow_pos hp0 3
    have := (div_pos_iff_of_pos_right h3).mp hδ
    exact this
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < sevenThreshold / (|ρ1| + |ρ2| + 1) := by
    have hpos : 0 < sevenThreshold / (|ρ1| + |ρ2| + 1) := by
      have := sevenThreshold_pos h523
      positivity
    exact nhdsWithin_le_nhds (Iio_mem_nhds hpos)
  filter_upwards [hev1, hev2, hsmall, self_mem_nhdsWithin] with δ hδ1 hδ2 hδsmall hp
  have hp0 : 0 < δ := hp
  let s1 := sevenThreshold + ρ1 * δ
  let s2 := sevenThreshold + ρ2 * δ
  have hs12 : s1 < s2 := by
    dsimp [s1, s2]
    nlinarith [hp0, show ρ1 < ρ2 by dsimp [ρ1, ρ2]; linarith]
  have hs1pos : 0 < s1 := by
    dsimp [s1]
    have hs7 := sevenThreshold_pos h523
    have hden : 0 < |ρ1| + |ρ2| + 1 := by positivity
    have hlt := (lt_div_iff₀ hden).mp hδsmall
    have habs : |ρ1| * δ < sevenThreshold := by
      have : |ρ1| ≤ |ρ1| + |ρ2| + 1 := by linarith [abs_nonneg ρ1, abs_nonneg ρ2]
      nlinarith [hp0]
    have hρ : -|ρ1| ≤ ρ1 := neg_abs_le ρ1
    have hprod : ρ1 * δ ≥ -(|ρ1| * δ) := by nlinarith [hp0]
    linarith
  have hcont : ContinuousOn
      (fun s : ℝ => Energy (dot (softExp s))
          (gapLine (codeM + δ) (-(M527Work.vertexWidth δ))) -
        Energy (dot (softExp s)) (center (codeM + δ))) (Set.Icc s1 s2) :=
    ((continuousOn_energy_softExp _).sub (continuousOn_energy_softExp _)).mono
      (fun s hs => by
        have h1 : 0 < s1 := hs1pos
        exact lt_of_lt_of_le h1 hs.1)
  have h1le : Energy (dot (softExp s1))
        (gapLine (codeM + δ) (-(M527Work.vertexWidth δ))) -
      Energy (dot (softExp s1)) (center (codeM + δ)) ≤ 0 := hδ1.le
  have h2ge : 0 ≤ Energy (dot (softExp s2))
        (gapLine (codeM + δ) (-(M527Work.vertexWidth δ))) -
      Energy (dot (softExp s2)) (center (codeM + δ)) := hδ2.le
  obtain ⟨s, hsIcc, hzero⟩ := intermediate_value_Icc hs12.le hcont ⟨h1le, h2ge⟩
  refine ⟨s, ?_, ?_⟩
  · exact lt_of_lt_of_le hs1pos hsIcc.1
  · linarith [hzero]

end Sphere.Proofs.M528Work
