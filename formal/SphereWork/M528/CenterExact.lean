import SphereWork.M528.Endpoint

noncomputable section
set_option maxHeartbeats 1600000
open scoped Topology BigOperators RealInnerProductSpace
namespace Sphere.Proofs.M528Work

open Sphere Sphere.Tasks Sphere.Proofs.M526Work Filter

/-- Uniform lower bound for `sevenCoef 2 (s7+ρδ) (codeM+δ)/δ` on a compact
`ρ`-interval strictly above the transition. -/
lemma sevenCoef_two_window_uniform_lower (h523 : M523) {ρL ρU : ℝ}
    (hL : sevenL * sevenCoef 3 sevenThreshold codeM < sevenK + ρL * sevenAs) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ ρ ∈ Set.Icc ρL ρU,
      c ≤ sevenCoef 2 (sevenThreshold + ρ * δ) (codeM + δ) / δ := by
  let c0 := (sevenL * sevenCoef 3 sevenThreshold codeM + (sevenK + ρL * sevenAs)) / 2
  have hBpos : 0 < sevenCoef 3 sevenThreshold codeM := by
    -- from M523/M524? we only have h523; but sevenCoef3(s7,codeM)>0 from h523's 3*coef2<coef3 at s7
    have hspec := h523.2.2.2 sevenThreshold (sevenThreshold_pos h523)
    have hz := hspec.2.1.mpr rfl
    linarith [hspec.2.2]
  have hLpos : 0 < sevenL := M527Work.sevenL_pos
  have hLt : sevenL * sevenCoef 3 sevenThreshold codeM < sevenK + ρL * sevenAs := hL
  have hLBpos : 0 < sevenL * sevenCoef 3 sevenThreshold codeM := mul_pos hLpos hBpos
  have hc0 : 0 < c0 := by dsimp [c0]; linarith
  have hc0_lt : c0 < sevenK + ρL * sevenAs := by dsimp [c0]; linarith
  refine ⟨c0, hc0, ?_⟩
  by_contra hbad
  rw [Filter.not_eventually] at hbad
  have hfreq : ∃ᶠ δ in 𝓝[>] (0 : ℝ), ∃ ρ ∈ Set.Icc ρL ρU,
      sevenCoef 2 (sevenThreshold + ρ * δ) (codeM + δ) / δ < c0 := by
    refine hbad.mono fun δ h => ?_
    push_neg at h
    simpa only [exists_prop] using h
  obtain ⟨δs, hδtend, hseq⟩ := Filter.exists_seq_forall_of_frequently hfreq
  have hρex : ∀ n, ∃ ρ ∈ Set.Icc ρL ρU,
      sevenCoef 2 (sevenThreshold + ρ * δs n) (codeM + δs n) / δs n < c0 := by
    intro n
    have h := hseq n
    simpa only [exists_prop] using h
  choose ρs hρs hlt using hρex
  have hmem : ∀ n, ρs n ∈ Set.Icc ρL ρU := hρs
  obtain ⟨ρ, hρI, ψ, hψ, hρlim0⟩ := isCompact_Icc.tendsto_subseq hmem
  have hρlim : Tendsto (fun n => ρs (ψ n)) atTop (𝓝 ρ) := hρlim0
  have hδlim : Tendsto (fun n => δs (ψ n)) atTop (𝓝[>] (0 : ℝ)) :=
    hδtend.comp hψ.tendsto_atTop
  have hlim := sevenCoef_two_window_seq h523 hρlim hδlim
  have hρge : ρL ≤ ρ := hρI.1
  have hAs := sevenAs_pos h523
  have hlim_gt : c0 < sevenK + ρ * sevenAs := by
    have : sevenK + ρL * sevenAs ≤ sevenK + ρ * sevenAs := by nlinarith
    linarith
  have hev := hlim.eventually (Ioi_mem_nhds hlim_gt)
  have hevlt : ∀ᶠ n in atTop,
      sevenCoef 2 (sevenThreshold + ρs (ψ n) * δs (ψ n)) (codeM + δs (ψ n)) /
        δs (ψ n) < c0 :=
    Eventually.of_forall fun n => hlt (ψ n)
  obtain ⟨n, hn1, hn2⟩ := (hev.and hevlt).exists
  linarith

lemma sevenCoef_three_window_uniform_bound (h523 : M523) {ρL ρU : ℝ} :
    ∃ Bmax : ℝ, 0 ≤ Bmax ∧ ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ ρ ∈ Set.Icc ρL ρU,
      |sevenCoef 3 (sevenThreshold + ρ * δ) (codeM + δ)| ≤ Bmax := by
  let B0 := |sevenCoef 3 sevenThreshold codeM|
  refine ⟨B0 + 1, by positivity, ?_⟩
  by_contra hbad
  rw [Filter.not_eventually] at hbad
  have hfreq : ∃ᶠ δ in 𝓝[>] (0 : ℝ), ∃ ρ ∈ Set.Icc ρL ρU,
      B0 + 1 < |sevenCoef 3 (sevenThreshold + ρ * δ) (codeM + δ)| := by
    refine hbad.mono fun δ h => ?_
    push_neg at h
    simpa only [exists_prop] using h
  obtain ⟨δs, hδtend, hseq⟩ := Filter.exists_seq_forall_of_frequently hfreq
  have hρex : ∀ n, ∃ ρ ∈ Set.Icc ρL ρU,
      B0 + 1 < |sevenCoef 3 (sevenThreshold + ρ * δs n) (codeM + δs n)| := by
    intro n
    simpa only [exists_prop] using hseq n
  choose ρs hρs hlt using hρex
  obtain ⟨ρ, hρI, ψ, hψ, hρlim0⟩ := isCompact_Icc.tendsto_subseq hρs
  have hρlim : Tendsto (fun n => ρs (ψ n)) atTop (𝓝 ρ) := hρlim0
  have hδlim : Tendsto (fun n => δs (ψ n)) atTop (𝓝[>] (0 : ℝ)) :=
    hδtend.comp hψ.tendsto_atTop
  have hlim := sevenCoef_three_window_seq h523 hρlim hδlim
  have habs := (continuous_abs.tendsto _).comp hlim
  have hlim_eq : Tendsto (fun n =>
      |sevenCoef 3 (sevenThreshold + ρs (ψ n) * δs (ψ n)) (codeM + δs (ψ n))|)
      atTop (𝓝 B0) := by
    simpa [B0, Function.comp_def] using habs
  have hev := hlim_eq.eventually (Iio_mem_nhds (by linarith : B0 < B0 + 1))
  have hevgt : ∀ᶠ n in atTop,
      B0 + 1 < |sevenCoef 3 (sevenThreshold + ρs (ψ n) * δs (ψ n)) (codeM + δs (ψ n))| :=
    Eventually.of_forall fun n => hlt (ψ n)
  obtain ⟨n, hn1, hn2⟩ := (hev.and hevgt).exists
  linarith

lemma gapSquare_ge_norm_sq (x : Vec 3) : ‖x‖ ^ 2 ≤ gapSquare x := by
  have hQ : 0 ≤ gapSquare x := Finset.sum_nonneg fun i _ => sq_nonneg (x i)
  have hnorm : ‖x‖ ≤ Real.sqrt (gapSquare x) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    have hxi : x i ^ 2 ≤ gapSquare x :=
      Finset.single_le_sum (f := fun j : Fin 3 => x j ^ 2)
        (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
    by_contra! hn
    have hh := pow_lt_pow_left₀ hn (Real.sqrt_nonneg _) (show (2 : ℕ) ≠ 0 by decide)
    rw [Real.sq_sqrt hQ, Real.norm_eq_abs, sq_abs] at hh
    exact hh.not_ge hxi
  have hl := pow_le_pow_left₀ (norm_nonneg x) hnorm 2
  simpa only [Real.sq_sqrt hQ] using hl

/-- Uniform exact center classification on a compact right window. -/
theorem uniform_capMin_center_exact (hM518 : M518) (hM520 : M520) (hM521 : M521)
    (hM523 : M523) (hM524 : M524) (hM525 : M525)
    {ρL ρU : ℝ} (hL : sevenL * sevenCoef 3 sevenThreshold codeM <
      sevenK + ρL * sevenAs) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∀ ρ ∈ Set.Icc ρL ρU, ∀ X : Points 7,
        capMin (softExp (sevenThreshold + ρ * δ)) (codeM + δ) X →
          shape X = shape (center (codeM + δ)) := by
  have hs7pos : 0 < sevenThreshold := sevenThreshold_pos hM523
  have hs7ne : sevenThreshold ≠ 0 := hs7pos.ne'
  obtain ⟨C, hC, hnear⟩ := uniform_capMin_center_right hM518 hM520 hM521 hM523 hM524 hM525 hL
  obtain ⟨c, hcpos, hlowCoef⟩ := sevenCoef_two_window_uniform_lower hM523 hL
  obtain ⟨rT, C4, hrT, hC4, hTaylor⟩ := trueEnergyTaylor_joint hs7ne
  obtain ⟨Bmax, hBmaxnn, hBmax⟩ := sevenCoef_three_window_uniform_bound hM523 (ρL := ρL) (ρU := ρU)
  let ε : ℝ := min (1 / 2) (min 1 (c / (48 * (Bmax + 1))))
  have hB1 : 0 < Bmax + 1 := by linarith
  have hεpos : 0 < ε := by
    dsimp [ε]
    exact lt_min (by norm_num) (lt_min one_pos (div_pos hcpos (by positivity)))
  have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_le_one : ε ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_le_c : ε ≤ c / (48 * (Bmax + 1)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hBε : Bmax / 2 * ε ≤ c / 96 := by
    have h1 : Bmax / 2 * ε ≤ Bmax / 2 * (c / (48 * (Bmax + 1))) :=
      mul_le_mul_of_nonneg_left hε_le_c (by positivity)
    have h2 : Bmax / 2 * (c / (48 * (Bmax + 1))) ≤ c / 96 := by
      have hle : Bmax / (Bmax + 1) ≤ 1 := by
        rw [div_le_one hB1]; linarith
      calc Bmax / 2 * (c / (48 * (Bmax + 1)))
          = (Bmax / (Bmax + 1)) * (c / 96) := by field_simp [hB1.ne']; ring
        _ ≤ 1 * (c / 96) := mul_le_mul_of_nonneg_right hle (by positivity)
        _ = c / 96 := one_mul _
    linarith
  have hε2 : (1 / 2 : ℝ) * ε ^ 2 ≤ c / 96 := by
    have hsq : ε ^ 2 ≤ ε := by
      have hnn : 0 ≤ ε := le_of_lt hεpos
      nlinarith [hε_le_one]
    have hεle48 : ε ≤ c / 48 := by
      have hden : 48 ≤ 48 * (Bmax + 1) := by nlinarith
      have h1 : c / (48 * (Bmax + 1)) ≤ c / 48 := by
        apply div_le_div_of_nonneg_left hcpos.le (by norm_num) hden
      linarith
    nlinarith [sq_nonneg ε]
  have hcoef_pos : c / 6 - Bmax / 2 * ε - 1 / 2 * ε ^ 2 > 0 := by linarith
  have hsmall_s : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      δ < min (sevenThreshold / (2 * (max |ρL| |ρU| + 1)))
        (rT / (max |ρL| |ρU| + 1)) := by
    have hMnn : 0 ≤ max |ρL| |ρU| := le_trans (abs_nonneg _) (le_max_left _ _)
    apply nhdsWithin_le_nhds
    exact Iio_mem_nhds (lt_min (div_pos hs7pos (by positivity))
      (div_pos hrT (by linarith)))
  have hδquarter : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < 1 / 4 - codeM :=
    nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr codeM_quarter))
  have hδrT : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < min rT (rT / (C + 1)) := by
    refine nhdsWithin_le_nhds (Iio_mem_nhds (lt_min hrT ?_))
    have hC1 : 0 < C + 1 := by linarith
    exact div_pos hrT hC1
  have hδrem : ∀ᶠ δ in 𝓝[>] (0 : ℝ), C4 * δ / 24 ≤ 1 / 2 := by
    have hcont : Continuous (fun δ : ℝ => C4 * δ / 24) := by fun_prop
    have hlim : Tendsto (fun δ : ℝ => C4 * δ / 24) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa using hcont.tendsto 0
    filter_upwards [(hlim.mono_left nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with δ hδ
    linarith
  refine ⟨C, hC, ?_⟩
  filter_upwards [hnear ε hεpos, hlowCoef, hBmax, hsmall_s, hδquarter, hδrT,
    hδrem, self_mem_nhdsWithin] with δ hnearδ hlo hBmaxδ hδs hδq hδr hδremδ hδpos
  have hδpos' : 0 < δ := hδpos
  intro ρ hρ X hX
  obtain ⟨z, hzsum, hznorm, hzshape, hxsmall⟩ := hnearδ ρ hρ X hX
  let Mρ : ℝ := max |ρL| |ρU|
  have hMρnn : 0 ≤ Mρ := le_trans (abs_nonneg _) (le_max_left _ _)
  have hM1 : 0 < Mρ + 1 := by linarith
  have hρabs : |ρ| ≤ Mρ := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · have := neg_abs_le ρL
      have h2 : |ρL| ≤ Mρ := le_max_left _ _
      linarith [hρ.1]
    · have := le_abs_self ρU
      have h3 : |ρU| ≤ Mρ := le_max_right _ _
      linarith [hρ.2]
  have hprod : |ρ * δ| ≤ Mρ * δ := by
    rw [abs_mul, abs_of_pos hδpos']
    exact mul_le_mul_of_nonneg_right hρabs hδpos'.le
  have hδs1 := lt_of_lt_of_le hδs (min_le_left _ _)
  have hδs2 := lt_of_lt_of_le hδs (min_le_right _ _)
  have hsmall_s7 : Mρ * δ < sevenThreshold / 2 := by
    have := (lt_div_iff₀ (by positivity : (0:ℝ) < 2 * (Mρ + 1))).mp hδs1
    nlinarith [hMρnn, hδpos', this]
  have hsmall_rT : Mρ * δ < rT := by
    have := (lt_div_iff₀ hM1).mp hδs2
    nlinarith [hMρnn, hδpos', this]
  have hspos : 0 < sevenThreshold + ρ * δ := by
    have h1 : ρ * δ < sevenThreshold / 2 := lt_of_le_of_lt (le_abs_self _ |>.trans hprod) hsmall_s7
    have h2 : -(sevenThreshold / 2) < ρ * δ := by
      have := (abs_le.mp hprod).1; linarith
    linarith
  by_cases hz0 : z = 0
  · have hs : shape X = shape (gapPoints (codeM + δ) 0) := by simpa [hz0] using hzshape
    rw [← M526Work.center_eq_gap_zero (codeM + δ)] at hs
    exact hs
  · exfalso
    let x : Vec 3 := δ⁻¹ • z
    have hδne : δ ≠ 0 := hδpos'.ne'
    have hzx : z = δ • x := by
      simp only [x, smul_smul, mul_inv_cancel₀ hδne, one_smul]
    have hxne : x ≠ 0 := by
      intro hx
      apply hz0
      rw [hzx, hx, smul_zero]
    have hxnorm : ‖x‖ < ε := by simpa only [x] using hxsmall
    have hxle : ‖x‖ ≤ ε := le_of_lt hxnorm
    let m := codeM + δ
    have hmcode : codeM ≤ m := by dsimp [m]; linarith
    have hmq : m < 1 / 4 := by dsimp [m]; linarith
    have hmI : m ∈ Set.Icc codeM (1 / 4) := ⟨hmcode, hmq.le⟩
    have hsI : sevenThreshold + ρ * δ ∈
        Set.Icc (sevenThreshold / 2) (2 * sevenThreshold) := by
      have h1 : ρ * δ < sevenThreshold / 2 :=
        lt_of_le_of_lt (le_abs_self _ |>.trans hprod) hsmall_s7
      have h2 : -(sevenThreshold / 2) < ρ * δ := by
        have := (abs_le.mp hprod).1; linarith
      constructor <;> linarith
    have hs_abs : |(sevenThreshold + ρ * δ) - sevenThreshold| < rT := by
      have : (sevenThreshold + ρ * δ) - sevenThreshold = ρ * δ := by ring
      rw [this]
      exact lt_of_le_of_lt hprod hsmall_rT
    have hm_abs : |m - codeM| < rT := by
      have : m - codeM = δ := by dsimp [m]; ring
      rw [this, abs_of_pos hδpos']
      exact lt_of_lt_of_le hδr (min_le_left _ _)
    have hδC : δ < rT / (C + 1) := lt_of_lt_of_le hδr (min_le_right _ _)
    have hzsmall : ‖z‖ < rT := by
      rw [hzx]
      have h1 : ‖δ • x‖ = δ * ‖x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδpos']
      have h2 : δ * ‖x‖ ≤ δ * ε := mul_le_mul_of_nonneg_left hxle hδpos'.le
      have h3 : δ * ε ≤ δ * 1 := mul_le_mul_of_nonneg_left (by linarith [hε_le_one]) hδpos'.le
      have h4 : δ < rT := lt_of_lt_of_le hδr (min_le_left _ _)
      nlinarith [hδpos', hε_le_one, hxnorm, h4]
    have hTaylorEq := hTaylor (sevenThreshold + ρ * δ) m z hs_abs hm_abs hzsmall
      (by dsimp [m]; linarith [codeM_pos, hδpos']) (by dsimp [m]; linarith [hmq]) hzsum
    have hcfgC : Configuration (center m) :=
      configOfCap (center_units (codeM_pos.trans_le hmcode) hmq) (center_cap hmcode hmq)
        (by linarith)
    have hcapC : MaxLe (center m) m := center_cap hmcode hmq
    have hle := hX.2.2 (center m) hcfgC hcapC
    have heq := M526Work.energy_eq_of_shape hzshape (softExp (sevenThreshold + ρ * δ))
    have hEgap : Energy (dot (softExp (sevenThreshold + ρ * δ))) (gapPoints m z) -
        Energy (dot (softExp (sevenThreshold + ρ * δ))) (center m) ≤ 0 := by
      rw [← heq]
      exact sub_nonpos.mpr hle
    -- coefficients
    set A := sevenCoef 2 (sevenThreshold + ρ * δ) m
    set B := sevenCoef 3 (sevenThreshold + ρ * δ) m
    have hA_ge : c * δ ≤ A := by
      have h := hlo ρ hρ
      rw [le_div_iff₀ hδpos'] at h
      simpa [A, mul_comm] using h
    have hB_abs : |B| ≤ Bmax := hBmaxδ ρ hρ
    have hQz : gapSquare z = δ ^ 2 * gapSquare x := by rw [hzx, gapSquare_smul']
    have hPz : gapProduct z = δ ^ 3 * gapProduct x := by rw [hzx, gapProduct_smul]
    have hQxnn : 0 ≤ gapSquare x := Finset.sum_nonneg fun i _ => sq_nonneg (x i)
    have hQge : ‖x‖ ^ 2 ≤ gapSquare x := gapSquare_ge_norm_sq x
    have hPbound : |gapProduct x| ≤ ‖x‖ ^ 3 := M527Work.gapProduct_norm_bound x
    -- quadratic lower bound
    have hquad : c / 6 * δ ^ 3 * gapSquare x ≤ A / 6 * gapSquare z := by
      rw [hQz]
      have hAQ : c * δ * gapSquare x ≤ A * gapSquare x :=
        mul_le_mul_of_nonneg_right hA_ge hQxnn
      have hδ2 : 0 ≤ δ ^ 2 := sq_nonneg δ
      calc c / 6 * δ ^ 3 * gapSquare x
          = (δ ^ 2 / 6) * (c * δ * gapSquare x) := by ring
        _ ≤ (δ ^ 2 / 6) * (A * gapSquare x) :=
            mul_le_mul_of_nonneg_left hAQ (by positivity)
        _ = A / 6 * (δ ^ 2 * gapSquare x) := by ring
    -- cubic lower bound
    have hcubic : -(Bmax / 2 * δ ^ 3 * ‖x‖ ^ 3) ≤ B / 2 * gapProduct z := by
      rw [hPz]
      have hBP : |B * gapProduct x| ≤ Bmax * ‖x‖ ^ 3 := by
        rw [abs_mul]
        exact mul_le_mul hB_abs hPbound (abs_nonneg _) hBmaxnn
      have hBP' : -(Bmax * ‖x‖ ^ 3) ≤ B * gapProduct x := (abs_le.mp hBP).1
      have hδ3 : 0 ≤ δ ^ 3 := pow_nonneg hδpos'.le 3
      have := mul_le_mul_of_nonneg_left hBP' (by positivity : 0 ≤ δ ^ 3 / 2)
      linarith [this]
    -- remainder bound
    have hrem : |Energy (dot (softExp (sevenThreshold + ρ * δ))) (gapPoints m z) -
        Energy (dot (softExp (sevenThreshold + ρ * δ))) (center m) -
        A / 6 * gapSquare z - B / 2 * gapProduct z| ≤
        (1 / 2 : ℝ) * δ ^ 3 * ‖x‖ ^ 4 := by
      have hz4 : ‖z‖ ^ 4 = δ ^ 4 * ‖x‖ ^ 4 := by
        rw [hzx, norm_smul, Real.norm_eq_abs, abs_of_pos hδpos']; ring
      have hEqCoeff : C4 * ‖z‖ ^ 4 / 24 = (C4 * δ / 24) * δ ^ 3 * ‖x‖ ^ 4 := by
        rw [hz4]; ring
      have hC4δ : C4 * δ / 24 ≤ 1 / 2 := hδremδ
      have hδ3 : 0 ≤ δ ^ 3 := pow_nonneg hδpos'.le 3
      have hx4 : 0 ≤ ‖x‖ ^ 4 := pow_nonneg (norm_nonneg x) 4
      calc |Energy (dot (softExp (sevenThreshold + ρ * δ))) (gapPoints m z) -
            Energy (dot (softExp (sevenThreshold + ρ * δ))) (center m) -
            A / 6 * gapSquare z - B / 2 * gapProduct z|
          ≤ C4 * ‖z‖ ^ 4 / 24 := hTaylorEq
        _ = (C4 * δ / 24) * δ ^ 3 * ‖x‖ ^ 4 := hEqCoeff
        _ ≤ (1 / 2) * δ ^ 3 * ‖x‖ ^ 4 := by
            gcongr
    have hD_ge : c / 6 * δ ^ 3 * gapSquare x -
        Bmax / 2 * δ ^ 3 * ‖x‖ ^ 3 - 1 / 2 * δ ^ 3 * ‖x‖ ^ 4 ≤
        Energy (dot (softExp (sevenThreshold + ρ * δ))) (gapPoints m z) -
          Energy (dot (softExp (sevenThreshold + ρ * δ))) (center m) := by
      have hrem' := (abs_le.mp hrem).1
      linarith
    -- compare with δ^3 ‖x‖^2 coefficient
    have hxn : 0 ≤ ‖x‖ := norm_nonneg x
    have h1 : Bmax / 2 * δ ^ 3 * ‖x‖ ^ 3 ≤
        Bmax / 2 * δ ^ 3 * (ε * ‖x‖ ^ 2) := by
      have hx3 : ‖x‖ ^ 3 ≤ ε * ‖x‖ ^ 2 := by
        nlinarith [hxn, hxle, pow_two_nonneg ‖x‖]
      exact mul_le_mul_of_nonneg_left hx3 (by positivity)
    have h2 : (1 / 2 : ℝ) * δ ^ 3 * ‖x‖ ^ 4 ≤
        1 / 2 * δ ^ 3 * (ε ^ 2 * ‖x‖ ^ 2) := by
      have hx2le : ‖x‖ ^ 2 ≤ ε ^ 2 := by nlinarith [hxn, hxle]
      have hx4 : ‖x‖ ^ 4 ≤ ε ^ 2 * ‖x‖ ^ 2 := by nlinarith [pow_nonneg hxn 2, hx2le]
      exact mul_le_mul_of_nonneg_left hx4 (by positivity)
    have h3 : c / 6 * δ ^ 3 * ‖x‖ ^ 2 ≤ c / 6 * δ ^ 3 * gapSquare x := by
      exact mul_le_mul_of_nonneg_left hQge (by positivity)
    have hbound : δ ^ 3 * ‖x‖ ^ 2 *
        (c / 6 - Bmax / 2 * ε - 1 / 2 * ε ^ 2) ≤
        c / 6 * δ ^ 3 * gapSquare x - Bmax / 2 * δ ^ 3 * ‖x‖ ^ 3 -
          1 / 2 * δ ^ 3 * ‖x‖ ^ 4 := by
      nlinarith [h1, h2, h3]
    have hx2pos : 0 < ‖x‖ ^ 2 := by
      have : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hxne
      positivity
    have hpos : 0 < δ ^ 3 * ‖x‖ ^ 2 *
        (c / 6 - Bmax / 2 * ε - 1 / 2 * ε ^ 2) :=
      mul_pos (mul_pos (pow_pos hδpos' 3) hx2pos) hcoef_pos
    linarith

end Sphere.Proofs.M528Work
