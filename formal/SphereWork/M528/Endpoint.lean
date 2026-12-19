import SphereWork.M528.Classification

noncomputable section
set_option maxHeartbeats 1600000
open scoped Topology BigOperators RealInnerProductSpace
namespace Sphere.Proofs.M528Work

open Sphere Sphere.Tasks Sphere.Proofs.M526Work Filter

/-- Strict version: if `L*B < K`, a minimizer of the triangle functional is `0`. -/
lemma m525_eq_zero_of_gt (h525 : M525) {L K B : ℝ} (hL : 0 < L) (hB : 0 < B)
    (hLK : L * B < K) {x : Vec 3} (hsum : (∑ i, x i) = 0) (hcap : ∀ i, x i ≤ L)
    (h0 : K / 6 * gapSquare x + B / 2 * gapProduct x ≤ 0)
    (hv : K / 6 * gapSquare x + B / 2 * gapProduct x ≤
      K / 6 * gapSquare (M527Work.idealVertex L 0) +
        B / 2 * gapProduct (M527Work.idealVertex L 0)) : x = 0 := by
  let F : Vec 3 → ℝ := fun y => K / 6 * gapSquare y + B / 2 * gapProduct y
  have hF0 : F 0 = 0 := by simp [F, gapSquare, gapProduct]
  have hmin0 : ∀ y : Vec 3, (∑ i, y i) = 0 → (∀ i, y i ≤ L) → F 0 ≤ F y := by
    have := (h525 L K B 0 hL hB (by simp) (by intro j; simp [le_of_lt hL])).mpr
      (Or.inl ⟨rfl, le_of_lt hLK⟩)
    simpa [F, gapSquare, gapProduct] using this
  have hle0 : F 0 ≤ F x := hmin0 x hsum hcap
  have hFx0 : F x = 0 := by
    have hle : F x ≤ F 0 := by rw [hF0]; exact h0
    have hle' : F x ≤ 0 := by rwa [hF0] at hle
    have hge : 0 ≤ F x := by rwa [hF0] at hle0
    exact le_antisymm hle' hge
  have hxmin : ∀ y : Vec 3, (∑ i, y i) = 0 → (∀ i, y i ≤ L) → F x ≤ F y := by
    intro y hy hyc
    rw [hFx0, ← hF0]
    exact hmin0 y hy hyc
  have hcond := (h525 L K B x hL hB hsum hcap).mp (by simpa [F, gapSquare, gapProduct] using hxmin)
  rcases hcond with ⟨hx0, -⟩ | ⟨hle, -⟩
  · exact hx0
  · linarith

/-- Strict version at the vertex: if `K < L*B`, a minimizer is a vertex. -/
lemma m525_eq_vertex_of_lt (h525 : M525) {L K B : ℝ} (hL : 0 < L) (hB : 0 < B)
    (hKL : K < L * B) {x : Vec 3} (hsum : (∑ i, x i) = 0) (hcap : ∀ i, x i ≤ L)
    (h0 : K / 6 * gapSquare x + B / 2 * gapProduct x ≤ 0)
    (hv : K / 6 * gapSquare x + B / 2 * gapProduct x ≤
      K / 6 * gapSquare (M527Work.idealVertex L 0) +
        B / 2 * gapProduct (M527Work.idealVertex L 0)) :
    ∃ i : Fin 3, x = M527Work.idealVertex L i := by
  let F : Vec 3 → ℝ := fun y => K / 6 * gapSquare y + B / 2 * gapProduct y
  have hvert_sum : (∑ i, M527Work.idealVertex L 0 i) = 0 := by
    simp [M527Work.idealVertex, Fin.sum_univ_three]; ring
  have hvert_cap : ∀ i, M527Work.idealVertex L 0 i ≤ L := by
    intro i; fin_cases i <;> simp [M527Work.idealVertex] <;> linarith
  have hminv : ∀ y : Vec 3, (∑ i, y i) = 0 → (∀ i, y i ≤ L) →
      F (M527Work.idealVertex L 0) ≤ F y := by
    have := (h525 L K B (M527Work.idealVertex L 0) hL hB hvert_sum hvert_cap).mpr
      (Or.inr ⟨le_of_lt hKL, ⟨0, by simp [M527Work.idealVertex]⟩⟩)
    simpa [F, gapSquare, gapProduct] using this
  have hvle : F (M527Work.idealVertex L 0) ≤ F x := hminv x hsum hcap
  have hFx_eq : F x = F (M527Work.idealVertex L 0) := le_antisymm hv hvle
  have hxmin : ∀ y : Vec 3, (∑ i, y i) = 0 → (∀ i, y i ≤ L) → F x ≤ F y := by
    intro y hy hyc
    rw [hFx_eq]
    exact hminv y hy hyc
  have hcond := (h525 L K B x hL hB hsum hcap).mp (by simpa [F, gapSquare, gapProduct] using hxmin)
  rcases hcond with ⟨-, hle⟩ | ⟨-, i, hi⟩
  · linarith
  · exact ⟨i, eq_idealVertex_of_coord hsum hcap hi⟩

/-- Along a convergent sequence of normalized gaps of cap-minimizers, the limit
value of the critical functional is no larger than at `0` and at the vertex. -/
lemma capMin_limit_energy_ineq (hM523 : M523) (hM524 : M524)
    {ρ : ℝ} {ρs δs : ℕ → ℝ} {xs : ℕ → Vec 3} {x : Vec 3}
    (hρ : Tendsto ρs atTop (𝓝 ρ)) (hδ : Tendsto δs atTop (𝓝[>] (0 : ℝ)))
    (hx : Tendsto xs atTop (𝓝 x)) (hsum : ∀ n, (∑ i, xs n i) = 0)
    {Xs : ℕ → Points 7}
    (hcap : ∀ n, capMin (softExp (sevenThreshold + ρs n * δs n)) (codeM + δs n) (Xs n))
    (hshape : ∀ n, shape (Xs n) = shape (gapPoints (codeM + δs n) (δs n • xs n))) :
    (sevenK + ρ * sevenAs) / 6 * gapSquare x +
        sevenCoef 3 sevenThreshold codeM / 2 * gapProduct x ≤ 0 ∧
      (sevenK + ρ * sevenAs) / 6 * gapSquare x +
        sevenCoef 3 sevenThreshold codeM / 2 * gapProduct x ≤
      (sevenK + ρ * sevenAs) / 6 * gapSquare (M527Work.idealVertex sevenL 0) +
        sevenCoef 3 sevenThreshold codeM / 2 * gapProduct (M527Work.idealVertex sevenL 0) := by
  let sseq : ℕ → ℝ := fun n => sevenThreshold + ρs n * δs n
  let mseq : ℕ → ℝ := fun n => codeM + δs n
  let Lseq : ℕ → ℝ := fun n =>
    (Energy (dot (softExp (sseq n))) (gapPoints (mseq n) (δs n • xs n)) -
      Energy (dot (softExp (sseq n))) (center (mseq n))) / (δs n) ^ 3
  let Vseq : ℕ → ℝ := fun n =>
    (Energy (dot (softExp (sseq n))) (gapPoints (mseq n) (M527Work.vertexGaps (δs n))) -
      Energy (dot (softExp (sseq n))) (center (mseq n))) / (δs n) ^ 3
  have hLlim := energy_expansion_seq hM523 hρ hδ hx hsum
  have hVlim := vertex_gap_energy_seq hM523 hρ hδ
  have hδpos : ∀ᶠ n in atTop, 0 < δs n := hδ.eventually self_mem_nhdsWithin
  have hm_small : ∀ᶠ n in atTop, δs n < 1 / 4 - codeM := by
    have hpos : 0 < 1 / 4 - codeM := sub_pos.mpr codeM_quarter
    exact hδ.eventually (nhdsWithin_le_nhds (Iio_mem_nhds hpos))
  have hvcap : ∀ᶠ n in atTop,
      Configuration (gapPoints (codeM + δs n) (M527Work.vertexGaps (δs n))) ∧
        MaxLe (gapPoints (codeM + δs n) (M527Work.vertexGaps (δs n))) (codeM + δs n) :=
    hδ.eventually M527Work.vertex_true_cap
  have hEcenter_le : ∀ᶠ n in atTop, Lseq n ≤ 0 := by
    filter_upwards [hδpos, hm_small] with n hδn hmn
    have hmcode : codeM ≤ mseq n := by dsimp [mseq]; linarith
    have hmq : mseq n < 1 / 4 := by dsimp [mseq]; linarith
    have hcfgC : Configuration (center (mseq n)) :=
      configOfCap (center_units (codeM_pos.trans_le hmcode) hmq) (center_cap hmcode hmq)
        (by linarith)
    have hcapC : MaxLe (center (mseq n)) (mseq n) := center_cap hmcode hmq
    have hle := (hcap n).2.2 (center (mseq n)) hcfgC hcapC
    have heq := M526Work.energy_eq_of_shape (hshape n) (softExp (sseq n))
    have hden : 0 < (δs n) ^ 3 := pow_pos hδn 3
    have hsub : Energy (dot (softExp (sseq n))) (gapPoints (mseq n) (δs n • xs n)) -
        Energy (dot (softExp (sseq n))) (center (mseq n)) ≤ 0 := by
      rw [← heq]
      exact sub_nonpos.mpr hle
    exact div_nonpos_of_nonpos_of_nonneg hsub hden.le
  have hEvertex_le : ∀ᶠ n in atTop, Lseq n ≤ Vseq n := by
    filter_upwards [hδpos, hvcap] with n hδn hvert
    have hle := (hcap n).2.2 (gapPoints (mseq n) (M527Work.vertexGaps (δs n)))
      hvert.1 hvert.2
    have heq := M526Work.energy_eq_of_shape (hshape n) (softExp (sseq n))
    have hden : 0 < (δs n) ^ 3 := pow_pos hδn 3
    have hsub : Energy (dot (softExp (sseq n))) (gapPoints (mseq n) (δs n • xs n)) -
        Energy (dot (softExp (sseq n))) (center (mseq n)) ≤
        Energy (dot (softExp (sseq n))) (gapPoints (mseq n) (M527Work.vertexGaps (δs n))) -
        Energy (dot (softExp (sseq n))) (center (mseq n)) := by
      rw [← heq]
      linarith
    exact div_le_div_of_nonneg_right hsub hden.le
  have h0 : (sevenK + ρ * sevenAs) / 6 * gapSquare x +
      sevenCoef 3 sevenThreshold codeM / 2 * gapProduct x ≤ 0 :=
    le_of_tendsto hLlim hEcenter_le
  have hv : (sevenK + ρ * sevenAs) / 6 * gapSquare x +
      sevenCoef 3 sevenThreshold codeM / 2 * gapProduct x ≤
      (sevenK + ρ * sevenAs) / 6 * gapSquare (M527Work.idealVertex sevenL 0) +
        sevenCoef 3 sevenThreshold codeM / 2 * gapProduct (M527Work.idealVertex sevenL 0) := by
    have hdiff := hLlim.sub hVlim
    have hle : (sevenK + ρ * sevenAs) / 6 * gapSquare x +
        sevenCoef 3 sevenThreshold codeM / 2 * gapProduct x -
        ((sevenK + ρ * sevenAs) / 6 * gapSquare (M527Work.idealVertex sevenL 0) +
          sevenCoef 3 sevenThreshold codeM / 2 * gapProduct (M527Work.idealVertex sevenL 0)) ≤ 0 :=
      le_of_tendsto hdiff (hEvertex_le.mono fun n hn => sub_nonpos.mpr hn)
    linarith
  exact ⟨h0, hv⟩

end Sphere.Proofs.M528Work

namespace Sphere.Proofs.M528Work

open Sphere Sphere.Tasks Sphere.Proofs.M526Work Filter

/-- Uniform center exclusivity in the right part of the critical window:
above the transition point `ρL`, every cap-minimal configuration has
normalized gap tending to `0`. -/
theorem uniform_capMin_center_right (hM518 : M518) (hM520 : M520) (hM521 : M521)
    (hM523 : M523) (hM524 : M524) (hM525 : M525)
    {ρL ρU : ℝ} (hL : sevenL * sevenCoef 3 sevenThreshold codeM <
      sevenK + ρL * sevenAs) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∀ ρ ∈ Set.Icc ρL ρU, ∀ X : Points 7,
        capMin (softExp (sevenThreshold + ρ * δ)) (codeM + δ) X →
          ∃ z : Vec 3, (∑ i, z i) = 0 ∧ ‖z‖ ≤ C * δ ∧
            shape X = shape (gapPoints (codeM + δ) z) ∧ ‖δ⁻¹ • z‖ < ε := by
  have hs7pos : 0 < sevenThreshold := sevenThreshold_pos hM523
  obtain ⟨C, hC, hloc⟩ := M522.uniform_capMin_localization hM518 hM520 hM521
    (sMin := sevenThreshold / 2) (sMax := 2 * sevenThreshold)
    (by positivity) (by linarith)
  refine ⟨C, hC, fun ε hε => ?_⟩
  by_contra hbad
  rw [Filter.not_eventually] at hbad
  let Mρ : ℝ := max |ρL| |ρU|
  have hMρnn : 0 ≤ Mρ := le_trans (abs_nonneg _) (le_max_left _ _)
  have hsmall2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < sevenThreshold / (2 * (Mρ + 1)) := by
    have hM1 : 0 < Mρ + 1 := by linarith
    exact nhdsWithin_le_nhds (Iio_mem_nhds (div_pos hs7pos (by positivity)))
  have hsmall1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < 1 / 4 - codeM := by
    exact nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr codeM_quarter))
  have hvcap : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      Configuration (gapPoints (codeM + δ) (M527Work.vertexGaps δ)) ∧
        MaxLe (gapPoints (codeM + δ) (M527Work.vertexGaps δ)) (codeM + δ) :=
    M527Work.vertex_true_cap
  have hgood : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      0 < δ ∧ δ < 1 / 4 - codeM ∧
      (∀ ρ ∈ Set.Icc ρL ρU,
        sevenThreshold + ρ * δ ∈ Set.Icc (sevenThreshold / 2) (2 * sevenThreshold)) ∧
      (Configuration (gapPoints (codeM + δ) (M527Work.vertexGaps δ)) ∧
        MaxLe (gapPoints (codeM + δ) (M527Work.vertexGaps δ)) (codeM + δ)) ∧
      (∀ s ∈ Set.Icc (sevenThreshold / 2) (2 * sevenThreshold), ∀ X : Points 7,
        capMin (softExp s) (codeM + δ) X →
          ∃ z : Vec 3, (∑ i, z i) = 0 ∧ ‖z‖ ≤ C * δ ∧
            shape X = shape (gapPoints (codeM + δ) z)) := by
    filter_upwards [self_mem_nhdsWithin, hsmall1, hsmall2, hvcap, hloc]
      with δ hδpos hδ1 hδ2 hvert hlocδ
    refine ⟨hδpos, hδ1, ?_, hvert, hlocδ⟩
    intro ρ hρ
    have hρabs : |ρ| ≤ Mρ := by
      refine abs_le.mpr ⟨?_, ?_⟩
      · have := neg_abs_le ρL
        have h2 : |ρL| ≤ Mρ := le_max_left _ _
        linarith [hρ.1]
      · have := le_abs_self ρU
        have h3 : |ρU| ≤ Mρ := le_max_right _ _
        linarith [hρ.2]
    have hδpos' : 0 < δ := hδpos
    have hprod : |ρ * δ| ≤ Mρ * δ := by
      rw [abs_mul, abs_of_pos hδpos']
      exact mul_le_mul_of_nonneg_right hρabs hδpos'.le
    have hsmall : Mρ * δ < sevenThreshold / 2 := by
      have hM1 : 0 < Mρ + 1 := by linarith
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (Mρ + 1))).mp hδ2
      nlinarith [hMρnn, hδpos', this]
    have hlt : ρ * δ < sevenThreshold / 2 :=
      lt_of_le_of_lt (le_abs_self _ |>.trans hprod) hsmall
    have hgt : -(sevenThreshold / 2) < ρ * δ := by
      have := (abs_le.mp hprod).1
      linarith
    constructor <;> linarith
  have hfreq := hbad.and_eventually hgood
  obtain ⟨δs, hδtend, hseq⟩ := Filter.exists_seq_forall_of_frequently hfreq
  have hchoose : ∀ n, ∃ ρ ∈ Set.Icc ρL ρU, ∃ X : Points 7,
      capMin (softExp (sevenThreshold + ρ * δs n)) (codeM + δs n) X ∧
      ∀ z : Vec 3, (∑ i, z i) = 0 → ‖z‖ ≤ C * δs n →
        shape X = shape (gapPoints (codeM + δs n) z) →
        ε ≤ ‖(δs n)⁻¹ • z‖ := by
    intro n
    have hnot := (hseq n).1
    simp only [not_forall, not_exists, not_and, not_lt] at hnot
    simpa only [exists_prop] using hnot
  choose ρs hρs Xs hcap hno using hchoose
  have hzs_ex : ∀ n, ∃ z : Vec 3, (∑ i, z i) = 0 ∧ ‖z‖ ≤ C * δs n ∧
      shape (Xs n) = shape (gapPoints (codeM + δs n) z) := by
    intro n
    have hG := (hseq n).2
    exact hG.2.2.2.2 _ (hG.2.2.1 (ρs n) (hρs n)) (Xs n) (hcap n)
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
  have hxs_no : ∀ n, ε ≤ ‖xs n‖ := by
    intro n
    have h := hno n (zs n) (hzs_sum n) (hzs_norm n) (hzs_shape n)
    simpa only [xs] using h
  let pts : ℕ → ℝ × Vec 3 := fun n => (ρs n, xs n)
  have hmem : ∀ n, pts n ∈ Set.Icc ρL ρU ×ˢ Metric.closedBall (0 : Vec 3) C := by
    intro n
    refine ⟨hρs n, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hxs_norm n
  have hcompact : IsCompact (Set.Icc ρL ρU ×ˢ Metric.closedBall (0 : Vec 3) C) :=
    isCompact_Icc.prod (isCompact_closedBall 0 C)
  obtain ⟨⟨ρ, x⟩, hρx, ψ, hψ, hlim⟩ := hcompact.tendsto_subseq hmem
  have hlim' : Tendsto (pts ∘ ψ) atTop (𝓝 ρ ×ˢ 𝓝 x) := by
    simpa only [nhds_prod_eq] using hlim
  have hρlim : Tendsto (fun n => ρs (ψ n)) atTop (𝓝 ρ) := by
    simpa [pts, Function.comp_def] using tendsto_fst.comp hlim'
  have hxlim : Tendsto (fun n => xs (ψ n)) atTop (𝓝 x) := by
    simpa [pts, Function.comp_def] using tendsto_snd.comp hlim'
  have hδlim : Tendsto (fun n => δs (ψ n)) atTop (𝓝[>] (0 : ℝ)) :=
    hδtend.comp hψ.tendsto_atTop
  have hρmem : ρ ∈ Set.Icc ρL ρU := hρx.1
  -- sum, triangle bound of the limit
  have hxsum : (∑ i, x i) = 0 := by
    have hlimsum : Tendsto (fun n => ∑ i, xs (ψ n) i) atTop (𝓝 (∑ i, x i)) :=
      tendsto_finsetSum Finset.univ fun i _ =>
        ((continuous_apply i).continuousAt.tendsto).comp hxlim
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
  -- shape equality for the subsequence
  have hshape_seq : ∀ n,
      shape (Xs (ψ n)) = shape (gapPoints (codeM + δs (ψ n)) (δs (ψ n) • xs (ψ n))) := by
    intro n
    have hδn : 0 < δs (ψ n) := (hseq (ψ n)).2.1
    have he : δs (ψ n) • xs (ψ n) = zs (ψ n) := by
      simp only [xs, smul_smul, mul_inv_cancel₀ hδn.ne', one_smul]
    rw [he]
    exact hzs_shape (ψ n)
  have hineq := capMin_limit_energy_ineq hM523 hM524 hρlim hδlim hxlim
    (fun n => hxs_sum (ψ n)) (fun n => hcap (ψ n)) hshape_seq
  have hB0pos : 0 < sevenCoef 3 sevenThreshold codeM :=
    (threshold_coeff_margin hM523 hM524).2.1
  have hLpos : 0 < sevenL := M527Work.sevenL_pos
  have hKLB : sevenL * sevenCoef 3 sevenThreshold codeM <
      sevenK + ρ * sevenAs := by
    have hAs := sevenAs_pos hM523
    have hρge : ρL ≤ ρ := hρmem.1
    have : sevenK + ρL * sevenAs ≤ sevenK + ρ * sevenAs := by
      nlinarith
    linarith
  have hx0 : x = 0 :=
    m525_eq_zero_of_gt hM525 hLpos hB0pos hKLB hxsum hxcap hineq.1 hineq.2
  have hsmall : ∀ᶠ n in atTop, ‖xs (ψ n)‖ < ε := by
    have hcont : Tendsto (fun n => ‖xs (ψ n)‖) atTop (𝓝 ‖x‖) :=
      continuous_norm.continuousAt.tendsto.comp hxlim
    rw [hx0, norm_zero] at hcont
    exact hcont.eventually (Iio_mem_nhds hε)
  obtain ⟨n, hn⟩ := hsmall.exists
  linarith [hxs_no (ψ n)]

end Sphere.Proofs.M528Work

namespace Sphere.Proofs.M528Work

open Sphere Sphere.Tasks Sphere.Proofs.M526Work Filter

/-- Uniform vertex exclusivity in the left part of the critical window:
below the transition point `ρU`, every cap-minimal configuration has
normalized gap tending to one of the three ideal vertices. -/
theorem uniform_capMin_vertex_left (hM518 : M518) (hM520 : M520) (hM521 : M521)
    (hM523 : M523) (hM524 : M524) (hM525 : M525)
    {ρL ρU : ℝ} (hU : sevenK + ρU * sevenAs <
      sevenL * sevenCoef 3 sevenThreshold codeM) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∀ ρ ∈ Set.Icc ρL ρU, ∀ X : Points 7,
        capMin (softExp (sevenThreshold + ρ * δ)) (codeM + δ) X →
          ∃ z : Vec 3, (∑ i, z i) = 0 ∧ ‖z‖ ≤ C * δ ∧
            shape X = shape (gapPoints (codeM + δ) z) ∧
            ∃ i : Fin 3, ‖δ⁻¹ • z - M527Work.idealVertex sevenL i‖ < ε := by
  have hs7pos : 0 < sevenThreshold := sevenThreshold_pos hM523
  obtain ⟨C, hC, hloc⟩ := M522.uniform_capMin_localization hM518 hM520 hM521
    (sMin := sevenThreshold / 2) (sMax := 2 * sevenThreshold)
    (by positivity) (by linarith)
  refine ⟨C, hC, fun ε hε => ?_⟩
  by_contra hbad
  rw [Filter.not_eventually] at hbad
  let Mρ : ℝ := max |ρL| |ρU|
  have hMρnn : 0 ≤ Mρ := le_trans (abs_nonneg _) (le_max_left _ _)
  have hsmall2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < sevenThreshold / (2 * (Mρ + 1)) := by
    have hM1 : 0 < Mρ + 1 := by linarith
    exact nhdsWithin_le_nhds (Iio_mem_nhds (div_pos hs7pos (by positivity)))
  have hsmall1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < 1 / 4 - codeM := by
    exact nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr codeM_quarter))
  have hvcap : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      Configuration (gapPoints (codeM + δ) (M527Work.vertexGaps δ)) ∧
        MaxLe (gapPoints (codeM + δ) (M527Work.vertexGaps δ)) (codeM + δ) :=
    M527Work.vertex_true_cap
  have hgood : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      0 < δ ∧ δ < 1 / 4 - codeM ∧
      (∀ ρ ∈ Set.Icc ρL ρU,
        sevenThreshold + ρ * δ ∈ Set.Icc (sevenThreshold / 2) (2 * sevenThreshold)) ∧
      (Configuration (gapPoints (codeM + δ) (M527Work.vertexGaps δ)) ∧
        MaxLe (gapPoints (codeM + δ) (M527Work.vertexGaps δ)) (codeM + δ)) ∧
      (∀ s ∈ Set.Icc (sevenThreshold / 2) (2 * sevenThreshold), ∀ X : Points 7,
        capMin (softExp s) (codeM + δ) X →
          ∃ z : Vec 3, (∑ i, z i) = 0 ∧ ‖z‖ ≤ C * δ ∧
            shape X = shape (gapPoints (codeM + δ) z)) := by
    filter_upwards [self_mem_nhdsWithin, hsmall1, hsmall2, hvcap, hloc]
      with δ hδpos hδ1 hδ2 hvert hlocδ
    refine ⟨hδpos, hδ1, ?_, hvert, hlocδ⟩
    intro ρ hρ
    have hρabs : |ρ| ≤ Mρ := by
      refine abs_le.mpr ⟨?_, ?_⟩
      · have := neg_abs_le ρL
        have h2 : |ρL| ≤ Mρ := le_max_left _ _
        linarith [hρ.1]
      · have := le_abs_self ρU
        have h3 : |ρU| ≤ Mρ := le_max_right _ _
        linarith [hρ.2]
    have hδpos' : 0 < δ := hδpos
    have hprod : |ρ * δ| ≤ Mρ * δ := by
      rw [abs_mul, abs_of_pos hδpos']
      exact mul_le_mul_of_nonneg_right hρabs hδpos'.le
    have hsmall : Mρ * δ < sevenThreshold / 2 := by
      have hM1 : 0 < Mρ + 1 := by linarith
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (Mρ + 1))).mp hδ2
      nlinarith [hMρnn, hδpos', this]
    have hlt : ρ * δ < sevenThreshold / 2 :=
      lt_of_le_of_lt (le_abs_self _ |>.trans hprod) hsmall
    have hgt : -(sevenThreshold / 2) < ρ * δ := by
      have := (abs_le.mp hprod).1
      linarith
    constructor <;> linarith
  have hfreq := hbad.and_eventually hgood
  obtain ⟨δs, hδtend, hseq⟩ := Filter.exists_seq_forall_of_frequently hfreq
  have hchoose : ∀ n, ∃ ρ ∈ Set.Icc ρL ρU, ∃ X : Points 7,
      capMin (softExp (sevenThreshold + ρ * δs n)) (codeM + δs n) X ∧
      ∀ z : Vec 3, (∑ i, z i) = 0 → ‖z‖ ≤ C * δs n →
        shape X = shape (gapPoints (codeM + δs n) z) →
        ∀ i : Fin 3, ε ≤ ‖(δs n)⁻¹ • z - M527Work.idealVertex sevenL i‖ := by
    intro n
    have hnot := (hseq n).1
    simp only [not_forall, not_exists, not_and, not_lt] at hnot
    simpa only [exists_prop] using hnot
  choose ρs hρs Xs hcap hno using hchoose
  have hzs_ex : ∀ n, ∃ z : Vec 3, (∑ i, z i) = 0 ∧ ‖z‖ ≤ C * δs n ∧
      shape (Xs n) = shape (gapPoints (codeM + δs n) z) := by
    intro n
    have hG := (hseq n).2
    exact hG.2.2.2.2 _ (hG.2.2.1 (ρs n) (hρs n)) (Xs n) (hcap n)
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
  have hxs_no : ∀ n, ∀ i : Fin 3,
      ε ≤ ‖xs n - M527Work.idealVertex sevenL i‖ := by
    intro n i
    have h := hno n (zs n) (hzs_sum n) (hzs_norm n) (hzs_shape n) i
    simpa only [xs] using h
  let pts : ℕ → ℝ × Vec 3 := fun n => (ρs n, xs n)
  have hmem : ∀ n, pts n ∈ Set.Icc ρL ρU ×ˢ Metric.closedBall (0 : Vec 3) C := by
    intro n
    refine ⟨hρs n, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hxs_norm n
  have hcompact : IsCompact (Set.Icc ρL ρU ×ˢ Metric.closedBall (0 : Vec 3) C) :=
    isCompact_Icc.prod (isCompact_closedBall 0 C)
  obtain ⟨⟨ρ, x⟩, hρx, ψ, hψ, hlim⟩ := hcompact.tendsto_subseq hmem
  have hlim' : Tendsto (pts ∘ ψ) atTop (𝓝 ρ ×ˢ 𝓝 x) := by
    simpa only [nhds_prod_eq] using hlim
  have hρlim : Tendsto (fun n => ρs (ψ n)) atTop (𝓝 ρ) := by
    simpa [pts, Function.comp_def] using tendsto_fst.comp hlim'
  have hxlim : Tendsto (fun n => xs (ψ n)) atTop (𝓝 x) := by
    simpa [pts, Function.comp_def] using tendsto_snd.comp hlim'
  have hδlim : Tendsto (fun n => δs (ψ n)) atTop (𝓝[>] (0 : ℝ)) :=
    hδtend.comp hψ.tendsto_atTop
  have hρmem : ρ ∈ Set.Icc ρL ρU := hρx.1
  -- sum, triangle bound of the limit
  have hxsum : (∑ i, x i) = 0 := by
    have hlimsum : Tendsto (fun n => ∑ i, xs (ψ n) i) atTop (𝓝 (∑ i, x i)) :=
      tendsto_finsetSum Finset.univ fun i _ =>
        ((continuous_apply i).continuousAt.tendsto).comp hxlim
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
  -- shape equality for the subsequence
  have hshape_seq : ∀ n,
      shape (Xs (ψ n)) = shape (gapPoints (codeM + δs (ψ n)) (δs (ψ n) • xs (ψ n))) := by
    intro n
    have hδn : 0 < δs (ψ n) := (hseq (ψ n)).2.1
    have he : δs (ψ n) • xs (ψ n) = zs (ψ n) := by
      simp only [xs, smul_smul, mul_inv_cancel₀ hδn.ne', one_smul]
    rw [he]
    exact hzs_shape (ψ n)
  have hineq := capMin_limit_energy_ineq hM523 hM524 hρlim hδlim hxlim
    (fun n => hxs_sum (ψ n)) (fun n => hcap (ψ n)) hshape_seq
  have hB0pos : 0 < sevenCoef 3 sevenThreshold codeM :=
    (threshold_coeff_margin hM523 hM524).2.1
  have hLpos : 0 < sevenL := M527Work.sevenL_pos
  have hKLB : sevenK + ρ * sevenAs <
      sevenL * sevenCoef 3 sevenThreshold codeM := by
    have hAs := sevenAs_pos hM523
    have hρle : ρ ≤ ρU := hρmem.2
    have : sevenK + ρ * sevenAs ≤ sevenK + ρU * sevenAs := by
      nlinarith
    linarith
  have hvtx := m525_eq_vertex_of_lt hM525 hLpos hB0pos hKLB hxsum hxcap hineq.1 hineq.2
  rcases hvtx with ⟨i, hi⟩
  have hsmall : ∀ᶠ n in atTop,
      ‖xs (ψ n) - M527Work.idealVertex sevenL i‖ < ε := by
    have hcont : Tendsto (fun n => ‖xs (ψ n) - M527Work.idealVertex sevenL i‖) atTop
        (𝓝 ‖x - M527Work.idealVertex sevenL i‖) :=
      (continuous_norm.comp (continuous_id.sub continuous_const)).continuousAt.tendsto.comp hxlim
    rw [hi, sub_self, norm_zero] at hcont
    exact hcont.eventually (Iio_mem_nhds hε)
  obtain ⟨n, hn⟩ := hsmall.exists
  linarith [hxs_no (ψ n) i]

end Sphere.Proofs.M528Work
