import SphereTasks.Part5
import SphereWork.M528.M5.AssembleFinal
import SphereWork.M528.D1.UniformMinBridge
import SphereWork.M528.D1.SingleBranch
import SphereWork.M528.M2CriticalWindow
import SphereWork.M528.Support.M501
import SphereWork.M528.Support.M110
import SphereWork.M528.Support.M129
import SphereWork.M528.Support.M130
import SphereWork.M528.M101Aux
import SphereWork.M528.M102Aux
import SphereWork.M528.M1GroupOrder
import SphereWork.M528.M1CenterType
import SphereWork.M528.BranchTypes
import SphereWork.M528.M526.Center
import SphereWork.M528.M527.VertexCap
import SphereWork.M528.Endpoint
import SphereWork.M528.FiniteH
import SphereWork.M528.Classification

noncomputable section
set_option maxHeartbeats 4000000
open scoped RealInnerProductSpace BigOperators Topology
open Filter Topology

namespace Sphere.Proofs.M528Work.M8

open Sphere Sphere.Tasks
open Sphere.Proofs.M528Work

/-- Centre-branch annulus energy gap (explicit form of `hgap_c` in
`M5.uniform_local_type_branches_proved`). -/
def GapC (c : ℝ) (hM523 : M523) (hM524 : M524) : Prop :=
  ∃ κg > 0, ∃ δ3 > 0, ∀ δ, 0 < δ → δ < δ3 → ∀ r0 > 0, r0 ≤ κg * δ →
    ∃ H0 : ℝ, ∀ H ≥ H0,
      ∀ s ∈ Set.Icc (sevenThreshold + (sevenRho0 hM523 hM524 - 1) * δ)
        (sevenThreshold + (sevenRho0 hM523 hM524 + 1) * δ),
      ∀ Y : Points 7, Configuration Y →
      r0 ≤ dist (shape Y) (shape (Sphere.Proofs.M526Work.center (codeM + δ))) →
      dist (shape Y) (shape (Sphere.Proofs.M526Work.center (codeM + δ))) ≤ κg * δ →
      M3P.EH (softExp s) (codeM + δ) c H (Sphere.Proofs.M526Work.center (codeM + δ)) <
        M3P.EH (softExp s) (codeM + δ) c H Y

/-- Vertex-branch annulus energy gap (explicit form of `hgap_v`). -/
def GapV (c : ℝ) (hM523 : M523) (hM524 : M524) : Prop :=
  ∃ κg > 0, ∃ δ3 > 0, ∀ δ, 0 < δ → δ < δ3 → ∀ r0 > 0, r0 ≤ κg * δ →
    ∃ H0 : ℝ, ∀ H ≥ H0,
      ∀ s ∈ Set.Icc (sevenThreshold + (sevenRho0 hM523 hM524 - 1) * δ)
        (sevenThreshold + (sevenRho0 hM523 hM524 + 1) * δ),
      ∀ Y : Points 7, Configuration Y →
      r0 ≤ dist (shape Y) (shape (gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ)))) →
      dist (shape Y) (shape (gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ)))) ≤ κg * δ →
      M3P.EH (softExp s) (codeM + δ) c H
          (gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ))) <
        M3P.EH (softExp s) (codeM + δ) c H Y

/-- The conclusion of `D1.uniform_local_type_branches` as a standalone
proposition (uniform local type preservation on the moving critical window). -/
def LocalTypeInterface (c : ℝ) (hM523 : M523) (hM524 : M524) : Prop :=
  ∃ κ > 0, ∃ δ0 > 0, ∀ δ, 0 < δ → δ < δ0 →
    let ρ0 := sevenRho0 hM523 hM524
    let s1 := sevenThreshold + (ρ0 - 1) * δ
    let s2 := sevenThreshold + (ρ0 + 1) * δ
    let Zc := Sphere.Proofs.M526Work.center (codeM + δ)
    let Zv := gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ))
    ∃ H0 : ℝ, ∀ H ≥ H0, ∀ s ∈ Set.Icc s1 s2, ∀ Y : Points 7,
      Minimum (dot (cappedPot (softExp s) (codeM + δ) c H)) Y →
        (dist (shape Y) (shape Zc) < κ * δ → HasType Y C3v [1, 3, 3]) ∧
        (dist (shape Y) (shape Zv) < κ * δ → HasType Y Cs [1, 1, 1, 2, 2])

/-- The exact statement of `D1.uniform_local_type_branches`, derived from the two
annulus energy gaps via the `M5` assembly. -/
theorem uniform_local_type_branches_of_gaps
    (hM501 : M501) (hM509 : M509) (hM512 : M512)
    (hM518 : M518) (hM520 : M520) (hM521 : M521)
    (hM523 : M523) (hM524 : M524) (hM525 : M525)
    {c : ℝ} (hc : 0 < c)
    (hgap_c : GapC c hM523 hM524) (hgap_v : GapV c hM523 hM524) :
    LocalTypeInterface c hM523 hM524 :=
  M5.uniform_local_type_branches_proved hM501 hM509 hM512 hM518 hM520 hM521
    hM523 hM524 hM525 hc hgap_c hgap_v

/-- `M528` from any proof of the uniform local type interface and the eleven
task hypotheses. -/
theorem verifiedM528_of_local
    (hlocal_uniform : ∀ (hM523 : M523) (hM524 : M524) {c : ℝ}, 0 < c →
      LocalTypeInterface c hM523 hM524)
    (hM507 : M507) (hM509 : M509) (hM512 : M512)
    (hM518 : M518) (hM520 : M520) (hM521 : M521)
    (hM523 : M523) (hM524 : M524) (hM525 : M525)
    (hM526 : M526) (hM527 : M527) : M528 := by
  intro c hc
  have hM501 : M501 := verifiedM501 verifiedM101 verifiedM102
    (verifiedM110 verifiedM101 verifiedM102) (verifiedM130 verifiedM129)
  obtain ⟨κ, hκpos, δtype, hδtypepos, hlocal⟩ :=
    hlocal_uniform hM523 hM524 hc
  let ρ0 : ℝ := sevenRho0 hM523 hM524
  let ρL : ℝ := ρ0 - 1
  let ρR : ℝ := ρ0 + 1
  let s1 : ℝ → ℝ := fun δ => sevenThreshold + ρL * δ
  let s2 : ℝ → ℝ := fun δ => sevenThreshold + ρR * δ
  have hs7pos : 0 < sevenThreshold := sevenThreshold_pos hM523
  have hAspos : 0 < sevenAs := sevenAs_pos hM523
  have hB0pos : 0 < sevenCoef 3 sevenThreshold codeM := by
    have hspec := hM523.2.2.2 sevenThreshold hs7pos
    have hz := (hspec.2.1).mpr rfl
    linarith [hspec.2.2]
  have hρ0eq : sevenK + ρ0 * sevenAs = sevenL * sevenCoef 3 sevenThreshold codeM := by
    have h := sevenRho0_spec hM523 hM524
    dsimp [ρ0]
    unfold sevenXi at h
    unfold sevenK
    linarith
  have hUleft : sevenK + (ρ0 - 1) * sevenAs < sevenL * sevenCoef 3 sevenThreshold codeM := by
    nlinarith [hρ0eq, hAspos]
  have hLright : sevenL * sevenCoef 3 sevenThreshold codeM < sevenK + (ρ0 + 1) * sevenAs := by
    nlinarith [hρ0eq, hAspos]
  obtain ⟨C0, hC0pos, hclass⟩ :=
    uniform_capMin_near hM518 hM520 hM521 hM523 hM524 hM525
      (rho1 := ρL) (rho2 := ρR) (by dsimp [ρL, ρR]; linarith)
  obtain ⟨Cv, hCvpos, hvertleft⟩ :=
    uniform_capMin_vertex_left hM518 hM520 hM521 hM523 hM524 hM525
      (ρL := ρL) (ρU := ρL) (by simpa [ρL] using hUleft)
  obtain ⟨Cc, hCcpos, hcenterright⟩ :=
    uniform_capMin_center_right hM518 hM520 hM521 hM523 hM524 hM525
      (ρL := ρR) (ρU := ρR) (by simpa [ρR] using hLright)
  let Lx : ℝ := C0 + Cv + Cc + 1
  have hLxpos : 0 < Lx := by
    dsimp [Lx]; linarith [hC0pos, hCvpos, hCcpos]
  have hC0le : C0 ≤ Lx := by dsimp [Lx]; linarith [hCvpos, hCcpos]
  have hCvle : Cv ≤ Lx := by dsimp [Lx]; linarith [hC0pos, hCcpos]
  have hCcle : Cc ≤ Lx := by dsimp [Lx]; linarith [hC0pos, hCvpos]
  let εg : ℝ := min (1 / 2) (κ / 4000)
  have hεgpos : 0 < εg := lt_min (by norm_num) (div_pos hκpos (by norm_num))
  have hεg400 : 400 * εg < κ / 4 := by
    have hle : εg ≤ κ / 4000 := min_le_right _ _
    nlinarith [hκpos, hle]
  have hεg800 : 800 * εg < κ / 4 := by
    have hle : εg ≤ κ / 4000 := min_le_right _ _
    nlinarith [hκpos, hle]
  -- eventual smallness of δ
  have hvg_norm_ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ‖M527Work.vertexGaps δ‖ ≤ 1 / 1000 := by
    have hbound : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        2 * (sevenL + 1) * δ < 1 / 1000 := by
      have hpos : 0 < (1 / 1000 : ℝ) / (2 * (sevenL + 1)) := by
        have := M527Work.sevenL_pos; positivity
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hpos)] with δ hδ
      have hδ' : δ < (1 / 1000) / (2 * (sevenL + 1)) := hδ
      rw [lt_div_iff₀ (by have := M527Work.sevenL_pos; positivity)] at hδ'
      linarith
    filter_upwards [M527Work.vertexGap_norm_control, hbound] with δ h1 h2
    linarith
  have hvg_close_ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ‖δ⁻¹ • M527Work.vertexGaps δ - M527Work.idealVertex sevenL 0‖ ≤ εg := by
    have := inv_vertexGaps_tendsto.eventually
      (Metric.ball_mem_nhds (M527Work.idealVertex sevenL 0) hεgpos)
    filter_upwards [this] with δ hδ
    exact le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hδ)
  have hbase : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      0 < δ ∧ δ < δtype ∧ δ < 1 / 4 - codeM ∧
        δ * Lx ≤ 1 / 1000 ∧ ‖M527Work.vertexGaps δ‖ ≤ 1 / 1000 ∧
        ‖δ⁻¹ • M527Work.vertexGaps δ - M527Work.idealVertex sevenL 0‖ ≤ εg ∧
        0 < s1 δ ∧ 0 < s2 δ ∧
        (Configuration (gapPoints (codeM + δ) (M527Work.vertexGaps δ)) ∧
          MaxLe (gapPoints (codeM + δ) (M527Work.vertexGaps δ)) (codeM + δ)) := by
    have hδtype : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < δtype :=
      nhdsWithin_le_nhds (Iio_mem_nhds hδtypepos)
    have hδq : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < 1 / 4 - codeM :=
      nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr Sphere.Proofs.M526Work.codeM_quarter))
    have hδC0 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ * Lx ≤ 1 / 1000 := by
      have hpos : 0 < (1 / 1000 : ℝ) / (Lx + 1) := by positivity
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hpos)] with δ hδ
      have hδ' : δ < (1 / 1000) / (Lx + 1) := hδ
      rw [lt_div_iff₀ (by linarith [hLxpos])] at hδ'
      nlinarith [hLxpos]
    let R : ℝ := |ρL| + |ρR| + 1
    have hRpos : 0 < R := by dsimp [R]; positivity
    have hδs : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < sevenThreshold / (2 * R) :=
      nhdsWithin_le_nhds (Iio_mem_nhds (div_pos hs7pos (by positivity)))
    filter_upwards [self_mem_nhdsWithin, hδtype, hδq, hδC0, hvg_norm_ev, hvg_close_ev,
      M527Work.vertex_true_cap, hδs] with δ hδpos h1 h2 h3 h4 h5 h6 hδsmall
    have hρLabs : |ρL| ≤ R := by
      dsimp [R]; linarith [abs_nonneg ρR]
    have hρRabs : |ρR| ≤ R := by
      dsimp [R]; linarith [abs_nonneg ρL]
    have hs1 : 0 < s1 δ := by
      dsimp [s1]
      have hle : |ρL| * δ < sevenThreshold / 2 := by
        have hlt := (lt_div_iff₀ (by positivity : 0 < 2 * R)).mp hδsmall
        have := mul_le_mul_of_nonneg_right hρLabs hδpos.le
        nlinarith
      have hρlow : -(|ρL| * δ) ≤ ρL * δ := by
        calc -(|ρL| * δ) = -|ρL| * δ := by ring
          _ ≤ ρL * δ := mul_le_mul_of_nonneg_right (neg_abs_le ρL) hδpos.le
      linarith
    have hs2 : 0 < s2 δ := by
      dsimp [s2]
      have hle : |ρR| * δ < sevenThreshold / 2 := by
        have hlt := (lt_div_iff₀ (by positivity : 0 < 2 * R)).mp hδsmall
        have := mul_le_mul_of_nonneg_right hρRabs hδpos.le
        nlinarith
      have hρlow : -(|ρR| * δ) ≤ ρR * δ := by
        calc -(|ρR| * δ) = -|ρR| * δ := by ring
          _ ≤ ρR * δ := mul_le_mul_of_nonneg_right (neg_abs_le ρR) hδpos.le
      linarith
    exact ⟨hδpos, h1, h2, h3, h4, h5, hs1, hs2, h6⟩
  filter_upwards [hbase, hclass εg hεgpos, hvertleft εg hεgpos, hcenterright εg hεgpos]
    with δ hδ hcl hv hcr
  obtain ⟨hδpos, hδtype, hδq, hδC0, hvg_norm, hvg_close, hs1pos, hs2pos, hvc⟩ := hδ
  have hs12 : s1 δ ≤ s2 δ := by
    dsimp [s1, s2, ρL, ρR]
    have : (0 : ℝ) < δ := hδpos
    nlinarith
  have hIccpos : ∀ s ∈ Set.Icc (s1 δ) (s2 δ), 0 < s :=
    fun s hs => lt_of_lt_of_le hs1pos hs.1
  let m : ℝ := codeM + δ
  have hm_code : codeM ≤ m := le_add_of_nonneg_right hδpos.le
  have hm_quarter : m < 1 / 4 := by dsimp [m]; linarith
  have hm_lt : m < 1 := by linarith
  let Zc : Points 7 := M526Work.center m
  let Zv : Points 7 := gapLine m (-(M527Work.vertexWidth δ))
  have hZc_cfg : Configuration Zc := center_config hm_code hm_quarter
  have hZc_cap : MaxLe Zc m := M526Work.center_cap hm_code hm_quarter
  have hZv_eq : Zv = gapPoints m (M527Work.vertexGaps δ) :=
    (M527Work.vertexGaps_line m δ).symm
  have hZv_cfg : Configuration Zv := by rw [hZv_eq]; exact hvc.1
  let r : ℝ := κ * δ / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hr2 : r / 2 = κ * δ / 4 := by dsimp [r]; ring
  have hκδpos : 0 < κ * δ := mul_pos hκpos hδpos
  -- conversion helpers
  have center_conv : ∀ (X : Points 7) (z : Vec 3),
      (∑ i, z i) = 0 → ‖z‖ ≤ Lx * δ →
      shape X = shape (gapPoints m z) → ‖δ⁻¹ • z‖ < εg →
      dist (shape X) (shape Zc) < r / 2 := by
    intro X z hzsum hznorm hzshape hx
    let x : Vec 3 := δ⁻¹ • z
    have hxnorm : ‖x‖ ≤ Lx := by
      have h1 : ‖x‖ = δ⁻¹ * ‖z‖ := by
        dsimp [x]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδpos)]
      rw [h1]
      have := mul_le_mul_of_nonneg_left hznorm (inv_pos.mpr hδpos).le
      have he : δ⁻¹ * (Lx * δ) = Lx := by field_simp [hδpos.ne']
      linarith
    have hxnormε : ‖x‖ < εg := hx
    have hzeq : z = δ • x := by
      dsimp [x]; rw [smul_smul, mul_inv_cancel₀ hδpos.ne', one_smul]
    have hδxnorm : ‖δ • x‖ ≤ 1 / 1000 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδpos]
      have h1 : δ * ‖x‖ ≤ δ * Lx := mul_le_mul_of_nonneg_left hxnorm hδpos.le
      linarith [h1, hδC0]
    have hbd := D1.gap_center_dist_le (m := m) hm_code hm_quarter hδxnorm
    have hZcdef : Zc = M526Work.center m := rfl
    rw [hzshape, hzeq]
    refine lt_of_le_of_lt hbd ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδpos, hr2]
    nlinarith [hxnormε, hεg400, hδpos, hκpos]
  have vertex_conv : ∀ (X : Points 7) (z : Vec 3),
      (∑ i, z i) = 0 → ‖z‖ ≤ Lx * δ →
      shape X = shape (gapPoints m z) → ∀ i : Fin 3,
      ‖δ⁻¹ • z - M527Work.idealVertex sevenL i‖ < εg →
      dist (shape X) (shape Zv) < r / 2 := by
    intro X z hzsum hznorm hzshape i hx
    let x : Vec 3 := δ⁻¹ • z
    have hxsum : (∑ j, x j) = 0 := by
      dsimp [x]; rw [← Finset.mul_sum, hzsum, mul_zero]
    have hxnorm : ‖x‖ ≤ Lx := by
      have h1 : ‖x‖ = δ⁻¹ * ‖z‖ := by
        dsimp [x]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδpos)]
      rw [h1]
      have := mul_le_mul_of_nonneg_left hznorm (inv_pos.mpr hδpos).le
      have he : δ⁻¹ * (Lx * δ) = Lx := by field_simp [hδpos.ne']
      linarith
    have hxi : ‖x - M527Work.idealVertex sevenL i‖ < εg := hx
    have hzeq : z = δ • x := by
      dsimp [x]; rw [smul_smul, mul_inv_cancel₀ hδpos.ne', one_smul]
    have hbd := D1.gap_vertex_dist_le (m := m) (δ := δ) (Lx := Lx)
      hm_code hm_quarter hδpos (x := x) hxsum hxnorm (by linarith [hδC0]) hvg_norm hxi.le hvg_close
    rw [hzshape, hzeq, hZv_eq]
    refine lt_of_le_of_lt hbd ?_
    rw [hr2]
    nlinarith [hxi, hεg800, hδpos, hκpos]
  -- dichotomy gives branch localization
  have hmin_near : ∀ s ∈ Set.Icc (s1 δ) (s2 δ), ∀ X : Points 7,
      capMin (softExp s) m X →
        dist (shape X) (shape Zc) < r / 2 ∨ dist (shape X) (shape Zv) < r / 2 := by
    intro s hs X hX
    let ρ : ℝ := (s - sevenThreshold) / δ
    have hs_eq : s = sevenThreshold + ρ * δ := by
      dsimp [ρ]; field_simp [hδpos.ne']; ring
    have hρmem : ρ ∈ Set.Icc ρL ρR := by
      dsimp [ρ, s1, s2, ρL, ρR] at hs ⊢
      constructor
      · rw [le_div_iff₀ hδpos]; linarith [hs.1]
      · rw [div_le_iff₀ hδpos]; linarith [hs.2]
    have hXcap : capMin (softExp (sevenThreshold + ρ * δ)) m X := by rwa [← hs_eq]
    obtain ⟨z, hzsum, hznorm, hzshape, hzcase⟩ := hcl ρ hρmem X hXcap
    rcases hzcase with hc | ⟨i, hi⟩
    · left
      have hznorm' : ‖z‖ ≤ Lx * δ := by nlinarith [hznorm, hδpos, hC0le]
      exact center_conv X z hzsum hznorm' hzshape (by simpa using hc)
    · right
      have hznorm' : ‖z‖ ≤ Lx * δ := by nlinarith [hznorm, hδpos, hC0le]
      exact vertex_conv X z hzsum hznorm' hzshape i (by simpa using hi)
  obtain ⟨H0F, hFiniteH⟩ := uniform_eventually_near_branches (M := m) (c := c)
    hm_lt hc hIccpos hZc_cfg hZc_cap (r := r) hr hmin_near
  obtain ⟨H0E, hExist⟩ := Filter.eventually_atTop.mp
    (D1.uniform_eventually_exists_minimum_softExp (s1 := s1 δ) (s2 := s2 δ)
      hs1pos hs12 hc hm_code hm_quarter)
  obtain ⟨H0B, hBridge⟩ := Filter.eventually_atTop.mp
    (D1.min_iff_kmin_uniform (s1 := s1 δ) (s2 := s2 δ) hs1pos hs12 hc hm_code hm_quarter)
  -- endpoint single-branch localization
  have hnearV : ∀ X : Points 7,
      capMin (softExp (s1 δ)) m X → dist (shape X) (shape Zv) < r / 2 := by
    intro X hX
    obtain ⟨z, hzsum, hznorm, hzshape, i, hi⟩ :=
      hv ρL ⟨le_rfl, le_rfl⟩ X (by simpa [s1] using hX)
    have hznorm' : ‖z‖ ≤ Lx * δ := by nlinarith [hznorm, hδpos, hCvle]
    exact vertex_conv X z hzsum hznorm' hzshape i (by simpa using hi)
  have hnearC : ∀ X : Points 7,
      capMin (softExp (s2 δ)) m X → dist (shape X) (shape Zc) < r / 2 := by
    intro X hX
    obtain ⟨z, hzsum, hznorm, hzshape, hc⟩ :=
      hcr ρR ⟨le_rfl, le_rfl⟩ X (by simpa [s2] using hX)
    have hznorm' : ‖z‖ ≤ Lx * δ := by nlinarith [hznorm, hδpos, hCcle]
    exact center_conv X z hzsum hznorm' hzshape (by simpa using hc)
  obtain ⟨H0V, hV⟩ := Filter.eventually_atTop.mp
    (D1.eventually_near_single_branch (M := m) (c := c) (s0 := s1 δ) (r := r)
      hs1pos hr hc hm_lt (W := Zc) hZc_cfg hZc_cap (Z := Zv) hnearV)
  obtain ⟨H0C, hC⟩ := Filter.eventually_atTop.mp
    (D1.eventually_near_single_branch (M := m) (c := c) (s0 := s2 δ) (r := r)
      hs2pos hr hc hm_lt (W := Zc) hZc_cfg hZc_cap (Z := Zc) hnearC)
  obtain ⟨H0loc, hloc⟩ := hlocal δ hδpos hδtype
  filter_upwards [eventually_ge_atTop H0F, eventually_ge_atTop H0E,
    eventually_ge_atTop H0B, eventually_ge_atTop H0V, eventually_ge_atTop H0C,
    eventually_ge_atTop H0loc, eventually_gt_atTop (s2 δ), eventually_gt_atTop (0 : ℝ)]
    with H hHF hHE hHB hHV hHC hHloc hs2lt hHpos
  have hE_H : ∀ s ∈ Set.Icc (s1 δ) (s2 δ),
      ∃ X : Points 7, Minimum (dot (cappedPot (softExp s) m c H)) X := hExist H hHE
  have hB_H : ∀ s ∈ Set.Icc (s1 δ) (s2 δ), ∀ X : Points 7,
      Minimum (dot (cappedPot (softExp s) m c H)) X ↔
        X ∈ D1.unitTuples7 ∧
          ∀ Y ∈ D1.unitTuples7, D1.Fcap m c H s X ≤ D1.Fcap m c H s Y :=
    hBridge H hHB
  have hF_H := hFiniteH H hHF
  have hV_H := hV H hHV
  have hC_H := hC H hHC
  -- left and right endpoint nonemptiness
  have hLeft : ∃ X ∈ D1.unitTuples7,
      (∀ Y ∈ D1.unitTuples7, D1.Fcap m c H (s1 δ) X ≤ D1.Fcap m c H (s1 δ) Y) ∧
      dist (shape X) (shape Zv) ≤ r := by
    obtain ⟨Y, hYmin⟩ := hE_H (s1 δ) ⟨le_rfl, hs12⟩
    have hYmem : Y ∈ D1.unitTuples7 := hYmin.1.2
    have hYk : ∀ Z ∈ D1.unitTuples7,
        D1.Fcap m c H (s1 δ) Y ≤ D1.Fcap m c H (s1 δ) Z :=
      (hB_H (s1 δ) ⟨le_rfl, hs12⟩ Y).mp hYmin |>.2
    have hYd : dist (shape Y) (shape Zv) < r := hV_H Y hYmin
    exact ⟨Y, hYmem, hYk, le_of_lt hYd⟩
  have hRight : ∃ X ∈ D1.unitTuples7,
      (∀ Y ∈ D1.unitTuples7, D1.Fcap m c H (s2 δ) X ≤ D1.Fcap m c H (s2 δ) Y) ∧
      dist (shape X) (shape Zc) ≤ r := by
    obtain ⟨Y, hYmin⟩ := hE_H (s2 δ) ⟨hs12, le_rfl⟩
    have hYmem : Y ∈ D1.unitTuples7 := hYmin.1.2
    have hYk : ∀ Z ∈ D1.unitTuples7,
        D1.Fcap m c H (s2 δ) Y ≤ D1.Fcap m c H (s2 δ) Z :=
      (hB_H (s2 δ) ⟨hs12, le_rfl⟩ Y).mp hYmin |>.2
    have hYd : dist (shape Y) (shape Zc) < r := hC_H Y hYmin
    exact ⟨Y, hYmem, hYk, le_of_lt hYd⟩
  have hCoverK : ∀ s ∈ Set.Icc (s1 δ) (s2 δ), ∀ X ∈ D1.unitTuples7,
      (∀ Y ∈ D1.unitTuples7, D1.Fcap m c H s X ≤ D1.Fcap m c H s Y) →
      dist (shape X) (shape Zc) ≤ r ∨ dist (shape X) (shape Zv) ≤ r := by
    intro s hs X hXK hXminK
    have hXmin : Minimum (dot (cappedPot (softExp s) m c H)) X :=
      (hB_H s hs X).mpr ⟨hXK, hXminK⟩
    have hnear := hF_H s hs X hXmin
    rcases hnear with h | h
    · exact Or.inl (le_of_lt h)
    · exact Or.inr (le_of_lt h)
  obtain ⟨sstar, hsstarI, X, Y, hXK, hYK, hXminK, hYminK, hXdist, hYdist⟩ :=
    D1.exists_common_minimizer (m := m) (c := c) (H := H) (εC := r) (εV := r)
      (s1 := s1 δ) (s2 := s2 δ) hs1pos hs12 (Ccfg := Zc) (Vcfg := Zv)
      hZc_cfg.2 hZv_cfg.2 (le_of_lt hr) (le_of_lt hr) hCoverK hLeft hRight
  have hXmin : Minimum (dot (cappedPot (softExp sstar) m c H)) X :=
    (hB_H sstar hsstarI X).mpr ⟨hXK, hXminK⟩
  have hYmin : Minimum (dot (cappedPot (softExp sstar) m c H)) Y :=
    (hB_H sstar hsstarI Y).mpr ⟨hYK, hYminK⟩
  have hlocstar := hloc H hHloc sstar hsstarI
  have hXtype : HasType X C3v [1, 3, 3] :=
    (hlocstar X hXmin).1 (lt_of_le_of_lt hXdist (by dsimp [r]; nlinarith [hκpos, hδpos]))
  have hYtype : HasType Y Cs [1, 1, 1, 2, 2] :=
    (hlocstar Y hYmin).2 (lt_of_le_of_lt hYdist (by dsimp [r]; nlinarith [hκpos, hδpos]))
  have hshape_ne : shape X ≠ shape Y :=
    shape_ne_of_hasType_C3v_Cs hXtype hYtype
  exact ⟨sstar, X, Y, lt_of_lt_of_le hs1pos hsstarI.1,
    lt_of_le_of_lt hsstarI.2 hs2lt, hXmin, hYmin, hshape_ne, hXtype, hYtype⟩


/-- `M528` from the two annulus energy gaps and the eleven task hypotheses. -/
theorem verifiedM528_of_gaps
    (hgap_c : ∀ (hM523 : M523) (hM524 : M524) {c : ℝ}, 0 < c → GapC c hM523 hM524)
    (hgap_v : ∀ (hM523 : M523) (hM524 : M524) {c : ℝ}, 0 < c → GapV c hM523 hM524)
    (hM507 : M507) (hM509 : M509) (hM512 : M512)
    (hM518 : M518) (hM520 : M520) (hM521 : M521)
    (hM523 : M523) (hM524 : M524) (hM525 : M525)
    (hM526 : M526) (hM527 : M527) : M528 := by
  refine verifiedM528_of_local ?_ hM507 hM509 hM512 hM518 hM520 hM521
    hM523 hM524 hM525 hM526 hM527
  intro hM523 hM524 c hc
  have hM501 : M501 := verifiedM501 verifiedM101 verifiedM102
    (verifiedM110 verifiedM101 verifiedM102) (verifiedM130 verifiedM129)
  exact uniform_local_type_branches_of_gaps hM501 hM509 hM512 hM518 hM520 hM521
    hM523 hM524 hM525 hc (hgap_c hM523 hM524 hc) (hgap_v hM523 hM524 hc)

end Sphere.Proofs.M528Work.M8
