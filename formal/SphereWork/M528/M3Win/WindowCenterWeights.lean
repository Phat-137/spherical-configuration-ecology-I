import SphereWork.M528.M529reuse.Contact.CenterProof

/-!
# Window-uniform positivity of the centre multipliers

Uniform in `ρ ∈ [ρL, ρU]` positivity of the centre contact multipliers
along `s = sevenThreshold + ρ δ`, `M = codeM + δ`.
-/

set_option maxHeartbeats 800000

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Filter Set

namespace Sphere.Proofs.M528Work.M3Win

open Sphere Sphere.Tasks Sphere.Work.M529
open Sphere.Proofs.M529Work.Geo Sphere.Proofs.M529Work.M3

/-- The radius factor `sqrt (1 - (codeM+δ)^2)`. -/
def wcR (δ : ℝ) : ℝ := Real.sqrt (1 - (codeM + δ) ^ 2)

/-- The inner radius factor `sqrt (1 - centerB(codeM+δ)^2)`. -/
def wcRR (δ : ℝ) : ℝ := Real.sqrt (1 - (centerB (codeM + δ)) ^ 2)

/-- The ratio `R / r`. -/
def wcX (δ : ℝ) : ℝ := wcRR δ / wcR δ

/-- The ratio `r / R`. -/
def wcY (δ : ℝ) : ℝ := wcR δ / wcRR δ

/-- The centre `cC` multiplier as a function of `(s, δ)`. -/
def wcC (s δ : ℝ) : ℝ :=
  cC s (codeM + δ) (centerB (codeM + δ)) (wcY δ) (wcR δ) (wcRR δ)

/-- The centre `aC` multiplier as a function of `(s, δ)`. -/
def wcA (s δ : ℝ) : ℝ :=
  aC s (codeM + δ) (centerB (codeM + δ)) (wcX δ) (wcY δ) (wcR δ) (wcRR δ)

lemma wcR_zero : wcR 0 = Real.sqrt (1 - codeM ^ 2) := by simp [wcR]

lemma wcRR_zero : wcRR 0 = Real.sqrt (1 - (centerB codeM) ^ 2) := by simp [wcRR]

lemma centerB_zero_bounds : 0 < centerB codeM ∧ centerB codeM < 1 := by
  have h1 : 0 < Sphere.Proofs.M529Work.Geo526.depth codeM :=
    Sphere.Proofs.M529Work.Geo526.depth_pos (m := codeM) codeM_pos_local codeM_quarter_local
  have h2 : Sphere.Proofs.M529Work.Geo526.depth codeM < 1 :=
    Sphere.Proofs.M529Work.Geo526.depth_lt_one (m := codeM) codeM_pos_local
  exact ⟨by simpa [centerB, Sphere.Proofs.M529Work.Geo526.depth] using h1,
    by simpa [centerB, Sphere.Proofs.M529Work.Geo526.depth] using h2⟩

lemma wcR_zero_ne : wcR 0 ≠ 0 := by
  rw [wcR_zero]
  exact ne_of_gt (Real.sqrt_pos.mpr (by nlinarith [codeM_pos_local, codeM_quarter_local]))

lemma wcRR_zero_ne : wcRR 0 ≠ 0 := by
  rw [wcRR_zero]
  obtain ⟨h1, h2⟩ := centerB_zero_bounds
  exact ne_of_gt (Real.sqrt_pos.mpr (by nlinarith))

lemma wcY_zero_pos : 0 < wcY 0 := by
  simp only [wcY, wcR_zero, wcRR_zero]
  exact div_pos (Real.sqrt_pos.mpr (by nlinarith [codeM_pos_local, codeM_quarter_local]))
    (Real.sqrt_pos.mpr (by have := centerB_zero_bounds; nlinarith))

lemma wcX_zero_pos : 0 < wcX 0 := by
  simp only [wcX, wcR_zero, wcRR_zero]
  exact div_pos (Real.sqrt_pos.mpr (by have := centerB_zero_bounds; nlinarith))
    (Real.sqrt_pos.mpr (by nlinarith [codeM_pos_local, codeM_quarter_local]))

/-- Positivity of the explicit centre multipliers at `δ = 0`. -/
lemma center_weights_pos_at_zero (hM521 : M521) {s : ℝ} (hs : 0 < s) :
    0 < wcC s 0 ∧ 0 < wcA s 0 := by
  obtain ⟨b, x, y, r, R, hb, hb1, hr, hR, hr2, hR2, hcros, F, hx, hy, hcpos, hapos⟩ :=
    center_weights_pos_at_optSeven hM521 hs
  obtain ⟨hbx, hrx, hRx, hxx, hyx⟩ :=
    optSeven_data_b_eq' hb hb1 hr hR hr2 hR2 hcros F hx hy
  have hrr0 : wcR 0 = r := by rw [wcR_zero, ← hrx]
  have hRR0 : wcRR 0 = R := by rw [wcRR_zero, ← hRx]
  have hb0 : centerB codeM = b := hbx.symm
  have hy0 : wcY 0 = y := by
    rw [show wcY 0 = wcR 0 / wcRR 0 from rfl, hrr0, hRR0, hyx, hrx, hRx]
  have hx0 : wcX 0 = x := by
    rw [show wcX 0 = wcRR 0 / wcR 0 from rfl, hrr0, hRR0, hxx, hrx, hRx]
  constructor
  · simp only [wcC, add_zero]
    rw [hb0, hy0, hrr0, hRR0]
    exact hcpos
  · simp only [wcA, add_zero]
    rw [hb0, hx0, hy0, hrr0, hRR0]
    exact hapos

/-- Continuity of the `cC` expression from continuous components. -/
lemma cC_continuousAt_comp {α : Type*} [TopologicalSpace α] {p : α}
    {s M b y r R : α → ℝ} (hs : ContinuousAt s p) (hM : ContinuousAt M p)
    (hb : ContinuousAt b p) (hy : ContinuousAt y p) (hr : ContinuousAt r p)
    (hR : ContinuousAt R p) (hden : 2 * M p + b p * y p ≠ 0) :
    ContinuousAt (fun t => cC (s t) (M t) (b t) (y t) (r t) (R t)) p := by
  have hdown : ContinuousAt (fun t => downC (s t) (M t) (b t) (y t) (r t) (R t)) p := by
    unfold downC
    fun_prop
  have hden' : ContinuousAt (fun t => 2 * M t + b t * y t) p := by fun_prop
  unfold cC
  exact hdown.neg.div hden' hden

/-- Continuity of the `aC` expression from continuous components. -/
lemma aC_continuousAt_comp {α : Type*} [TopologicalSpace α] {p : α}
    {s M b x y r R : α → ℝ} (hs : ContinuousAt s p) (hM : ContinuousAt M p)
    (hb : ContinuousAt b p) (hx : ContinuousAt x p) (hy : ContinuousAt y p)
    (hr : ContinuousAt r p) (hR : ContinuousAt R p) (hden : 2 * M p + b p * y p ≠ 0) :
    ContinuousAt (fun t => aC (s t) (M t) (b t) (x t) (y t) (r t) (R t)) p := by
  have hc := cC_continuousAt_comp hs hM hb hy hr hR hden
  have hup : ContinuousAt (fun t => upC (s t) (M t) (b t) (x t) (r t) (R t)) p := by
    unfold upC
    fun_prop
  have hlin : ContinuousAt (fun t => 2 * b t + M t * x t) p := by fun_prop
  unfold aC
  exact (hc.mul hlin).sub hup

lemma continuousAt_centerB_comp (s : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => centerB (codeM + p.1)) (0, s) := by
  have h1 : ContinuousAt (fun p : ℝ × ℝ => p.1) (0, s) := continuous_fst.continuousAt
  have h := continuousAt_centerB_zero.comp (f := fun p : ℝ × ℝ => p.1) h1
  simpa [Function.comp_def] using h

lemma continuousAt_wcR_zero : ContinuousAt wcR 0 := by
  unfold wcR
  have h1 : ContinuousAt (fun δ : ℝ => 1 - (codeM + δ) ^ 2) 0 := by fun_prop
  exact (Real.continuous_sqrt.continuousAt).comp h1

lemma continuousAt_wcRR_zero : ContinuousAt wcRR 0 := by
  unfold wcRR
  have hcb := continuousAt_centerB_zero
  have h1 : ContinuousAt (fun δ : ℝ => 1 - (centerB (codeM + δ)) ^ 2) 0 := by
    have h2 : ContinuousAt (fun δ : ℝ => (centerB (codeM + δ)) ^ 2) 0 := hcb.pow 2
    exact continuousAt_const.sub h2
  exact (Real.continuous_sqrt.continuousAt).comp h1

lemma continuousAt_wcC (s : ℝ) : ContinuousAt (fun p : ℝ × ℝ => wcC p.2 p.1) (0, s) := by
  have hfst : ContinuousAt (fun p : ℝ × ℝ => p.1) (0, s) := continuous_fst.continuousAt
  have hsnd : ContinuousAt (fun p : ℝ × ℝ => p.2) (0, s) := continuous_snd.continuousAt
  have hM : ContinuousAt (fun p : ℝ × ℝ => codeM + p.1) (0, s) := by fun_prop
  have hb : ContinuousAt (fun p : ℝ × ℝ => centerB (codeM + p.1)) (0, s) :=
    continuousAt_centerB_comp s
  have hR : ContinuousAt (fun p : ℝ × ℝ => wcR p.1) (0, s) := by
    simpa [Function.comp_def] using (continuousAt_wcR_zero.comp (f := fun p : ℝ × ℝ => p.1) hfst)
  have hRR : ContinuousAt (fun p : ℝ × ℝ => wcRR p.1) (0, s) := by
    simpa [Function.comp_def] using (continuousAt_wcRR_zero.comp (f := fun p : ℝ × ℝ => p.1) hfst)
  have hY : ContinuousAt (fun p : ℝ × ℝ => wcY p.1) (0, s) := by
    have hw : ContinuousAt wcY 0 := by
      unfold wcY
      exact continuousAt_wcR_zero.div continuousAt_wcRR_zero wcRR_zero_ne
    simpa [Function.comp_def] using (hw.comp (f := fun p : ℝ × ℝ => p.1) hfst)
  have hden : 2 * (codeM + (0 : ℝ)) + centerB (codeM + (0 : ℝ)) * wcY 0 ≠ 0 := by
    have hb0 := centerB_zero_bounds.1
    have hy0 := wcY_zero_pos
    have hpos : 0 < 2 * codeM + centerB codeM * wcY 0 := by
      nlinarith [codeM_pos_local, mul_pos hb0 hy0]
    simpa using ne_of_gt hpos
  have := cC_continuousAt_comp (s := fun p : ℝ × ℝ => p.2) (M := fun p => codeM + p.1)
    (b := fun p => centerB (codeM + p.1)) (y := fun p => wcY p.1)
    (r := fun p => wcR p.1) (R := fun p => wcRR p.1) hsnd hM hb hY hR hRR
    (by simpa using hden)
  simpa [wcC] using this

lemma continuousAt_wcA (s : ℝ) : ContinuousAt (fun p : ℝ × ℝ => wcA p.2 p.1) (0, s) := by
  have hfst : ContinuousAt (fun p : ℝ × ℝ => p.1) (0, s) := continuous_fst.continuousAt
  have hsnd : ContinuousAt (fun p : ℝ × ℝ => p.2) (0, s) := continuous_snd.continuousAt
  have hM : ContinuousAt (fun p : ℝ × ℝ => codeM + p.1) (0, s) := by fun_prop
  have hb : ContinuousAt (fun p : ℝ × ℝ => centerB (codeM + p.1)) (0, s) :=
    continuousAt_centerB_comp s
  have hR : ContinuousAt (fun p : ℝ × ℝ => wcR p.1) (0, s) := by
    simpa [Function.comp_def] using (continuousAt_wcR_zero.comp (f := fun p : ℝ × ℝ => p.1) hfst)
  have hRR : ContinuousAt (fun p : ℝ × ℝ => wcRR p.1) (0, s) := by
    simpa [Function.comp_def] using (continuousAt_wcRR_zero.comp (f := fun p : ℝ × ℝ => p.1) hfst)
  have hY : ContinuousAt (fun p : ℝ × ℝ => wcY p.1) (0, s) := by
    have hw : ContinuousAt wcY 0 := by
      unfold wcY
      exact continuousAt_wcR_zero.div continuousAt_wcRR_zero wcRR_zero_ne
    simpa [Function.comp_def] using (hw.comp (f := fun p : ℝ × ℝ => p.1) hfst)
  have hX : ContinuousAt (fun p : ℝ × ℝ => wcX p.1) (0, s) := by
    have hw : ContinuousAt wcX 0 := by
      unfold wcX
      exact continuousAt_wcRR_zero.div continuousAt_wcR_zero wcR_zero_ne
    simpa [Function.comp_def] using (hw.comp (f := fun p : ℝ × ℝ => p.1) hfst)
  have hden : 2 * (codeM + (0 : ℝ)) + centerB (codeM + (0 : ℝ)) * wcY 0 ≠ 0 := by
    have hb0 := centerB_zero_bounds.1
    have hy0 := wcY_zero_pos
    have hpos : 0 < 2 * codeM + centerB codeM * wcY 0 := by
      nlinarith [codeM_pos_local, mul_pos hb0 hy0]
    simpa using ne_of_gt hpos
  have := aC_continuousAt_comp (s := fun p : ℝ × ℝ => p.2) (M := fun p => codeM + p.1)
    (b := fun p => centerB (codeM + p.1)) (x := fun p => wcX p.1) (y := fun p => wcY p.1)
    (r := fun p => wcR p.1) (R := fun p => wcRR p.1) hsnd hM hb hX hY hR hRR
    (by simpa using hden)
  simpa [wcA] using this

/-- A compactness lemma: pointwise eventual positivity on a compact parameter set
upgrades to uniform eventual positivity. -/
lemma eventually_forall_compact_pos {F : ℝ → ℝ → ℝ} {K : Set ℝ} (hK : IsCompact K)
    (hcont : ∀ s0 ∈ K, ContinuousAt (fun p : ℝ × ℝ => F p.1 p.2) (0, s0))
    (hpos : ∀ s0 ∈ K, 0 < F 0 s0) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ s ∈ K, 0 < F δ s := by
  have h := hK.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
    (P := fun δ s => 0 < F δ s) (fun s0 hs0 => ?_)
  · exact h
  · exact (hcont s0 hs0).eventually (isOpen_Ioi.mem_nhds (hpos s0 hs0))

/-- Uniform positivity of the centre multipliers on a compact `s`-interval. -/
theorem center_weights_pos_Icc (hM521 : M521) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ s ∈ Set.Icc (1 : ℝ) 5, 0 < wcC s δ ∧ 0 < wcA s δ := by
  have hK : IsCompact (Set.Icc (1 : ℝ) 5) := isCompact_Icc
  have hC : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ s ∈ Set.Icc (1 : ℝ) 5, 0 < wcC s δ := by
    refine eventually_forall_compact_pos hK (fun s0 _ => continuousAt_wcC s0) ?_
    intro s0 hs0
    have hs : 0 < s0 := by linarith [hs0.1]
    exact (center_weights_pos_at_zero hM521 hs).1
  have hA : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ s ∈ Set.Icc (1 : ℝ) 5, 0 < wcA s δ := by
    refine eventually_forall_compact_pos hK (fun s0 _ => continuousAt_wcA s0) ?_
    intro s0 hs0
    have hs : 0 < s0 := by linarith [hs0.1]
    exact (center_weights_pos_at_zero hM521 hs).2
  filter_upwards [hC, hA] with δ h1 h2
  intro s hs
  exact ⟨h1 s hs, h2 s hs⟩

/-- Window-uniform positivity of the centre multipliers. -/
theorem center_weights_pos_window (hM521 : M521) (hM523 : M523)
    {ρL ρU : ℝ} :
    ∃ δ0 > 0, ∀ δ, 0 < δ → δ < δ0 → ∀ ρ ∈ Set.Icc ρL ρU,
      sevenThreshold + ρ * δ ∈ Set.Icc (1 : ℝ) 5 ∧
      0 < wcC (sevenThreshold + ρ * δ) δ ∧ 0 < wcA (sevenThreshold + ρ * δ) δ := by
  have hlow : (3.6015637 : ℝ) < sevenThreshold :=
    Sphere.Proofs.M529Work.M3.internal_M523.1
  have hs7pos : 0 < sevenThreshold := by linarith
  have hs7lt : sevenThreshold < 4 := by
    have h := hM523.2.1
    linarith
  let Mρ : ℝ := max |ρL| |ρU| + 1
  have hMρpos : 0 < Mρ := by
    dsimp [Mρ]
    have h1 := le_max_left |ρL| |ρU|
    have h2 := abs_nonneg ρL
    linarith
  have hev := center_weights_pos_Icc hM521
  obtain ⟨η, hη, hevη⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨min (η / 2) (min (1 / (2 * Mρ)) (min (sevenThreshold / (2 * Mρ)) (1 / 2))),
    ?_, ?_⟩
  · positivity
  intro δ hδpos hδlt ρ hρ
  have hδ1 : δ < η / 2 := lt_of_lt_of_le hδlt (min_le_left _ _)
  have hδ2 : δ < 1 / (2 * Mρ) := lt_of_lt_of_le hδlt ((min_le_right _ _).trans (min_le_left _ _))
  have hδ3 : δ < sevenThreshold / (2 * Mρ) :=
    lt_of_lt_of_le hδlt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ4 : δ < 1 / 2 :=
    lt_of_lt_of_le hδlt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hδsmallη : δ < η := by linarith [hδ1, hη]
  have hρabs : |ρ| ≤ Mρ := by
    have h1 : |ρ| ≤ max |ρL| |ρU| := by
      rw [abs_le]
      constructor
      · have h := neg_abs_le ρL
        have hle : |ρL| ≤ max |ρL| |ρU| := le_max_left _ _
        have := hρ.1
        linarith
      · have h := le_abs_self ρU
        have hle : |ρU| ≤ max |ρL| |ρU| := le_max_right _ _
        have := hρ.2
        linarith
    dsimp [Mρ]; linarith
  have hprod_abs : |ρ * δ| ≤ Mρ * δ := by
    rw [abs_mul, abs_of_pos hδpos]
    exact mul_le_mul_of_nonneg_right hρabs hδpos.le
  have hs_lo : (1 : ℝ) < sevenThreshold + ρ * δ := by
    have h1 : -(Mρ * δ) ≤ ρ * δ := by
      have := (abs_le.mp hprod_abs).1
      linarith
    have h2 : Mρ * δ < sevenThreshold / 2 := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Mρ)).mp hδ3
      nlinarith
    linarith
  have hs_hi : sevenThreshold + ρ * δ < 5 := by
    have h1 : ρ * δ ≤ Mρ * δ := (abs_le.mp hprod_abs).2
    have h2 : Mρ * δ < 1 / 2 := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Mρ)).mp hδ2
      nlinarith
    nlinarith
  have hsI : sevenThreshold + ρ * δ ∈ Set.Icc (1 : ℝ) 5 := ⟨le_of_lt hs_lo, le_of_lt hs_hi⟩
  exact ⟨hsI, hevη (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδpos]
    exact hδsmallη) (sevenThreshold + ρ * δ) hsI⟩

end Sphere.Proofs.M528Work.M3Win
