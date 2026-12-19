import SphereWork.M528.M1PenaltyCompact
import SphereWork.M528.M1MinimumExists
import SphereWork.M528.M526.Center

/-!
# Uniform penalty compactness in the exponent `s`

Convergence of global minimizers of `cappedPot (softExp s) m c H` as `H → ∞`
is uniform for `s` in a compact interval of positive exponents.
-/

set_option maxHeartbeats 1200000

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Filter Topology

namespace Sphere.Proofs.M528Work.D1

open Sphere Sphere.Tasks Sphere.Proofs.M528Work.PenaltyCompact

lemma continuousOn_softExp_param :
    ContinuousOn (fun p : ℝ × ℝ => softExp p.1 p.2) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  unfold softExp
  refine ContinuousOn.div ?_ continuousOn_fst ?_
  · have hlin : ContinuousOn (fun p : ℝ × ℝ => p.1 * p.2) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
      fun_prop
    exact (Real.continuous_exp.comp_continuousOn hlin).sub continuousOn_const
  · intro p hp
    exact (Set.mem_Ioi.mp hp.1).ne'

lemma energy_softExp_tendsto_param {s : ℕ → ℝ} {sstar : ℝ} (hs : Tendsto s atTop (𝓝 sstar))
    (hs_pos : 0 < sstar) {X : ℕ → Points 7} {Xstar : Points 7} (hX : Tendsto X atTop (𝓝 Xstar)) :
    Tendsto (fun n => Energy (dot (softExp (s n))) (X n)) atTop
      (𝓝 (Energy (dot (softExp sstar)) Xstar)) := by
  unfold Energy dot
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  have hinner : Tendsto (fun n => ⟪X n i, X n j⟫) atTop (𝓝 ⟪Xstar i, Xstar j⟫) := by
    have hcont : Continuous (fun X : Points 7 => ⟪X i, X j⟫) :=
      (continuous_apply i).inner (continuous_apply j)
    simpa only [Function.comp_def] using hcont.continuousAt.tendsto.comp hX
  have hpair : Tendsto (fun n => (s n, ⟪X n i, X n j⟫)) atTop
      (𝓝 (sstar, ⟪Xstar i, Xstar j⟫)) := by
    simpa only [nhds_prod_eq] using hs.prodMk hinner
  have hev : ∀ᶠ n in atTop, (s n, ⟪X n i, X n j⟫) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.univ := by
    filter_upwards [hs.eventually (show Set.Ioi (0 : ℝ) ∈ 𝓝 sstar from
      isOpen_Ioi.mem_nhds hs_pos)] with n hn
    exact ⟨hn, trivial⟩
  have hcont := (continuousOn_softExp_param (sstar, ⟪Xstar i, Xstar j⟫)
    ⟨hs_pos, trivial⟩).tendsto
  have hcomp := hcont.comp (tendsto_nhdsWithin_iff.mpr ⟨hpair, hev⟩)
  simpa only [Function.comp_def] using hcomp

/-- Limit passage for varying exponent: limits of global capped minimizers are
constraint minimizers at the limit exponent. -/
lemma capLimit_softExp_param {s_n : ℕ → ℝ} {sstar m c : ℝ} {H_n : ℕ → ℝ}
    {X_n : ℕ → Points 7} {Xstar W : Points 7}
    (hs : Tendsto s_n atTop (𝓝 sstar)) (hs_pos : 0 < sstar)
    (hc : 0 < c) (hm : m < 1) (hW : Configuration W) (hw : MaxLe W m)
    (hH : Tendsto H_n atTop atTop)
    (hXmin : ∀ n, Minimum (dot (cappedPot (softExp (s_n n)) m c (H_n n))) (X_n n))
    (hX : Tendsto X_n atTop (𝓝 Xstar)) :
    capMin (softExp sstar) m Xstar := by
  let Estar : Points 7 → ℝ := fun Y => Energy (dot (softExp sstar)) Y
  have hE : Tendsto (fun n => Energy (dot (softExp (s_n n))) (X_n n)) atTop (𝓝 (Estar Xstar)) :=
    energy_softExp_tendsto_param hs hs_pos hX
  have hEW : Tendsto (fun n => Energy (dot (softExp (s_n n))) W) atTop (𝓝 (Estar W)) :=
    energy_softExp_tendsto_param hs hs_pos tendsto_const_nhds
  have hEWb : ∀ᶠ n in atTop, Energy (dot (softExp (s_n n))) W ≤ Estar W + 1 :=
    (hEW.eventually (Iio_mem_nhds (show Estar W < Estar W + 1 by linarith))).mono
      fun n hn => le_of_lt hn
  have hlowE : ∀ᶠ n in atTop, -(42 / sstar) ≤ Energy (dot (softExp (s_n n))) (X_n n) := by
    filter_upwards [hs.eventually (Ioi_mem_nhds (half_lt_self hs_pos))] with n hn
    have hn0 : 0 < s_n n := by linarith
    have hXunit : ∀ i, ‖X_n n i‖ = 1 := (hXmin n).1.2
    have hb := Sphere.Proofs.M528Work.MinimumExists.softExp_energy_lower_bound hn0 (X_n n) hXunit
    have hle : (21 : ℝ) / s_n n ≤ 42 / sstar := by
      rw [div_le_div_iff₀ hn0 hs_pos]
      have : sstar / 2 ≤ s_n n := hn.le
      nlinarith
    linarith
  have hunit (i : Fin 7) : ‖Xstar i‖ = 1 := by
    have ht := ((continuous_apply i).tendsto Xstar).comp hX
    exact tendsto_nhds_unique ht.norm (by
      have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 (1 : ℝ)) := tendsto_const_nhds
      simpa only [Function.comp_def, fun j => (hXmin j).1.2 i] using hconst)
  have hsmall : Tendsto (fun k => c / H_n k * countPairs 7) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := c) |>.div_atTop hH).mul_const (countPairs 7)
  have hfeas : MaxLe Xstar m := by
    intro i j hij
    by_contra! h
    let δ : ℝ := (⟪Xstar i, Xstar j⟫ - m) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have ht : Tendsto (fun k => ⟪X_n k i, X_n k j⟫) atTop (𝓝 ⟪Xstar i, Xstar j⟫) := by
      have hcont : Continuous (fun X : Points 7 => ⟪X i, X j⟫) :=
        (continuous_apply i).inner (continuous_apply j)
      simpa only [Function.comp_def] using hcont.continuousAt.tendsto.comp hX
    have h1 : ∀ᶠ k in atTop, m + δ < ⟪X_n k i, X_n k j⟫ :=
      ht.eventually (isOpen_Ioi.mem_nhds (by change m + δ < ⟪Xstar i, Xstar j⟫; dsimp [δ]; linarith))
    have h2 : ∀ᶠ k in atTop, c / H_n k * countPairs 7 < 1 :=
      hsmall.eventually (isOpen_Iio.mem_nhds zero_lt_one)
    have hp : 0 < c * δ ^ 2 / 4 := by positivity
    have h3 : ∀ᶠ k in atTop, (Estar W + 2 + 42 / sstar) / (c * δ ^ 2 / 4) < H_n k :=
      hH.eventually (eventually_gt_atTop _)
    have h4 : ∀ᶠ k in atTop, 1 ≤ H_n k := hH.eventually (eventually_ge_atTop 1)
    obtain ⟨k, hk1, hk2, hk3, hk4, hkEW, hkE⟩ :=
      (h1.and (h2.and (h3.and (h4.and (hEWb.and hlowE))))).exists
    have hmk := (hXmin k).2 W hW
    rw [capSum, capSum] at hmk
    have hlo : Real.exp (H_n k * δ) ≤ expMass m (H_n k) (X_n k) := by
      refine le_trans (Real.exp_le_exp.mpr ?_) (massLo (n := 7) (M := m) (H := H_n k)
        (X := X_n k) hij)
      exact mul_le_mul_of_nonneg_left (by linarith : δ ≤ ⟪X_n k i, X_n k j⟫ - m) (by linarith : 0 ≤ H_n k)
    have hexp := exp_ge_sq_div_four (H_n k * δ) (mul_pos (by linarith : 0 < H_n k) hδ).le
    have hk4pos : 0 < H_n k := by linarith
    have hcoef : 0 ≤ c / H_n k := div_nonneg hc.le hk4pos.le
    have h6 : (c * δ ^ 2 / 4) * H_n k ≤ c / H_n k * expMass m (H_n k) (X_n k) := by
      have h1' := mul_le_mul_of_nonneg_left (le_trans hexp hlo) hcoef
      have heq : c / H_n k * ((H_n k * δ) ^ 2 / 4) = (c * δ ^ 2 / 4) * H_n k := by
        field_simp [hk4pos.ne']
      linarith
    have h7 : Estar W + 2 + 42 / sstar < (c * δ ^ 2 / 4) * H_n k := by
      have := (div_lt_iff₀ hp).mp hk3
      linarith
    have hmassHi := massHi (n := 7) (M := m) (H := H_n k) (X := W) hw hk4pos
    have h8 : c / H_n k * expMass m (H_n k) W ≤ c / H_n k * countPairs 7 :=
      mul_le_mul_of_nonneg_left hmassHi hcoef
    -- hmk: E_k(X_n k) + c/H expMass(X_n k) ≤ E_k(W) + c/H expMass(W) ≤ EstarW+1+1
    have h9 : Energy (dot (softExp (s_n k))) (X_n k) +
        c / H_n k * expMass m (H_n k) (X_n k) ≤ Estar W + 2 := by
      linarith only [hmk, h8, hk2, hkEW]
    linarith only [hkE, h6, h7, h9]
  have hinj : Function.Injective Xstar := by
    intro i j h
    by_contra hn
    have hb : ⟪Xstar i, Xstar j⟫ ≤ m := by
      rcases lt_or_gt_of_ne hn with h' | h'
      · exact hfeas i j h'
      · rw [real_inner_comm]; exact hfeas j i h'
    rw [h, real_inner_self_eq_norm_sq, hunit j, one_pow] at hb
    exact hm.not_ge hb
  refine ⟨⟨hinj, hunit⟩, hfeas, ?_⟩
  intro Y hY hYM
  have hYlim : Tendsto (fun k => Energy (dot (softExp (s_n k))) Y) atTop (𝓝 (Estar Y)) :=
    energy_softExp_tendsto_param hs hs_pos tendsto_const_nhds
  have hineq : ∀ᶠ k in atTop, Energy (dot (softExp (s_n k))) (X_n k) ≤
      Energy (dot (softExp (s_n k))) Y + c / H_n k * countPairs 7 := by
    filter_upwards [hH.eventually (eventually_gt_atTop 0)] with k hk
    have hmk := (hXmin k).2 Y hY
    rw [capSum, capSum] at hmk
    have hHi := massHi (n := 7) (M := m) (H := H_n k) (X := Y) hYM hk
    have hcoef : 0 ≤ c / H_n k := div_nonneg hc.le hk.le
    have h8 := mul_le_mul_of_nonneg_left hHi hcoef
    have hpenX : 0 ≤ c / H_n k * expMass m (H_n k) (X_n k) := by
      refine mul_nonneg hcoef ?_
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
    linarith only [hmk, h8, hpenX]
  have hright : Tendsto (fun k => Energy (dot (softExp (s_n k))) Y + c / H_n k * countPairs 7)
      atTop (𝓝 (Estar Y)) := by
    simpa using hYlim.add hsmall
  exact le_of_tendsto_of_tendsto hE hright hineq

/-- Uniform localization of capped minimizers: any property which holds near every
constraint minimizer eventually holds for all global capped minimizers, uniformly
over a compact interval of exponents. -/
lemma uniform_eventuallyPenalty {s1 s2 : ℝ} (hs1 : 0 < s1) (hs12 : s1 ≤ s2)
    {m c : ℝ} (hc : 0 < c) (hm : m < 1) (W : Points 7) (hW : Configuration W)
    (hw : MaxLe W m) (P : Points 7 → Prop)
    (hP : ∀ s ∈ Set.Icc s1 s2, ∀ X, capMin (softExp s) m X → ∀ᶠ Y in 𝓝 X, P Y) :
    ∀ᶠ H in atTop, ∀ s ∈ Set.Icc s1 s2, ∀ X,
      Minimum (dot (cappedPot (softExp s) m c H)) X → P X := by
  by_contra hn
  have bad (k : ℕ) : ∃ H : ℝ, ∃ s ∈ Set.Icc s1 s2, ∃ X : Points 7,
      k ≤ H ∧ Minimum (dot (cappedPot (softExp s) m c H)) X ∧ ¬ P X := by
    by_contra! hh
    apply hn
    filter_upwards [eventually_ge_atTop (k : ℝ)] with H hH s hs X hX
    exact hh H s hs X hH hX
  choose H s hs X hX using bad
  have hH : Tendsto H atTop atTop :=
    tendsto_atTop_mono (fun k => (hX k).1) tendsto_natCast_atTop_atTop
  obtain ⟨sstar, hsstarI, φ, hφ, hslim⟩ := isCompact_Icc.tendsto_subseq hs
  have hK (j : ℕ) : X (φ j) ∈ Metric.closedBall (0 : Points 7) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun i => ((hX (φ j)).2.1.1.2 i).le
  obtain ⟨Xstar, -, ψ, hψ, hXlim⟩ := (isCompact_closedBall (0 : Points 7) 1).tendsto_subseq hK
  have hs2lim : Tendsto (s ∘ φ ∘ ψ) atTop (𝓝 sstar) := hslim.comp hψ.tendsto_atTop
  have hH2lim : Tendsto (H ∘ φ ∘ ψ) atTop atTop :=
    hH.comp ((hφ.comp hψ).tendsto_atTop)
  have hX2lim : Tendsto (X ∘ φ ∘ ψ) atTop (𝓝 Xstar) := hXlim
  have hs_pos : 0 < sstar := lt_of_lt_of_le hs1 hsstarI.1
  have hcap : capMin (softExp sstar) m Xstar :=
    capLimit_softExp_param (s_n := s ∘ φ ∘ ψ) (H_n := H ∘ φ ∘ ψ)
      (X_n := X ∘ φ ∘ ψ) hs2lim hs_pos hc hm hW hw hH2lim
      (fun n => (hX (φ (ψ n))).2.1) hX2lim
  obtain ⟨j, hj⟩ := (hXlim.eventually (hP sstar hsstarI Xstar hcap)).exists
  exact (hX (φ (ψ j))).2.2 hj

end Sphere.Proofs.M528Work.D1
