import SphereWork.M528.Classification
import SphereWork.M528.M1PenaltyCompact

noncomputable section
set_option maxHeartbeats 1600000
open scoped Topology BigOperators RealInnerProductSpace
namespace Sphere.Proofs.M528Work

open Sphere Sphere.Tasks Sphere.Proofs.M526Work Filter

lemma softExp_joint_continuous :
    ContinuousOn (fun p : ℝ × ℝ => softExp p.1 p.2) (Set.Ioi 0 ×ˢ Set.univ) := by
  unfold softExp
  refine ContinuousOn.div ?_ continuousOn_fst ?_
  · exact ((Real.continuous_exp.comp (continuous_fst.mul continuous_snd)).sub
      continuous_const).continuousOn
  · intro p hp
    exact (hp.1).ne'

lemma energy_softExp_tendsto {s : ℕ → ℝ} {X : ℕ → Points 7} {s0 : ℝ} {x : Points 7}
    (hs : Tendsto s atTop (𝓝 s0)) (hs0 : 0 < s0)
    (hX : Tendsto X atTop (𝓝 x)) :
    Tendsto (fun n => Energy (dot (softExp (s n))) (X n)) atTop
      (𝓝 (Energy (dot (softExp s0)) x)) := by
  unfold Energy dot
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  have hinner : Tendsto (fun n => ⟪X n i, X n j⟫) atTop (𝓝 ⟪x i, x j⟫) := by
    have hcont : Continuous (fun Y : Points 7 => ⟪Y i, Y j⟫) :=
      (continuous_apply i).inner (continuous_apply j)
    simpa [Function.comp_def] using (hcont.tendsto x).comp hX
  have hmem : (s0, ⟪x i, x j⟫) ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ) := ⟨hs0, trivial⟩
  have hc := softExp_joint_continuous.continuousAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds hmem)
  have hpair : Tendsto (fun n => (s n, ⟪X n i, X n j⟫)) atTop (𝓝 (s0, ⟪x i, x j⟫)) := by
    simpa only [nhds_prod_eq] using hs.prodMk hinner
  have := hc.tendsto.comp hpair
  simpa [Function.comp_def] using this


/-- Limit of global minimizers of `cappedPot` along varying exponents `s_n → s`. -/
lemma capLimit_var {M c : ℝ} {H : ℕ → ℝ} {s : ℕ → ℝ} {X : ℕ → Points 7}
    {x : Points 7} {s0 : ℝ} (hs : Tendsto s atTop (𝓝 s0)) (hs0 : 0 < s0)
    (hc : 0 < c) (hM : M < 1) {W : Points 7} (hW : Configuration W) (hw : MaxLe W M)
    (hH : Tendsto H atTop atTop)
    (hX : ∀ n, Minimum (dot (cappedPot (softExp (s n)) M c (H n))) (X n))
    (hx : Tendsto X atTop (𝓝 x)) : capMin (softExp s0) M x := by
  let E₀ : Points 7 → ℝ := fun Y => Energy (dot (softExp s0)) Y
  have hEX : Tendsto (fun n => Energy (dot (softExp (s n))) (X n)) atTop (𝓝 (E₀ x)) :=
    energy_softExp_tendsto hs hs0 hx
  have hEW : Tendsto (fun n => Energy (dot (softExp (s n))) W) atTop (𝓝 (E₀ W)) :=
    energy_softExp_tendsto hs hs0 tendsto_const_nhds
  have hu (Y : Points 7) (hy : Configuration Y) (hm : MaxLe Y M) (n : ℕ) (hn : 0 < H n) :
      Energy (dot (softExp (s n))) (X n) + c / H n * PenaltyCompact.expMass M (H n) (X n) ≤
      Energy (dot (softExp (s n))) Y + c / H n * PenaltyCompact.countPairs 7 := by
    have h := (hX n).2 Y hy
    rw [PenaltyCompact.capSum, PenaltyCompact.capSum] at h
    exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (PenaltyCompact.massHi hm hn)
      (div_nonneg hc.le hn.le)))
  have hsmall : Tendsto (fun n => c / H n * PenaltyCompact.countPairs 7) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := c) |>.div_atTop hH).mul_const (PenaltyCompact.countPairs 7)
  have hunit (i : Fin 7) : ‖x i‖ = 1 := by
    have ht := ((continuous_apply i).tendsto x).comp hx
    exact tendsto_nhds_unique ht.norm (by
      simpa only [Function.comp_def, fun n => (hX n).1.2 i] using
        (tendsto_const_nhds (x := (1 : ℝ))))
  have hfeas : MaxLe x M := by
    intro i j hij
    by_contra! hle
    let d : ℝ := (⟪x i, x j⟫ - M) / 2
    have hd : 0 < d := by dsimp [d]; linarith
    have ht : Tendsto (fun n => ⟪X n i, X n j⟫) atTop (𝓝 ⟪x i, x j⟫) := by
      have hcont : Continuous (fun Y : Points 7 => ⟪Y i, Y j⟫) :=
        (continuous_apply i).inner (continuous_apply j)
      simpa [Function.comp_def] using (hcont.tendsto x).comp hx
    have h1 : ∀ᶠ n in atTop, M + d < ⟪X n i, X n j⟫ :=
      ht.eventually (Ioi_mem_nhds (by change M + d < ⟪x i, x j⟫; dsimp [d]; linarith))
    have h2 : ∀ᶠ n in atTop, c / H n * PenaltyCompact.countPairs 7 < 1 :=
      hsmall.eventually (Iio_mem_nhds zero_lt_one)
    have h3 : ∀ᶠ n in atTop, (E₀ W - E₀ x + 3) / (c * d ^ 2 / 4) < H n :=
      hH.eventually (eventually_gt_atTop _)
    have hp : 0 < c * d ^ 2 / 4 := by positivity
    have hEXlow : ∀ᶠ n in atTop, E₀ x - 1 < Energy (dot (softExp (s n))) (X n) :=
      hEX.eventually (Ioi_mem_nhds (by linarith))
    have hEWup : ∀ᶠ n in atTop, Energy (dot (softExp (s n))) W < E₀ W + 1 :=
      hEW.eventually (Iio_mem_nhds (by linarith))
    have hHpos : ∀ᶠ n in atTop, 0 < H n := hH.eventually (eventually_gt_atTop 0)
    obtain ⟨n, hn, hn2, hn3, hn4, hn5, hn6⟩ :=
      (h1.and (h2.and (h3.and (hEXlow.and (hEWup.and hHpos))))).exists
    have hδ := mul_pos hn6 hd
    have h5 := PenaltyCompact.exp_ge_sq_div_four (H n * d) hδ.le
    have h6 := (h5.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (by linarith only [hn] : d ≤ ⟪X n i, X n j⟫ - M) hn6.le))).trans
        (PenaltyCompact.massLo (n := 7) hij)
    have h7 := mul_le_mul_of_nonneg_left h6 (div_pos hc hn6).le
    rw [show c / H n * ((H n * d) ^ 2 / 4) = (c * d ^ 2 / 4) * H n by field_simp] at h7
    have hcmp := hu W hW hw n hn6
    have hhb := (div_lt_iff₀ hp).mp hn3
    nlinarith [h7, hcmp, hn4, hn5, hn2, hhb]
  have hi : Function.Injective x := by
    intro i j h
    by_contra hn
    have hb : ⟪x i, x j⟫ ≤ M := by
      rcases lt_or_gt_of_ne hn with h' | h'
      · exact hfeas i j h'
      · rw [real_inner_comm]; exact hfeas j i h'
    rw [h, real_inner_self_eq_norm_sq, hunit, one_pow] at hb
    exact hM.not_ge hb
  refine ⟨⟨hi, hunit⟩, hfeas, ?_⟩
  intro Y hy hm
  have hlim : Tendsto (fun n => Energy (dot (softExp (s n))) Y + c / H n *
      PenaltyCompact.countPairs 7) atTop (𝓝 (Energy (dot (softExp s0)) Y)) := by
    have hY := energy_softExp_tendsto (s := s) (X := fun _ => Y) hs hs0 tendsto_const_nhds
    simpa using hY.add hsmall
  apply le_of_tendsto_of_tendsto hEX hlim
  filter_upwards [hH.eventually (eventually_gt_atTop 0)] with n hn
  have h := hu Y hy hm n hn
  have hnonneg : 0 ≤ c / H n * PenaltyCompact.expMass M (H n) (X n) :=
    mul_nonneg (div_nonneg hc.le hn.le)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
  linarith

/-- Uniform finite-penalty localization to two cap-minimal shapes on a compact
exponent interval. -/
theorem uniform_eventually_near_branches
    {M c : ℝ} (hM1 : M < 1) (hc : 0 < c) {s1 s2 : ℝ}
    (hs_pos : ∀ s ∈ Set.Icc s1 s2, 0 < s)
    {Zc Zv : Points 7} (hZc_cfg : Configuration Zc) (hZc_cap : MaxLe Zc M)
    {r : ℝ} (hr : 0 < r)
    (hmin_near : ∀ s ∈ Set.Icc s1 s2, ∀ X : Points 7,
      capMin (softExp s) M X →
        dist (shape X) (shape Zc) < r / 2 ∨ dist (shape X) (shape Zv) < r / 2) :
    ∃ H0 : ℝ, ∀ H ≥ H0, ∀ s ∈ Set.Icc s1 s2, ∀ Y : Points 7,
      Minimum (dot (cappedPot (softExp s) M c H)) Y →
        dist (shape Y) (shape Zc) < r ∨ dist (shape Y) (shape Zv) < r := by
  by_contra hcon
  rw [← Filter.eventually_atTop] at hcon
  rw [Filter.not_eventually] at hcon
  -- hcon is frequently over H in atTop
  have hfreq : ∃ᶠ H in atTop, ∃ s ∈ Set.Icc s1 s2, ∃ Y : Points 7,
      Minimum (dot (cappedPot (softExp s) M c H)) Y ∧
        ¬ (dist (shape Y) (shape Zc) < r ∨ dist (shape Y) (shape Zv) < r) := by
    refine hcon.mono fun H hH => ?_
    push_neg at hH ⊢
    exact hH
  obtain ⟨Hs, hHtend, hHs⟩ := Filter.exists_seq_forall_of_frequently hfreq
  choose ss hss YY hYY hnotnear using hHs
  let Kun : Set (Points 7) := {Y | ∀ i, ‖Y i‖ = 1}
  have hKun : IsCompact Kun := by
    have hsphere : IsCompact {x : E | ‖x‖ = 1} := by
      simpa only [Metric.sphere, dist_zero_right] using isCompact_sphere (0 : E) 1
    exact isCompact_pi_infinite (s := fun _ : Fin 7 => {x : E | ‖x‖ = 1})
      (fun _ => hsphere)
  let pts : ℕ → ℝ × Points 7 := fun n => (ss n, YY n)
  have hmem : ∀ n, pts n ∈ Set.Icc s1 s2 ×ˢ Kun := by
    intro n
    exact ⟨hss n, (hYY n).1.2⟩
  have hcompact : IsCompact (Set.Icc s1 s2 ×ˢ Kun) := isCompact_Icc.prod hKun
  obtain ⟨⟨s0, Y0⟩, hs0Y0, φ, hφ, hlim⟩ := hcompact.tendsto_subseq hmem
  have hlim' : Tendsto (pts ∘ φ) atTop (𝓝 s0 ×ˢ 𝓝 Y0) := by
    simpa only [nhds_prod_eq] using hlim
  have hslim : Tendsto (fun n => ss (φ n)) atTop (𝓝 s0) := by
    simpa [pts, Function.comp_def] using tendsto_fst.comp hlim'
  have hYlim : Tendsto (fun n => YY (φ n)) atTop (𝓝 Y0) := by
    simpa [pts, Function.comp_def] using tendsto_snd.comp hlim'
  have hHlim : Tendsto (fun n => Hs (φ n)) atTop atTop :=
    hHtend.comp hφ.tendsto_atTop
  have hs0mem : s0 ∈ Set.Icc s1 s2 := hs0Y0.1
  have hs0pos : 0 < s0 := hs_pos s0 hs0mem
  have hcap := capLimit_var (M := M) (c := c) (H := fun n => Hs (φ n))
    (s := fun n => ss (φ n)) (X := fun n => YY (φ n)) (x := Y0) (s0 := s0)
    hslim hs0pos hc hM1 hZc_cfg hZc_cap hHlim (fun n => hYY (φ n)) hYlim
  have hnear := hmin_near s0 hs0mem Y0 hcap
  have hcont_shape : Tendsto (fun n => dist (shape (YY (φ n))) (shape Y0)) atTop (𝓝 0) := by
    have hshape_cont : Continuous (fun X : Points 7 => shape X) :=
      (LipschitzWith.of_dist_le_mul (K := 1) fun X Y => by
        simpa using Sphere.Proofs.M528Work.M522.dist_shape_le X Y).continuous
    have h1 : Tendsto (fun n => shape (YY (φ n))) atTop (𝓝 (shape Y0)) := by
      simpa [Function.comp_def] using (hshape_cont.tendsto Y0).comp hYlim
    have h2 : Tendsto (fun n => dist (shape (YY (φ n))) (shape Y0)) atTop (𝓝 (dist (shape Y0) (shape Y0))) :=
      h1.dist tendsto_const_nhds
    simpa using h2
  have hev_small : ∀ᶠ n in atTop, dist (shape (YY (φ n))) (shape Y0) < r / 2 :=
    hcont_shape.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨n, hn_small⟩ := hev_small.exists
  have hnot := hnotnear (φ n)
  rcases hnear with hc_near | hv_near
  · have hd : dist (shape (YY (φ n))) (shape Zc) < r := by
      calc dist (shape (YY (φ n))) (shape Zc)
          ≤ dist (shape (YY (φ n))) (shape Y0) + dist (shape Y0) (shape Zc) := dist_triangle _ _ _
        _ < r / 2 + r / 2 := add_lt_add hn_small hc_near
        _ = r := by ring
    exact hnot (Or.inl hd)
  · have hd : dist (shape (YY (φ n))) (shape Zv) < r := by
      calc dist (shape (YY (φ n))) (shape Zv)
          ≤ dist (shape (YY (φ n))) (shape Y0) + dist (shape Y0) (shape Zv) := dist_triangle _ _ _
        _ < r / 2 + r / 2 := add_lt_add hn_small hv_near
        _ = r := by ring
    exact hnot (Or.inr hd)

end Sphere.Proofs.M528Work
