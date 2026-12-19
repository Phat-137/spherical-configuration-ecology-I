import SphereWork.M528.M3Win.WindowCenterWeights
import SphereWork.M528.M3Win.WindowCoeffPos
import SphereWork.M528.CenterExact
import SphereWork.M528.M3P.Multiplier

/-!
# Window-uniform positive contact multipliers for the centre branch

For `s = sevenThreshold + ρ δ`, `M = codeM + δ` with `ρ ∈ [ρL, ρU]` and
`δ → 0⁺`, the centre configuration `center M` has positive contact
multipliers uniformly in `ρ`.
-/

set_option maxHeartbeats 1600000

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set

namespace Sphere.Proofs.M528Work.M3Win

open Sphere Sphere.Tasks Sphere.Work.M529
open Sphere.Proofs.M529Work.Geo Sphere.Proofs.M529Work.M3

/-- Convert eventual-at-`0⁺` into an explicit positive threshold. -/
lemma eventually_nhdsGT_iff_exists {P : ℝ → Prop} :
    (∀ᶠ δ in 𝓝[>] (0 : ℝ), P δ) ↔ ∃ δ0, 0 < δ0 ∧ ∀ δ, 0 < δ → δ < δ0 → P δ := by
  rw [Filter.eventually_iff, Metric.mem_nhdsWithin_iff]
  constructor
  · rintro ⟨ε, hε, hsub⟩
    refine ⟨ε, hε, fun δ hδ hδε => ?_⟩
    exact hsub ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ]; exact hδε, hδ⟩
  · rintro ⟨δ0, hδ0, h⟩
    refine ⟨δ0, hδ0, fun y hy => ?_⟩
    rw [Set.mem_inter_iff, Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hy.2] at hy
    exact h y hy.2 hy.1

/-- The centre branch has uniformly positive contact multipliers on the
mixed critical window. -/
theorem positiveContact7_centerZ_window (hM521 : M521) (hM523 : M523)
    {ρL ρU : ℝ}
    (hpos : 0 < sevenK + ρL * sevenAs) :
    ∃ δ0, 0 < δ0 ∧ ∀ δ, 0 < δ → δ < δ0 → ∀ ρ ∈ Set.Icc ρL ρU,
      Sphere.Work.M529.positiveContact7 (centerZ δ) (codeM + δ)
        (softExp (sevenThreshold + ρ * δ)) := by
  obtain ⟨c, hcpos, hlowCoef⟩ :=
    sevenCoef_two_window_pos_lower hM523 hpos
  obtain ⟨δW, hδWpos, hW⟩ := center_weights_pos_window hM521 hM523
  have hsmallEvent : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), δ < 1 / 4 - codeM :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by linarith [codeM_quarter_local]))
  have hevδW : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), δ < δW :=
    nhdsWithin_le_nhds (Iio_mem_nhds hδWpos)
  have hev : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ),
      ∀ ρ ∈ Set.Icc ρL ρU,
        Sphere.Work.M529.positiveContact7 (centerZ δ) (codeM + δ)
          (softExp (sevenThreshold + ρ * δ)) := by
    filter_upwards [self_mem_nhdsWithin, hevδW, hlowCoef, centerZ_config_cap,
      centerZ_fullRank, centerZ_rowMap9_surj, centerZ_active_eventually,
      hsmallEvent] with δ hδmem hδWδ hlowδ hcfgcap hfull hsurj hact hsmall
    intro ρ hρ
    have hδ : 0 < δ := hδmem
    have hsIh := (hW δ hδ hδWδ ρ hρ)
    obtain ⟨hsI, hposWδ⟩ := hsIh
    have hs0 : 0 < sevenThreshold + ρ * δ := lt_of_lt_of_le (by norm_num) hsI.1
    have hcoef := hlowδ ρ hρ
    have hposQδ : 0 < sevenCoef 2 (sevenThreshold + ρ * δ) (codeM + δ) := by
      have := (le_div_iff₀ hδ).mp hcoef
      nlinarith
    rw [centerZ_eq_gapPoints δ]
    have hM1 : codeM + δ < 1 / 4 := by linarith
    have hM0 : 0 < codeM + δ := by linarith [codeM_pos_local, hδ]
    have hcfgZ : Configuration (centerZ δ) := hcfgcap.1
    have hcfgGap : Configuration (gapPoints (codeM + δ) 0) := by
      rwa [← centerZ_eq_gapPoints δ]
    have hfullGap : FullRank (gapPoints (codeM + δ) 0) := by
      rwa [← centerZ_eq_gapPoints δ]
    have hsurjGap : Function.Surjective (rowMap9 (gapPoints (codeM + δ) 0)) := hsurj
    refine ⟨centerW (sevenThreshold + ρ * δ) δ, ?_, ?_, ?_⟩
    · intro i j hij
      constructor
      · intro heq
        have heqZ : ⟪centerZ δ i, centerZ δ j⟫ = codeM + δ := by
          rw [centerZ_eq_gapPoints δ]; exact heq
        have hactpat := (center_active_iff hδ hM1 i j hij).mp heqZ
        rcases hactpat with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · dsimp [centerW, wCenter]; exact hposWδ.2
        · dsimp [centerW, wCenter]; exact hposWδ.2
        · dsimp [centerW, wCenter]; exact hposWδ.2
        · dsimp [centerW, wCenter]; exact hposWδ.1
        · dsimp [centerW, wCenter]; exact hposWδ.1
        · dsimp [centerW, wCenter]; exact hposWδ.1
        · dsimp [centerW, wCenter]; exact hposWδ.1
        · dsimp [centerW, wCenter]; exact hposWδ.1
        · dsimp [centerW, wCenter]; exact hposWδ.1
      · intro hne
        have hnot : ¬ ((i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 3) ∨ (i = 0 ∧ j = 5) ∨
            (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 6) ∨ (i = 2 ∧ j = 3) ∨
            (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 6)) := by
          intro h
          apply hne
          have hZM : ⟪centerZ δ i, centerZ δ j⟫ = codeM + δ :=
            (center_active_iff hδ hM1 i j hij).mpr h
          rw [centerZ_eq_gapPoints δ] at hZM
          exact hZM
        simpa [centerW] using wCenter_eq_zero_of_not_active hnot
    · intro v hv
      have hvZ : Tangent (centerZ δ) v := by rwa [centerZ_eq_gapPoints δ]
      have h := center_first_order hδ hM1 hs0 hvZ
      simpa [centerW, centerZ_eq_gapPoints δ] using h
    · intro v hv hnr hactv
      let X := gapPoints (codeM + δ) 0
      let w := centerW (sevenThreshold + ρ * δ) δ
      have hXZ : X = centerZ δ := (centerZ_eq_gapPoints δ).symm
      have hXunit : ∀ i, ‖X i‖ = 1 := fun i => gapPoints_unit hM0 hM1 i
      have hvK : (⟨v, hv⟩ : tanSub X) ∈ K9 X := by
        rw [K9, LinearMap.mem_ker]
        funext p
        change edgeD X v p.1.1 p.1.2 = 0
        have hinnerZ : ⟪centerZ δ p.1.1, centerZ δ p.1.2⟫ = codeM + δ :=
          (center_active_iff hδ hM1 p.1.1 p.1.2 (S9f_lt p.1 p.2)).mpr (mem_S9f_active p.2)
        have hinner : ⟪X p.1.1, X p.1.2⟫ = codeM + δ := by
          dsimp [X]; rw [← centerZ_eq_gapPoints δ]; exact hinnerZ
        exact hactv p.1.1 p.1.2 (S9f_lt p.1 p.2) hinner
      have hKeq := K9_eq_sup (M := codeM + δ) hM0 hM1 hcfgGap hfullGap hsurjGap
      rw [hKeq] at hvK
      obtain ⟨g, hg, r, hr, hgr⟩ := Submodule.mem_sup.mp hvK
      obtain ⟨z, hz⟩ := hg
      obtain ⟨a, ha⟩ := hr
      have hgval : g.1 = gapDeriv (codeM + δ) z.1 := (congrArg Subtype.val hz).symm
      have hrotval : r.1 = rot X a := (congrArg Subtype.val ha).symm
      have hv_eq : v = gapDeriv (codeM + δ) z.1 + rot X a := by
        rw [← hgval, ← hrotval]
        exact (congrArg Subtype.val hgr).symm
      have hfirstU : firstVar (softExp (sevenThreshold + ρ * δ)) X
          (rotCorr X (gapDeriv (codeM + δ) z.1) (rot X a) (spin a)) +
          ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j),
            w i j * edgeD X (rotCorr X (gapDeriv (codeM + δ) z.1) (rot X a) (spin a)) i j = 0 := by
        have hu : Tangent X (rotCorr X (gapDeriv (codeM + δ) z.1) (rot X a) (spin a)) :=
          rotCorr_tangent X (gapDeriv (codeM + δ) z.1) (rot X a) (spin a)
            (skew_spin a) (fun i => rfl) hXunit
        have huZ : Tangent (centerZ δ) (rotCorr X (gapDeriv (codeM + δ) z.1)
            (rot X a) (spin a)) := by
          rw [← hXZ]; exact hu
        have h := center_first_order hδ hM1 hs0 huZ
        simpa [w, X, centerW, hXZ] using h
      have hrotQ : secondVar (softExp (sevenThreshold + ρ * δ)) X
          (gapDeriv (codeM + δ) z.1 + rot X a) +
          pairVar X w (gapDeriv (codeM + δ) z.1 + rot X a) =
          secondVar (softExp (sevenThreshold + ρ * δ)) X (gapDeriv (codeM + δ) z.1) +
            pairVar X w (gapDeriv (codeM + δ) z.1) := by
        have hlag := lag_rot_add (f := softExp (sevenThreshold + ρ * δ)) (X := X)
          (v := gapDeriv (codeM + δ) z.1) (r := rot X a) (A := spin a) (w := w)
          (skew_spin a) (fun i => rfl) hXunit
        rw [hlag]
        have hz0 := hfirstU
        rw [hz0, add_zero]
      have hz_ne : z.1 ≠ 0 := by
        intro hz0
        apply hnr
        refine ⟨spin a, skew_spin a, fun i => ?_⟩
        rw [hv_eq, hz0, map_zero, zero_add]
        rfl
      have hQv : secondVar (softExp (sevenThreshold + ρ * δ)) X v + pairVar X w v =
          sevenCoef 2 (sevenThreshold + ρ * δ) (codeM + δ) / 3 * gapSquare z.1 := by
        rw [hv_eq, hrotQ]
        have hcvel : gapDeriv (codeM + δ) z.1 = cvel (gapCurve (codeM + δ) z.1) :=
          (cvel_gapCurve_eq (codeM + δ) hM0 hM1 z.1).symm
        rw [hcvel]
        have hQ := center_gap_Q_eq (s := sevenThreshold + ρ * δ) (δ := δ) hs0 hδ hM1 z.2 hcfgZ
        simpa [X, w, centerW, centerZ_eq_gapPoints δ] using hQ
      have hpvM : pairVar X w v =
          ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j),
            w i j * (2 * ⟪v i, v j⟫ - (codeM + δ) * (‖v i‖ ^ 2 + ‖v j‖ ^ 2)) := by
        dsimp [w]
        exact pairVar_centerW_eq_M (s := sevenThreshold + ρ * δ) (δ := δ) (X := X) hXZ hδ hM1 v
      rw [← hpvM]
      rw [hQv]
      exact mul_pos (div_pos hposQδ (by norm_num)) (gapSquare_pos hz_ne)
  exact eventually_nhdsGT_iff_exists.mp hev

/-- The centre branch has uniformly positive contact multipliers for
`center (codeM + δ)`, expressed with the M528 `M3P.positiveContact7`. -/
theorem positiveContact7_center_window (hM521 : M521) (hM523 : M523)
    {ρL ρU : ℝ}
    (hpos : 0 < sevenK + ρL * sevenAs) :
    ∃ δ0, 0 < δ0 ∧ ∀ δ, 0 < δ → δ < δ0 → ∀ ρ ∈ Set.Icc ρL ρU,
      Sphere.Proofs.M528Work.M3P.positiveContact7
        (Sphere.Proofs.M526Work.center (codeM + δ)) (codeM + δ)
        (softExp (sevenThreshold + ρ * δ)) := by
  obtain ⟨δ0, hδ0, h⟩ := positiveContact7_centerZ_window hM521 hM523 hpos
  refine ⟨δ0, hδ0, fun δ hδ hδlt ρ hρ => ?_⟩
  have := h δ hδ hδlt ρ hρ
  -- the two definitions are syntactically identical and `centerZ δ = center (codeM+δ)`
  simpa [Sphere.Proofs.M528Work.M3P.positiveContact7,
    Sphere.Work.M529.positiveContact7, centerZ, Sphere.Proofs.M526Work.center] using this

end Sphere.Proofs.M528Work.M3Win
