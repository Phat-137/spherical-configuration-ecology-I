import SphereWork.M528.D3.UniformFamily
import SphereWork.M528.M3P.Generic

/-!
# Final glue: from uniform ball-minimizer uniqueness and a local energy gap
to uniform local type preservation on a critical window

The two branches are handled separately.  On each branch we assume:
* the geometric package (configuration, cap, full rank, type);
* a uniform ball-minimizer uniqueness statement on some positive ball radius
  (the radius may depend on `δ` and need not be linear in `δ`);
* a strict local-energy gap on the annulus between an arbitrary fixed radius
  and a linear `κ δ` radius, uniform in the exponent parameter `s`;
* uniform collision-freeness.

The gap upgrades shape-closeness at scale `κ δ` to closeness below the
non-quantitative radius of `local_branch_type_uniform_family`.
-/

set_option maxHeartbeats 4000000

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set

namespace Sphere.Proofs.M528Work.M5

open Sphere Sphere.Tasks Sphere.Proofs.M528Work.M3P Sphere.Proofs.M528Work.D3

/-- Minimum energy lower bound from the exponential cap: the penalty is nonnegative. -/
lemma softEnergy_le_EH (f : ℝ → ℝ) (M c H : ℝ) (hc : 0 ≤ c) (hH : 0 < H) (Y : Points 7) :
    Energy (dot f) Y ≤ EH f M c H Y := by
  unfold EH Energy dot cappedPot
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have hnn : 0 ≤ c / H * Real.exp (H * (⟪Y i, Y j⟫ - M)) :=
    mul_nonneg (div_nonneg hc hH.le) (Real.exp_pos _).le
  linarith

/-- Upper bound at any cap-feasible configuration. -/
lemma EH_le_energy_add (f : ℝ → ℝ) (M c H : ℝ) (hc : 0 ≤ c) (hH : 0 < H)
    {Z : Points 7} (hZ : MaxLe Z M) :
    EH f M c H Z ≤ Energy (dot f) Z + 49 * c / H := by
  unfold EH Energy dot cappedPot
  simp only [Finset.sum_add_distrib]
  have hb : (∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
      c / H * Real.exp (H * (⟪Z i, Z j⟫ - M))) ≤ 49 * c / H := by
    calc _ ≤ ∑ i : Fin 7, ∑ _j ∈ Finset.univ.filter (fun j : Fin 7 => i < j), (c / H) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
          have hij : i < j := (Finset.mem_filter.mp hj).2
          have hle : ⟪Z i, Z j⟫ ≤ M := hZ i j hij
          have hexp : Real.exp (H * (⟪Z i, Z j⟫ - M)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hH.le (by linarith))
          calc c / H * Real.exp (H * (⟪Z i, Z j⟫ - M)) ≤ c / H * 1 :=
                mul_le_mul_of_nonneg_left hexp (div_nonneg hc hH.le)
            _ = c / H := mul_one _
      _ ≤ ∑ _i : Fin 7, 7 * (c / H) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hcard : (Finset.univ.filter (fun j : Fin 7 => i < j)).card ≤ 7 := by
            calc _ ≤ Fintype.card (Fin 7) := Finset.card_le_univ _
              _ = 7 := by simp
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (div_nonneg hc hH.le)
      _ = 49 * c / H := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          norm_num
          ring
  linarith [hb]

theorem glue_branches_final
    (hM501 : M501) {c : ℝ} (hc : 0 < c) (hcode : codeM < 1 / 4)
    {Zc Zv : ℝ → Points 7} {s1 s2 : ℝ → ℝ}
    (hgeom_c : ∃ δ1 > 0, ∀ δ, 0 < δ → δ < δ1 →
      Configuration (Zc δ) ∧ MaxLe (Zc δ) (codeM + δ) ∧ FullRank (Zc δ) ∧
        HasType (Zc δ) C3v [1, 3, 3])
    (hgeom_v : ∃ δ1 > 0, ∀ δ, 0 < δ → δ < δ1 →
      Configuration (Zv δ) ∧ MaxLe (Zv δ) (codeM + δ) ∧ FullRank (Zv δ) ∧
        HasType (Zv δ) Cs [1, 1, 1, 2, 2])
    (hdata_c : ∃ δ2 > 0, ∀ δ, 0 < δ → δ < δ2 →
      ∃ (L : Vec 11 →ₗ[ℝ] Points 7) (r H0 : ℝ),
        Function.Injective L ∧ Set.range L = {v | normalSlice (Zc δ) v} ∧ 0 < r ∧
        ∀ H ≥ H0, ∀ s ∈ Set.Icc (s1 δ) (s2 δ),
          ∃ x0 : Vec 11, ‖x0‖ ≤ r ∧
            minimizesBall (Fpen (softExp s) (Zc δ) L (codeM + δ) c H) r x0 ∧
            ∀ z, minimizesBall (Fpen (softExp s) (Zc δ) L (codeM + δ) c H) r z → z = x0)
    (hdata_v : ∃ δ2 > 0, ∀ δ, 0 < δ → δ < δ2 →
      ∃ (L : Vec 11 →ₗ[ℝ] Points 7) (r H0 : ℝ),
        Function.Injective L ∧ Set.range L = {v | normalSlice (Zv δ) v} ∧ 0 < r ∧
        ∀ H ≥ H0, ∀ s ∈ Set.Icc (s1 δ) (s2 δ),
          ∃ x0 : Vec 11, ‖x0‖ ≤ r ∧
            minimizesBall (Fpen (softExp s) (Zv δ) L (codeM + δ) c H) r x0 ∧
            ∀ z, minimizesBall (Fpen (softExp s) (Zv δ) L (codeM + δ) c H) r z → z = x0)
    (hfree_c : ∃ δf > 0, ∀ δ, 0 < δ → δ < δf → ∀ᶠ H in atTop,
      ∀ s ∈ Set.Icc (s1 δ) (s2 δ), ∀ Y ∈ KP,
        EH (softExp s) (codeM + δ) c H Y ≤ EH (softExp s) (codeM + δ) c H (Zc δ) →
          Function.Injective Y)
    (hfree_v : ∃ δf > 0, ∀ δ, 0 < δ → δ < δf → ∀ᶠ H in atTop,
      ∀ s ∈ Set.Icc (s1 δ) (s2 δ), ∀ Y ∈ KP,
        EH (softExp s) (codeM + δ) c H Y ≤ EH (softExp s) (codeM + δ) c H (Zv δ) →
          Function.Injective Y)
    (hgap_c : ∃ κg > 0, ∃ δ3 > 0, ∀ δ, 0 < δ → δ < δ3 → ∀ r0 > 0, r0 ≤ κg * δ →
      ∃ H0 : ℝ, ∀ H ≥ H0, ∀ s ∈ Set.Icc (s1 δ) (s2 δ), ∀ Y : Points 7, Configuration Y →
        r0 ≤ dist (shape Y) (shape (Zc δ)) → dist (shape Y) (shape (Zc δ)) ≤ κg * δ →
        EH (softExp s) (codeM + δ) c H (Zc δ) < EH (softExp s) (codeM + δ) c H Y)
    (hgap_v : ∃ κg > 0, ∃ δ3 > 0, ∀ δ, 0 < δ → δ < δ3 → ∀ r0 > 0, r0 ≤ κg * δ →
      ∃ H0 : ℝ, ∀ H ≥ H0, ∀ s ∈ Set.Icc (s1 δ) (s2 δ), ∀ Y : Points 7, Configuration Y →
        r0 ≤ dist (shape Y) (shape (Zv δ)) → dist (shape Y) (shape (Zv δ)) ≤ κg * δ →
        EH (softExp s) (codeM + δ) c H (Zv δ) < EH (softExp s) (codeM + δ) c H Y) :
    ∃ κ > 0, ∃ δ0 > 0, ∀ δ, 0 < δ → δ < δ0 →
      ∃ H0 : ℝ, ∀ H ≥ H0, ∀ s ∈ Set.Icc (s1 δ) (s2 δ), ∀ Y : Points 7,
        Minimum (dot (cappedPot (softExp s) (codeM + δ) c H)) Y →
          (dist (shape Y) (shape (Zc δ)) < κ * δ → HasType Y C3v [1, 3, 3]) ∧
          (dist (shape Y) (shape (Zv δ)) < κ * δ → HasType Y Cs [1, 1, 1, 2, 2]) := by
  obtain ⟨δ1c, hδ1c, hgc⟩ := hgeom_c
  obtain ⟨δ1v, hδ1v, hgv⟩ := hgeom_v
  obtain ⟨δ2c, hδ2c, hdc⟩ := hdata_c
  obtain ⟨δ2v, hδ2v, hdv⟩ := hdata_v
  obtain ⟨κgc, hκgc, δ3c, hδ3c, hgapc⟩ := hgap_c
  obtain ⟨δfc, hδfc, hfreec⟩ := hfree_c
  obtain ⟨δfv, hδfv, hfreev⟩ := hfree_v
  obtain ⟨κgv, hκgv, δ3v, hδ3v, hgapv⟩ := hgap_v
  let κ : ℝ := min κgc κgv
  have hκpos : 0 < κ := lt_min hκgc hκgv
  let δ0 : ℝ := min (min (min (min (min δ1c δ1v) (min δ2c δ2v)) (min (min δ3c δ3v) 1)) (min δfc δfv)) (1 - codeM)
  have hδ0pos : 0 < δ0 := by
    refine lt_min (lt_min (lt_min (lt_min (lt_min hδ1c hδ1v) (lt_min hδ2c hδ2v))
      (lt_min (lt_min hδ3c hδ3v) zero_lt_one)) (lt_min hδfc hδfv)) ?_
    linarith
  refine ⟨κ, hκpos, δ0, hδ0pos, ?_⟩
  intro δ hδpos hδlt
  have hδlt'' : δ < min (min (min (min δ1c δ1v) (min δ2c δ2v)) (min (min δ3c δ3v) 1)) (min δfc δfv) :=
    lt_of_lt_of_le hδlt (min_le_left _ _)
  have hδlt' : δ < min (min (min δ1c δ1v) (min δ2c δ2v)) (min (min δ3c δ3v) 1) :=
    lt_of_lt_of_le hδlt'' (min_le_left _ _)
  have hδcode : δ < 1 - codeM := lt_of_lt_of_le hδlt (min_le_right _ _)
  have hδ1c' : δ < δ1c := lt_of_lt_of_le hδlt' ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hδ1v' : δ < δ1v := lt_of_lt_of_le hδlt' ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hδ2c' : δ < δ2c := lt_of_lt_of_le hδlt' ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ2v' : δ < δ2v := lt_of_lt_of_le hδlt' ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hδ3c' : δ < δ3c := lt_of_lt_of_le hδlt' ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hδ3v' : δ < δ3v := lt_of_lt_of_le hδlt' ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hδ1' : δ < 1 := lt_of_lt_of_le hδlt' ((min_le_right _ _).trans (min_le_right _ _))
  have hδB : δ < min δfc δfv := lt_of_lt_of_le hδlt'' (min_le_right _ _)
  have hδfc' : δ < δfc := lt_of_lt_of_le hδB (min_le_left _ _)
  have hδfv' : δ < δfv := lt_of_lt_of_le hδB (min_le_right _ _)
  have hMlt : codeM + δ < 1 := by linarith
  obtain ⟨hZc_cfg, hZc_cap, hZc_full, hZc_type⟩ := hgc δ hδpos hδ1c'
  obtain ⟨hZv_cfg, hZv_cap, hZv_full, hZv_type⟩ := hgv δ hδpos hδ1v'
  obtain ⟨Lc, rc, H0bc, hLc_inj, hLc_range, hrc, hbc⟩ := hdc δ hδpos hδ2c'
  obtain ⟨Lv, rv, H0bv, hLv_inj, hLv_range, hrv, hbv⟩ := hdv δ hδpos hδ2v'
  -- apply the uniform local branch type theorem to both branches
  let K : Set ℝ := Set.Icc (s1 δ) (s2 δ)
  have hball_c : ∀ᶠ H in atTop, ∀ s ∈ K, ∃ x0 : Vec 11, ‖x0‖ ≤ rc ∧
      minimizesBall (Fpen (softExp s) (Zc δ) Lc (codeM + δ) c H) rc x0 ∧
      ∀ z, minimizesBall (Fpen (softExp s) (Zc δ) Lc (codeM + δ) c H) rc z → z = x0 := by
    filter_upwards [eventually_ge_atTop H0bc] with H hH s hs
    exact hbc H hH s hs
  have hball_v : ∀ᶠ H in atTop, ∀ s ∈ K, ∃ x0 : Vec 11, ‖x0‖ ≤ rv ∧
      minimizesBall (Fpen (softExp s) (Zv δ) Lv (codeM + δ) c H) rv x0 ∧
      ∀ z, minimizesBall (Fpen (softExp s) (Zv δ) Lv (codeM + δ) c H) rv z → z = x0 := by
    filter_upwards [eventually_ge_atTop H0bv] with H hH s hs
    exact hbv H hH s hs
  obtain ⟨rNear_c, hrNear_c, Htype_c, htypec⟩ :=
    local_branch_type_uniform_family (hM501 := hM501) (M := codeM + δ) (c := c)
      (hM := hMlt) (hc := hc) hZc_cfg hZc_cap hZc_full hLc_inj hLc_range
      hZc_type (K := K) (r := rc) hrc (hfreec δ hδpos hδfc') hball_c
  obtain ⟨rNear_v, hrNear_v, Htype_v, htypev⟩ :=
    local_branch_type_uniform_family (hM501 := hM501) (M := codeM + δ) (c := c)
      (hM := hMlt) (hc := hc) hZv_cfg hZv_cap hZv_full hLv_inj hLv_range
      hZv_type (K := K) (r := rv) hrv (hfreev δ hδpos hδfv') hball_v
  -- gap radii
  let r0c : ℝ := min (rNear_c / 4) (κgc * δ / 2)
  have hr0c_pos : 0 < r0c := lt_min (by positivity) (by positivity)
  have hr0c_le : r0c ≤ κgc * δ := by
    have h1 : r0c ≤ κgc * δ / 2 := min_le_right _ _
    nlinarith [mul_pos hκgc hδpos]
  obtain ⟨Hgc, hgapcδ⟩ := hgapc δ hδpos hδ3c' r0c hr0c_pos hr0c_le
  let r0v : ℝ := min (rNear_v / 4) (κgv * δ / 2)
  have hr0v_pos : 0 < r0v := lt_min (by positivity) (by positivity)
  have hr0v_le : r0v ≤ κgv * δ := by
    have h1 : r0v ≤ κgv * δ / 2 := min_le_right _ _
    nlinarith [mul_pos hκgv hδpos]
  obtain ⟨Hgv, hgapvδ⟩ := hgapv δ hδpos hδ3v' r0v hr0v_pos hr0v_le
  let H0 : ℝ := max (max Htype_c Htype_v) (max Hgc Hgv)
  refine ⟨H0, ?_⟩
  intro H hH s hs Y hY
  have hYcfg : Configuration Y := hY.1
  have hEH_le_c : EH (softExp s) (codeM + δ) c H Y ≤ EH (softExp s) (codeM + δ) c H (Zc δ) :=
    hY.2 (Zc δ) hZc_cfg
  have hEH_le_v : EH (softExp s) (codeM + δ) c H Y ≤ EH (softExp s) (codeM + δ) c H (Zv δ) :=
    hY.2 (Zv δ) hZv_cfg
  have hHc : Htype_c ≤ H := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hH)
  have hHv : Htype_v ≤ H := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hH)
  have hHgc : Hgc ≤ H := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hH)
  have hHgv : Hgv ≤ H := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hH)
  constructor
  · intro hdist
    by_contra hty
    have hdist_lt : dist (shape Y) (shape (Zc δ)) < r0c := by
      by_contra hge
      push_neg at hge
      have hdist_le : dist (shape Y) (shape (Zc δ)) ≤ κgc * δ := by
        calc dist (shape Y) (shape (Zc δ)) ≤ κ * δ := le_of_lt hdist
          _ ≤ κgc * δ := by
            apply mul_le_mul_of_nonneg_right _ hδpos.le
            exact min_le_left _ _
      have hgap := hgapcδ H hHgc s hs Y hYcfg hge hdist_le
      linarith
    have hclose : ∃ Q : O, ∃ σ : Equiv.Perm (Fin 7),
        ∀ i, ‖Zc δ i - Q (Y (σ i))‖ < rNear_c := by
      have hd : dist (shape (Zc δ)) (shape Y) < rNear_c := by
        rw [dist_comm]
        exact lt_of_lt_of_le hdist_lt ((min_le_left _ _).trans (by linarith [hrNear_c]))
      obtain ⟨Q, σ, hQ⟩ := (shape_dist_le_iff (Zc δ) Y (r := dist (shape (Zc δ)) (shape Y)) dist_nonneg).mp le_rfl
      exact ⟨Q, σ, fun i => lt_of_le_of_lt (hQ i) hd⟩
    exact hty (htypec H hHc s hs Y hY hclose)
  · intro hdist
    by_contra hty
    have hdist_lt : dist (shape Y) (shape (Zv δ)) < r0v := by
      by_contra hge
      push_neg at hge
      have hdist_le : dist (shape Y) (shape (Zv δ)) ≤ κgv * δ := by
        calc dist (shape Y) (shape (Zv δ)) ≤ κ * δ := le_of_lt hdist
          _ ≤ κgv * δ := by
            apply mul_le_mul_of_nonneg_right _ hδpos.le
            exact min_le_right _ _
      have hgap := hgapvδ H hHgv s hs Y hYcfg hge hdist_le
      linarith
    have hclose : ∃ Q : O, ∃ σ : Equiv.Perm (Fin 7),
        ∀ i, ‖Zv δ i - Q (Y (σ i))‖ < rNear_v := by
      have hd : dist (shape (Zv δ)) (shape Y) < rNear_v := by
        rw [dist_comm]
        exact lt_of_lt_of_le hdist_lt ((min_le_left _ _).trans (by linarith [hrNear_c]))
      obtain ⟨Q, σ, hQ⟩ := (shape_dist_le_iff (Zv δ) Y (r := dist (shape (Zv δ)) (shape Y)) dist_nonneg).mp le_rfl
      exact ⟨Q, σ, fun i => lt_of_le_of_lt (hQ i) hd⟩
    exact hty (htypev H hHv s hs Y hY hclose)

end Sphere.Proofs.M528Work.M5
