import SphereWork.M528.M3Win.WindowGapBounds
import SphereWork.M528.M3Win.WindowGeometry

/-!
# Window-uniform quantitative KKT data for the centre branch

The Lagrangian second variation of the centre configuration has a uniform
positive lower bound `c δ ‖v‖²` on `normalSlice ∩ ker J`.
-/

set_option maxHeartbeats 800000

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set

namespace Sphere.Proofs.M528Work.M3Win

open Sphere Sphere.Tasks Sphere.Work.M529
open Sphere.Proofs.M529Work.Geo Sphere.Proofs.M529Work.M3

/-- Product inner product on configurations. -/
def pI7 (u v : Points 7) : ℝ := ∑ i, ⟪u i, v i⟫

lemma pI7_nonneg (v : Points 7) : 0 ≤ pI7 v v := by
  unfold pI7
  exact Finset.sum_nonneg fun i _ => by
    rw [real_inner_self_eq_norm_sq]; positivity

lemma norm_sq_le_pI7_self (v : Points 7) : ‖v‖ ^ 2 ≤ pI7 v v := by
  have hQ : 0 ≤ pI7 v v := pI7_nonneg v
  have hnorm : ‖v‖ ≤ Real.sqrt (pI7 v v) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    have hi : ‖v i‖ ^ 2 ≤ pI7 v v := by
      have h := Finset.single_le_sum (f := fun j : Fin 7 => ⟪v j, v j⟫)
        (fun j _ => by rw [real_inner_self_eq_norm_sq]; exact sq_nonneg _)
        (Finset.mem_univ i)
      rw [real_inner_self_eq_norm_sq] at h
      exact h
    calc ‖v i‖ = Real.sqrt (‖v i‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (pI7 v v) := Real.sqrt_le_sqrt hi
  have hl := pow_le_pow_left₀ (norm_nonneg v) hnorm 2
  simpa only [Real.sq_sqrt hQ] using hl

lemma pI7_le_seven_norm_mul (v w : Points 7) : pI7 v w ≤ 7 * ‖v‖ * ‖w‖ := by
  unfold pI7
  calc (∑ i : Fin 7, ⟪v i, w i⟫) ≤ ∑ _i : Fin 7, ‖v‖ * ‖w‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact (real_inner_le_norm (v i) (w i)).trans
          (mul_le_mul (norm_le_pi_norm v i) (norm_le_pi_norm w i)
            (norm_nonneg _) (norm_nonneg _))
    _ = 7 * ‖v‖ * ‖w‖ := by simp [Finset.sum_const, Finset.card_univ]; ring

lemma norm_sq_le_gapSquare_geo (z : Vec 3) :
    ‖z‖ ^ 2 ≤ Sphere.Proofs.M529Work.Geo.gapSquare z := by
  have hQ : 0 ≤ Sphere.Proofs.M529Work.Geo.gapSquare z := by
    unfold Sphere.Proofs.M529Work.Geo.gapSquare
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have hnorm : ‖z‖ ≤ Real.sqrt (Sphere.Proofs.M529Work.Geo.gapSquare z) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    have hi : z i ^ 2 ≤ Sphere.Proofs.M529Work.Geo.gapSquare z := by
      unfold Sphere.Proofs.M529Work.Geo.gapSquare
      exact Finset.single_le_sum (f := fun j : Fin 3 => z j ^ 2)
        (fun j _ => sq_nonneg (z j)) (Finset.mem_univ i)
    calc ‖z i‖ = Real.sqrt (‖z i‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ = Real.sqrt (z i ^ 2) := by rw [Real.norm_eq_abs, sq_abs]
      _ ≤ _ := Real.sqrt_le_sqrt hi
  have hl := pow_le_pow_left₀ (norm_nonneg z) hnorm 2
  simpa only [Real.sq_sqrt hQ] using hl

/-- Equality of the centre Lagrangian second variation with the gap quadratic form,
for every tangent vector whose nine active contact derivatives vanish. -/
lemma center_secondVar_eq_gap
    {δ s : ℝ}
    (hs0 : 0 < s) (hδ : 0 < δ) (hM1 : codeM + δ < 1 / 4)
    (hcfgZ : Configuration (centerZ δ))
    (hcfgGap : Configuration (gapPoints (codeM + δ) 0))
    (hfullGap : FullRank (gapPoints (codeM + δ) 0))
    (hsurjGap : Function.Surjective (rowMap9 (gapPoints (codeM + δ) 0)))
    {v : Points 7} (hv : Tangent (centerZ δ) v)
    (hactv : ∀ i j : Fin 7, i < j → ⟪centerZ δ i, centerZ δ j⟫ = codeM + δ →
      edgeD (centerZ δ) v i j = 0) :
    ∃ z : Vec 3, (∑ i, z i) = 0 ∧
      (∃ a : E, v = gapDeriv (codeM + δ) z + rot (centerZ δ) a) ∧
      secondVar (softExp s) (centerZ δ) v +
        ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j),
          centerW s δ i j * (2 * ⟪v i, v j⟫ -
            (codeM + δ) * (‖v i‖ ^ 2 + ‖v j‖ ^ 2)) =
        sevenCoef 2 s (codeM + δ) / 3 * gapSquare z := by
  let M := codeM + δ
  let X := gapPoints M 0
  have hM0 : 0 < M := by dsimp [M]; linarith [codeM_pos_local, hδ]
  have hXZ : X = centerZ δ := (centerZ_eq_gapPoints δ).symm
  have hXunit : ∀ i, ‖X i‖ = 1 := fun i => gapPoints_unit hM0 hM1 i
  have hvX : Tangent X v := by rw [hXZ]; exact hv
  have hactvX : ∀ i j : Fin 7, i < j → ⟪X i, X j⟫ = M → edgeD X v i j = 0 := by
    intro i j hij heq
    rw [hXZ] at heq ⊢
    exact hactv i j hij heq
  let w := centerW s δ
  have hvK : (⟨v, hvX⟩ : tanSub X) ∈ K9 X := by
    rw [K9, LinearMap.mem_ker]
    funext p
    change edgeD X v p.1.1 p.1.2 = 0
    exact hactvX p.1.1 p.1.2 (S9f_lt p.1 p.2) (by
      rw [hXZ]
      exact (center_active_iff hδ hM1 p.1.1 p.1.2 (S9f_lt p.1 p.2)).mpr (mem_S9f_active p.2))
  have hKeq := K9_eq_sup (M := codeM + δ) hM0 hM1 hcfgGap hfullGap hsurjGap
  rw [hKeq] at hvK
  obtain ⟨g, hg, r, hr, hgr⟩ := Submodule.mem_sup.mp hvK
  obtain ⟨z, hz⟩ := hg
  obtain ⟨a, ha⟩ := hr
  have hgval : g.1 = gapDeriv M z.1 := (congrArg Subtype.val hz).symm
  have hrotval : r.1 = rot X a := (congrArg Subtype.val ha).symm
  have hv_eq : v = gapDeriv M z.1 + rot X a := by
    rw [← hgval, ← hrotval]
    exact (congrArg Subtype.val hgr).symm
  have hfirstU : firstVar (softExp s) X (rotCorr X (gapDeriv M z.1) (rot X a) (spin a)) +
      ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        w i j * edgeD X (rotCorr X (gapDeriv M z.1) (rot X a) (spin a)) i j = 0 := by
    have hu : Tangent X (rotCorr X (gapDeriv M z.1) (rot X a) (spin a)) :=
      rotCorr_tangent X (gapDeriv M z.1) (rot X a) (spin a) (skew_spin a)
        (fun i => rfl) hXunit
    have huZ : Tangent (centerZ δ) (rotCorr X (gapDeriv M z.1) (rot X a) (spin a)) := by
      rw [← hXZ]; exact hu
    have h := center_first_order hδ hM1 hs0 huZ
    simpa [w, X, centerW, hXZ] using h
  have hrotQ : secondVar (softExp s) X (gapDeriv M z.1 + rot X a) +
      pairVar X w (gapDeriv M z.1 + rot X a) =
      secondVar (softExp s) X (gapDeriv M z.1) + pairVar X w (gapDeriv M z.1) := by
    have hlag := lag_rot_add (f := softExp s) (X := X) (v := gapDeriv M z.1)
      (r := rot X a) (A := spin a) (w := w) (skew_spin a) (fun i => rfl) hXunit
    rw [hlag]
    rw [hfirstU, add_zero]
  have hQv : secondVar (softExp s) X v + pairVar X w v =
      sevenCoef 2 s (codeM + δ) / 3 * gapSquare z.1 := by
    rw [hv_eq, hrotQ]
    have hcvel : gapDeriv M z.1 = cvel (gapCurve M z.1) :=
      (cvel_gapCurve_eq M hM0 hM1 z.1).symm
    rw [hcvel]
    have hQ := center_gap_Q_eq (s := s) (δ := δ) hs0 hδ hM1 z.2 hcfgZ
    rw [← hXZ] at hQ
    simpa [w, M] using hQ
  have hpvM : pairVar X w v =
      ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        w i j * (2 * ⟪v i, v j⟫ - (codeM + δ) * (‖v i‖ ^ 2 + ‖v j‖ ^ 2)) := by
    dsimp [w]
    exact pairVar_centerW_eq_M (s := s) (δ := δ) (X := X) hXZ hδ hM1 v
  have hQv' : secondVar (softExp s) (centerZ δ) v + pairVar (centerZ δ) w v =
      sevenCoef 2 s (codeM + δ) / 3 * gapSquare z.1 := by
    rw [← hXZ]
    exact hQv
  have hpvM' : pairVar (centerZ δ) w v =
      ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        w i j * (2 * ⟪v i, v j⟫ - (codeM + δ) * (‖v i‖ ^ 2 + ‖v j‖ ^ 2)) := by
    rw [← hXZ]
    exact hpvM
  refine ⟨z.1, z.2, ⟨a, ?_⟩, ?_⟩
  · rw [← hXZ]
    exact hv_eq
  · rw [← hpvM']
    exact hQv' 

/-- Quantitative lower bound for the centre constraint Hessian on the active kernel,
uniform on the moving critical window. -/
theorem center_secondVar_lower_window
    (hM521 : M521) (hM523 : M523) {ρL ρU : ℝ}
    (hpos : 0 < sevenK + ρL * sevenAs) :
    ∃ δ0 > 0, ∃ c0 > 0, ∀ δ, 0 < δ → δ < δ0 → ∀ ρ ∈ Set.Icc ρL ρU,
      let s := sevenThreshold + ρ * δ
      let M := codeM + δ
      let Z := centerZ δ
      ∀ v : Points 7, Tangent Z v → normalSlice Z v →
        (∀ i j : Fin 7, i < j → ⟪Z i, Z j⟫ = M → edgeD Z v i j = 0) →
        c0 * δ * ‖v‖ ^ 2 ≤ secondVar (softExp s) Z v +
          ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j),
            centerW s δ i j * (2 * ⟪v i, v j⟫ - M * (‖v i‖ ^ 2 + ‖v j‖ ^ 2)) := by
  obtain ⟨cQ, hcQpos, hlowQev⟩ :=
    sevenCoef_two_window_pos_lower hM523 hpos
  obtain ⟨δQ, hδQpos, hlowQ⟩ := eventually_nhdsGT_iff_exists.mp hlowQev
  obtain ⟨δW, hδWpos, hW⟩ := center_weights_pos_window hM521 hM523
  obtain ⟨Cg, hCgpos, εg, hεgpos, hgap⟩ := gapDeriv_norm_bound
  obtain ⟨δcfg, hδcfgpos, hcfg⟩ := eventually_nhdsGT_iff_exists.mp centerZ_config_cap
  obtain ⟨δfull, hδfullpos, hfull⟩ :=
    eventually_nhdsGT_iff_exists.mp centerZ_rowMap9_surj
  obtain ⟨δact, hδactpos, hact⟩ := eventually_nhdsGT_iff_exists.mp centerZ_active_eventually
  let δ0 : ℝ := min (min (min (min (min (min δW δcfg) (min δfull δact)) δQ) εg)
    (1 / 4 - codeM)) (1 / 2)
  have hδ0pos : 0 < δ0 := by
    dsimp [δ0]
    refine lt_min (lt_min (lt_min (lt_min (lt_min (lt_min hδWpos hδcfgpos)
      (lt_min hδfullpos hδactpos)) hδQpos) hεgpos) (by linarith [codeM_quarter_local]))
      (by norm_num)
  refine ⟨δ0, hδ0pos, (cQ / 3) * (1 / (49 * Cg ^ 2)), by positivity, ?_⟩
  intro δ hδ hδlt ρ hρ
  dsimp only
  have hb := hδlt
  simp only [δ0, lt_min_iff] at hb
  rcases hb with ⟨⟨⟨⟨⟨⟨hδW', hδcfg'⟩, hδfull', hδact'⟩, hδQ'⟩, hδεg'⟩, hδq⟩, hδhalf⟩
  obtain ⟨hsI, hposW⟩ := hW δ hδ hδW' ρ hρ
  have hs0 : 0 < sevenThreshold + ρ * δ := lt_of_lt_of_le (by norm_num) hsI.1
  have hcoef := hlowQ δ hδ hδQ' ρ hρ
  have hcoefM : cQ * δ ≤ sevenCoef 2 (sevenThreshold + ρ * δ) (codeM + δ) := by
    have := (le_div_iff₀ hδ).mp hcoef
    nlinarith
  have hM0 : 0 < codeM + δ := by linarith [codeM_pos_local, hδ]
  have hM1 : codeM + δ < 1 / 4 := by linarith
  have hcfgδ := hcfg δ hδ hδcfg'
  have hsurjδ := hfull δ hδ hδfull'
  have hactδ := hact δ hδ hδact'
  have hcfgZ : Configuration (centerZ δ) := hcfgδ.1
  have hcfgGap : Configuration (gapPoints (codeM + δ) 0) := by
    rwa [centerZ_eq_gapPoints δ] at hcfgZ
  have hsurjGap : Function.Surjective (rowMap9 (gapPoints (codeM + δ) 0)) := hsurjδ
  have hfullGap : FullRank (gapPoints (codeM + δ) 0) := by
    rw [← centerZ_eq_gapPoints δ]
    exact Sphere.Proofs.M528Work.M3P.fullRank_center hM0 (by linarith)
  intro v hvZ hnorm hactv
  obtain ⟨z, hzsum, ⟨a, hveq⟩, heq⟩ :=
    center_secondVar_eq_gap hs0 hδ hM1 hcfgZ hcfgGap hfullGap hsurjGap hvZ hactv
  have hrotRot : Rotational (centerZ δ) (rot (centerZ δ) a) :=
    ⟨spin a, skew_spin a, fun i => rfl⟩
  have hperp : pI7 v (rot (centerZ δ) a) = 0 := hnorm.2 _ hrotRot
  have hpv : pI7 v v = pI7 v (gapDeriv (codeM + δ) z) := by
    calc pI7 v v = pI7 v (gapDeriv (codeM + δ) z + rot (centerZ δ) a) := by rw [hveq]
      _ = pI7 v (gapDeriv (codeM + δ) z) + pI7 v (rot (centerZ δ) a) := by
            unfold pI7
            simp only [Pi.add_apply, inner_add_right, Finset.sum_add_distrib]
      _ = pI7 v (gapDeriv (codeM + δ) z) := by rw [hperp, add_zero]
  have hgapM : ‖gapDeriv (codeM + δ) z‖ ≤ Cg * ‖z‖ := by
    apply hgap (codeM + δ)
    · linarith [codeM_pos_local, hδ]
    · have : δ ≤ εg := le_of_lt hδεg'
      linarith
  have hv_le : ‖v‖ ≤ 7 * Cg * ‖z‖ := by
    by_cases hv0 : ‖v‖ = 0
    · rw [hv0]; positivity
    · have hvpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
      have h1 : ‖v‖ ^ 2 ≤ pI7 v (gapDeriv (codeM + δ) z) := by
        rw [← hpv]; exact norm_sq_le_pI7_self v
      have h2 : pI7 v (gapDeriv (codeM + δ) z) ≤ 7 * ‖v‖ * (Cg * ‖z‖) := by
        refine (pI7_le_seven_norm_mul v _).trans ?_
        have := mul_le_mul_of_nonneg_left hgapM (by positivity : 0 ≤ 7 * ‖v‖)
        nlinarith [norm_nonneg v]
      have h3 : ‖v‖ ^ 2 ≤ 7 * ‖v‖ * (Cg * ‖z‖) := h1.trans h2
      have h4 : ‖v‖ * ‖v‖ ≤ ‖v‖ * (7 * Cg * ‖z‖) := by nlinarith
      exact le_of_mul_le_mul_left h4 hvpos
  have hv_sq : ‖v‖ ^ 2 ≤ 49 * Cg ^ 2 * Sphere.Proofs.M529Work.Geo.gapSquare z := by
    have h1 : ‖v‖ ^ 2 ≤ (7 * Cg * ‖z‖) ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg v) hv_le 2
      simpa using this
    have h2 : ‖z‖ ^ 2 ≤ Sphere.Proofs.M529Work.Geo.gapSquare z := norm_sq_le_gapSquare_geo z
    nlinarith [hCgpos]
  have hQeq : secondVar (softExp (sevenThreshold + ρ * δ)) (centerZ δ) v +
      ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        centerW (sevenThreshold + ρ * δ) δ i j *
          (2 * ⟪v i, v j⟫ - (codeM + δ) * (‖v i‖ ^ 2 + ‖v j‖ ^ 2)) =
      sevenCoef 2 (sevenThreshold + ρ * δ) (codeM + δ) / 3 *
        Sphere.Proofs.M529Work.Geo.gapSquare z := heq
  rw [hQeq]
  have hA : ((cQ / 3) * (1 / (49 * Cg ^ 2))) * δ * ‖v‖ ^ 2 =
      (cQ * δ / 3) * (1 / (49 * Cg ^ 2)) * ‖v‖ ^ 2 := by ring
  rw [hA]
  have h1 : cQ * δ / 3 ≤ sevenCoef 2 (sevenThreshold + ρ * δ) (codeM + δ) / 3 := by
    gcongr
  have h2 : (cQ * δ / 3) * (1 / (49 * Cg ^ 2)) * ‖v‖ ^ 2 ≤
      (sevenCoef 2 (sevenThreshold + ρ * δ) (codeM + δ) / 3) *
        (1 / (49 * Cg ^ 2)) * ‖v‖ ^ 2 := by
    have h2 := mul_le_mul_of_nonneg_right h1
      (show 0 ≤ (1 / (49 * Cg ^ 2)) * ‖v‖ ^ 2 by positivity)
    simpa [mul_assoc] using h2
  have hGsq : (1 / (49 * Cg ^ 2)) * ‖v‖ ^ 2 ≤
      Sphere.Proofs.M529Work.Geo.gapSquare z := by
    have hCg2pos : 0 < 49 * Cg ^ 2 := by positivity
    rw [one_div, inv_mul_eq_div]
    exact (div_le_iff₀ hCg2pos).mpr (by nlinarith [hv_sq])
  have h3 : (sevenCoef 2 (sevenThreshold + ρ * δ) (codeM + δ) / 3) *
        (1 / (49 * Cg ^ 2)) * ‖v‖ ^ 2 ≤
      (sevenCoef 2 (sevenThreshold + ρ * δ) (codeM + δ) / 3) *
        Sphere.Proofs.M529Work.Geo.gapSquare z := by
    have hnn : 0 ≤ sevenCoef 2 (sevenThreshold + ρ * δ) (codeM + δ) / 3 := by
      have h0 : 0 ≤ sevenCoef 2 (sevenThreshold + ρ * δ) (codeM + δ) := by
        have hprod : 0 ≤ cQ * δ := mul_nonneg hcQpos.le hδ.le
        linarith
      exact div_nonneg h0 (by norm_num)
    have := mul_le_mul_of_nonneg_left hGsq hnn
    nlinarith
  linarith

end Sphere.Proofs.M528Work.M3Win
