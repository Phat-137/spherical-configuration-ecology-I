import SphereWork.M528.M3Inv.QuantInv

/-!
# Quantitative expansion in the slack coordinates of the seven-point facet

We specialise the quantitative inverse estimates to the parametrisation
`q ↦ slackInverse (δ, q)` of the cap-feasible facet at fixed `δ`, with base
point `rootParam δ = slackInverse (δ, 0)`.
-/

set_option maxHeartbeats 2000000

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set

namespace Sphere.Proofs.M528Work.M3Inv

open Sphere Sphere.Tasks Sphere.Proofs.M527Work

/-- A point of the facet with cap parameter `codeM + δ` and the two lower
slacks `q`. -/
def slackPt (δ : ℝ) (q : ℝ × ℝ) : Facet := slackInverse (δ, q)

lemma slackPt_zero (δ : ℝ) : slackPt δ (0, 0) = rootParam δ := rfl

/-- Local right-inverse property of the slack map in a ball. -/
lemma slackMap_slackInverse_of_small :
    ∃ r > 0, ∀ y : Facet, ‖y‖ < r → slackMap (slackInverse y) = y := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.mp slack_inverse_right
  refine ⟨r, hr, fun y hy => ?_⟩
  exact h y (by simpa [Metric.mem_ball, dist_eq_norm] using hy)

/-- Quantitative expansion of the slack inverse map at the origin, uniform in
`δ` and in the slack `q`. -/
theorem slackPt_expansion :
    ∃ r > 0, ∃ M > 0, ∀ δ : ℝ, ∀ q : ℝ × ℝ, |δ| < r → ‖q‖ < r →
      ‖slackPt δ q - slackPt δ (0, 0) - slackA.symm (0, q)‖ ≤
        M * (|δ| + ‖q‖) * ‖q‖ := by
  obtain ⟨rexp, hrexp, Mexp, hMexp, hexp⟩ := slackMap_expansion
  obtain ⟨rinv, hrinv, Cinv, hCinv, hinv⟩ := slackInverse_bound
  obtain ⟨rright, hrright, hright⟩ := slackMap_slackInverse_of_small
  let A : Facet →L[ℝ] Facet := slackA.symm
  let CA : ℝ := ‖A‖
  let D : ℝ := 32 * (Mexp + 1) * (Cinv + 1) * (CA + 1) + 1
  have hDpos : 0 < D := by dsimp [D]; positivity
  let r : ℝ := min (min (rinv / 4) (rright / 4))
    (min (rexp / (16 * (Cinv + 1))) (1 / D))
  have hrpos : 0 < r := by
    dsimp [r]
    have h1 : 0 < rinv / 4 := by positivity
    have h2 : 0 < rright / 4 := by positivity
    have h3 : 0 < rexp / (16 * (Cinv + 1)) := by positivity
    have h4 : 0 < 1 / D := by positivity
    exact lt_min (lt_min h1 h2) (lt_min h3 h4)
  have hr_le_rinv4 : r ≤ rinv / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hr_le_rright4 : r ≤ rright / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hr_le_rexp : r ≤ rexp / (16 * (Cinv + 1)) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hr_le_small : r ≤ 1 / D := (min_le_right _ _).trans (min_le_right _ _)
  -- diverging into the main estimate
  refine ⟨r, hrpos, 4 * Mexp * Cinv * CA + 1, by positivity, fun δ q hδ hq => ?_⟩
  have hprod_le : ∀ (a : ℝ) (b : ℝ × ℝ), ‖((a : ℝ), b)‖ ≤ |a| + ‖b‖ := by
    intro a b
    rw [Prod.norm_def, Real.norm_eq_abs]
    exact max_le (by linarith [norm_nonneg b]) (by linarith [abs_nonneg a])
  have hprod0 : ‖((δ : ℝ), ((0 : ℝ), (0 : ℝ)))‖ = |δ| := by
    rw [Prod.norm_def]
    simp [Real.norm_eq_abs]
  have hsum_lt : |δ| + ‖q‖ < 2 * r := by linarith
  have hy_lt : ‖((δ : ℝ), q)‖ < rinv := by
    have h1 : ‖((δ : ℝ), q)‖ ≤ |δ| + ‖q‖ := hprod_le δ q
    have h2 : 2 * r ≤ rinv / 2 := by
      have := mul_le_mul_of_nonneg_left hr_le_rinv4 (by norm_num : (0 : ℝ) ≤ 2)
      linarith
    linarith
  have hy0_lt : ‖((δ : ℝ), ((0 : ℝ), (0 : ℝ)))‖ < rinv := by
    rw [hprod0]; have := hr_le_rinv4; linarith
  have hbound_p : ‖slackPt δ q‖ ≤ Cinv * ‖((δ : ℝ), q)‖ := hinv _ hy_lt
  have hbound_p0 : ‖slackPt δ (0, 0)‖ ≤ Cinv * ‖((δ : ℝ), ((0 : ℝ), (0 : ℝ)))‖ :=
    hinv _ hy0_lt
  have hp_le : ‖slackPt δ q‖ ≤ Cinv * (|δ| + ‖q‖) :=
    hbound_p.trans (mul_le_mul_of_nonneg_left (hprod_le δ q) hCinv.le)
  have hp0_le : ‖slackPt δ (0, 0)‖ ≤ Cinv * |δ| := by
    have := hbound_p0; rwa [hprod0] at this
  have hy_smallright : ‖((δ : ℝ), q)‖ < rright := by
    have h1 : ‖((δ : ℝ), q)‖ ≤ |δ| + ‖q‖ := hprod_le δ q
    have h2 : 2 * r ≤ rright / 2 := by
      have := mul_le_mul_of_nonneg_left hr_le_rright4 (by norm_num : (0 : ℝ) ≤ 2)
      linarith
    linarith
  have hy0_smallright : ‖((δ : ℝ), ((0 : ℝ), (0 : ℝ)))‖ < rright := by
    rw [hprod0]; have := hr_le_rright4; linarith
  have hmapp : slackMap (slackPt δ q) = (δ, q) := by
    simpa [slackPt] using hright ((δ : ℝ), q) hy_smallright
  have hmapp0 : slackMap (slackPt δ (0, 0)) = (δ, ((0 : ℝ), (0 : ℝ))) := by
    simpa [slackPt] using hright ((δ : ℝ), ((0 : ℝ), (0 : ℝ))) hy0_smallright
  have hkey : Cinv * (2 * r) ≤ rexp / 8 := by
    have h1 : Cinv * (2 * r) ≤ Cinv * (2 * (rexp / (16 * (Cinv + 1)))) :=
      mul_le_mul_of_nonneg_left (by nlinarith [hr_le_rexp]) hCinv.le
    have h2 : Cinv * (2 * (rexp / (16 * (Cinv + 1)))) =
        (Cinv / (8 * (Cinv + 1))) * rexp := by
      field_simp [show Cinv + 1 ≠ 0 by positivity]
      ring
    rw [h2] at h1
    have h3 : Cinv / (8 * (Cinv + 1)) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [hCinv]
    nlinarith [h1, h3, hrexp]
  have hp_rexp : ‖slackPt δ q‖ < rexp := by
    have h2 : Cinv * (|δ| + ‖q‖) ≤ Cinv * (2 * r) :=
      mul_le_mul_of_nonneg_left hsum_lt.le hCinv.le
    nlinarith [hp_le, hkey, hrexp]
  have hp0_rexp : ‖slackPt δ (0, 0)‖ < rexp := by
    have hδ2 : |δ| ≤ 2 * r := by linarith
    have h2 : Cinv * |δ| ≤ Cinv * (2 * r) :=
      mul_le_mul_of_nonneg_left hδ2 hCinv.le
    nlinarith [hp0_le, hkey, hrexp]
  have hexpand := hexp (slackPt δ q) (slackPt δ (0, 0)) hp_rexp hp0_rexp
  have hdiffmap : slackMap (slackPt δ q) - slackMap (slackPt δ (0, 0)) = (0, q) := by
    rw [hmapp, hmapp0]
    ext <;> simp
  rw [hdiffmap] at hexpand
  have hsum_norm : ‖slackPt δ q‖ + ‖slackPt δ (0, 0)‖ ≤ 2 * Cinv * (|δ| + ‖q‖) := by
    have h3 : |δ| ≤ |δ| + ‖q‖ := by linarith [norm_nonneg q]
    nlinarith [hp_le, hp0_le]
  have hsum_le4 : ‖slackPt δ q‖ + ‖slackPt δ (0, 0)‖ ≤ 4 * Cinv * r := by
    nlinarith [hsum_norm, hsum_lt, hCinv.le]
  -- coefficient estimate
  have hcoef : Mexp * (‖slackPt δ q‖ + ‖slackPt δ (0, 0)‖) ≤ 1 / 2 := by
    have h1 : Mexp * (‖slackPt δ q‖ + ‖slackPt δ (0, 0)‖) ≤ Mexp * (4 * Cinv * r) :=
      mul_le_mul_of_nonneg_left hsum_le4 hMexp.le
    have h2 : Mexp * (4 * Cinv * r) ≤ 1 / 2 := by
      have h2a : Mexp * (4 * Cinv * r) ≤ Mexp * (4 * Cinv * (1 / D)) := by
        have := mul_le_mul_of_nonneg_left hr_le_small (by positivity : (0 : ℝ) ≤ 4 * Cinv)
        have hMexpnn := hMexp.le
        nlinarith [this, hMexp]
      have h2b : Mexp * (4 * Cinv * (1 / D)) ≤ 1 / 2 := by
        have heq : Mexp * (4 * Cinv * (1 / D)) = (4 * Mexp * Cinv) / D := by ring
        rw [heq, div_le_iff₀ hDpos]
        dsimp [D]
        nlinarith [hMexp, hCinv, norm_nonneg A]
      linarith
    linarith
  -- bound the distance between the two facet points
  have hdist_le : ‖slackPt δ q - slackPt δ (0, 0)‖ ≤ 2 * CA * ‖q‖ := by
    have hAnorm : ‖A (0, q)‖ ≤ CA * ‖q‖ := by
      have h1 : ‖((0 : ℝ), q)‖ = ‖q‖ := by
        rw [Prod.norm_def]; simp
      calc ‖A (0, q)‖ ≤ CA * ‖((0 : ℝ), q)‖ := A.le_opNorm (0, q)
        _ = CA * ‖q‖ := by rw [h1]
    have hrepr : slackPt δ q - slackPt δ (0, 0) =
        A (0, q) + (slackPt δ q - slackPt δ (0, 0) - A (0, q)) := by abel
    have htri : ‖slackPt δ q - slackPt δ (0, 0)‖ ≤
        ‖A (0, q)‖ + ‖slackPt δ q - slackPt δ (0, 0) - A (0, q)‖ := by
      calc ‖slackPt δ q - slackPt δ (0, 0)‖
          = ‖A (0, q) + (slackPt δ q - slackPt δ (0, 0) - A (0, q))‖ := congrArg norm hrepr
        _ ≤ ‖A (0, q)‖ + ‖slackPt δ q - slackPt δ (0, 0) - A (0, q)‖ := norm_add_le _ _
    have h2 : ‖slackPt δ q - slackPt δ (0, 0) - A (0, q)‖ ≤
        (1 / 2) * ‖slackPt δ q - slackPt δ (0, 0)‖ := by
      calc _ ≤ Mexp * (‖slackPt δ q‖ + ‖slackPt δ (0, 0)‖) *
            ‖slackPt δ q - slackPt δ (0, 0)‖ := hexpand
        _ ≤ (1 / 2) * ‖slackPt δ q - slackPt δ (0, 0)‖ := by
            exact mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
    linarith
  -- final estimate
  have hMle : Mexp * (‖slackPt δ q‖ + ‖slackPt δ (0, 0)‖) ≤ Mexp * (2 * Cinv * (|δ| + ‖q‖)) :=
    mul_le_mul_of_nonneg_left hsum_norm hMexp.le
  have hfinal1 : Mexp * (‖slackPt δ q‖ + ‖slackPt δ (0, 0)‖) *
      ‖slackPt δ q - slackPt δ (0, 0)‖ ≤
      (4 * Mexp * Cinv * CA) * ((|δ| + ‖q‖) * ‖q‖) := by
    have hdistnn := norm_nonneg (slackPt δ q - slackPt δ (0, 0))
    have hqnn := norm_nonneg q
    have h1 := mul_le_mul hMle hdist_le hdistnn (by positivity : (0 : ℝ) ≤ Mexp * (2 * Cinv * (|δ| + ‖q‖)))
    calc Mexp * (‖slackPt δ q‖ + ‖slackPt δ (0, 0)‖) *
          ‖slackPt δ q - slackPt δ (0, 0)‖
        ≤ (Mexp * (2 * Cinv * (|δ| + ‖q‖))) * (2 * CA * ‖q‖) := h1
      _ = (4 * Mexp * Cinv * CA) * ((|δ| + ‖q‖) * ‖q‖) := by ring
  calc ‖slackPt δ q - slackPt δ (0, 0) - slackA.symm (0, q)‖
      ≤ Mexp * (‖slackPt δ q‖ + ‖slackPt δ (0, 0)‖) *
          ‖slackPt δ q - slackPt δ (0, 0)‖ := hexpand
    _ ≤ (4 * Mexp * Cinv * CA) * ((|δ| + ‖q‖) * ‖q‖) := hfinal1
    _ ≤ (4 * Mexp * Cinv * CA + 1) * (|δ| + ‖q‖) * ‖q‖ := by
        have hnn : 0 ≤ (|δ| + ‖q‖) * ‖q‖ := by positivity
        nlinarith


/-- First-order Taylor expansion of an arbitrary `C^2` function composed with
the slack parametrisation at the vertex. -/
theorem slackPt_taylor2 (F : Facet → ℝ) {δ : ℝ}
    (hF : ContDiffAt ℝ 2 F (rootParam δ)) :
    ∃ r > 0, ∃ C > 0, ∀ q : ℝ × ℝ, |δ| < r → ‖q‖ < r →
      |F (slackPt δ q) - F (rootParam δ) -
          fderiv ℝ F (rootParam δ) (slackA.symm (0, q))| ≤
        C * (|δ| + ‖q‖) * ‖q‖ := by
  obtain ⟨r1, hr1, M1, hM1, hexp⟩ := slackPt_expansion
  obtain ⟨r2, hr2, M2, hM2, htay⟩ := local_taylor2 hF
  let A : Facet →L[ℝ] Facet := slackA.symm
  let CA : ℝ := ‖A‖
  let DF : ℝ := ‖fderiv ℝ F (rootParam δ)‖
  let r : ℝ := min (min r1 (1 / (2 * (M1 + 1))))
    (min (r2 / (2 * (CA + 1))) 1)
  have hrpos : 0 < r := by
    dsimp [r]
    have h1 : 0 < r1 := hr1
    have h2 : 0 < 1 / (2 * (M1 + 1)) := by positivity
    have h3 : 0 < r2 / (2 * (CA + 1)) := by positivity
    have h4 : (0 : ℝ) < 1 := by norm_num
    exact lt_min (lt_min h1 h2) (lt_min h3 h4)
  have hr1 : r ≤ r1 := (min_le_left _ _).trans (min_le_left _ _)
  have hrM : r ≤ 1 / (2 * (M1 + 1)) := (min_le_left _ _).trans (min_le_right _ _)
  have hr2' : r ≤ r2 / (2 * (CA + 1)) := (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨r, hrpos, M2 * (CA + 1) ^ 2 + DF * M1 + 1, by positivity, fun q hδ hq => ?_⟩
  have hr1' : r ≤ r1 := hr1
  have hsum_lt : |δ| + ‖q‖ < 2 * r := by linarith [abs_nonneg δ, norm_nonneg q, hδ, hq]
  have hexpand := hexp δ q (by linarith [hδ, hr1]) (by linarith [hq, hr1])
  -- write p-p0 - A(0,q) = error
  let p : Facet := slackPt δ q
  let p0 : Facet := rootParam δ
  have hp0eq : slackPt δ (0, 0) = p0 := rfl
  let e : Facet := p - p0 - A (0, q)
  have he : ‖e‖ ≤ M1 * (|δ| + ‖q‖) * ‖q‖ := by
    have h := hexpand
    simp only [slackPt_zero] at h ⊢
    exact h
  have hAq_le : ‖A (0, q)‖ ≤ CA * ‖q‖ := by
    have h1 : ‖((0 : ℝ), q)‖ = ‖q‖ := by rw [Prod.norm_def]; simp
    calc ‖A (0, q)‖ ≤ CA * ‖((0 : ℝ), q)‖ := A.le_opNorm (0, q)
      _ = CA * ‖q‖ := by rw [h1]
  have he_le : ‖e‖ ≤ M1 * (2 * r) * ‖q‖ := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_lt.le (show 0 ≤ M1 by linarith)) (norm_nonneg q)
    nlinarith [he, hM1, norm_nonneg q]
  have hdist : ‖p - p0‖ ≤ (CA + 1) * ‖q‖ := by
    have hrepr : p - p0 = A (0, q) + e := by dsimp [e]; abel
    have htri : ‖p - p0‖ ≤ ‖A (0, q)‖ + ‖e‖ := by
      calc ‖p - p0‖ = ‖A (0, q) + e‖ := congrArg norm hrepr
        _ ≤ ‖A (0, q)‖ + ‖e‖ := norm_add_le _ _
    have hrMle : M1 * (2 * r) ≤ 1 := by
      have h2M : 2 * r ≤ 1 / (M1 + 1) := by
        have := mul_le_mul_of_nonneg_left hrM (by norm_num : (0:ℝ) ≤ 2)
        have heq : 2 * (1 / (2 * (M1 + 1))) = 1 / (M1 + 1) := by field_simp
        linarith
      have hpos : 0 < M1 + 1 := by linarith
      calc M1 * (2 * r) ≤ M1 * (1 / (M1 + 1)) := mul_le_mul_of_nonneg_left h2M hM1.le
        _ ≤ 1 := by
            rw [mul_one_div, div_le_one hpos]
            linarith
    have he2 : ‖e‖ ≤ ‖q‖ := by
      calc ‖e‖ ≤ M1 * (2 * r) * ‖q‖ := he_le
        _ ≤ 1 * ‖q‖ := mul_le_mul_of_nonneg_right hrMle (norm_nonneg q)
        _ = ‖q‖ := one_mul _
    nlinarith [htri, hAq_le, he2, norm_nonneg q]
  have hp_ball : ‖p - p0‖ < r2 := by
    have h1 : (CA + 1) * ‖q‖ ≤ (CA + 1) * r :=
      mul_le_mul_of_nonneg_left hq.le (by positivity)
    have h2 : (CA + 1) * r ≤ r2 / 2 := by
      have := mul_le_mul_of_nonneg_left hr2' (by positivity : (0:ℝ) ≤ CA + 1)
      have heq : (CA + 1) * (r2 / (2 * (CA + 1))) = r2 / 2 := by
        have hne : CA + 1 ≠ 0 := by positivity
        field_simp [hne]
      linarith
    linarith
  have hp0_ball : ‖p0 - p0‖ < r2 := by simpa using hr2
  have hT := htay p p0 hp_ball hp0_ball
  have hT' : |F p - F p0 - fderiv ℝ F p0 (p - p0)| ≤ M2 * ‖p - p0‖ ^ 2 := by
    simpa [Real.norm_eq_abs] using hT
  have hpdist_le : ‖p - p0‖ ≤ (CA + 1) * r :=
    hdist.trans (mul_le_mul_of_nonneg_left hq.le (by positivity))
  have hsplit : F p - F p0 - fderiv ℝ F p0 (A (0, q)) =
      (F p - F p0 - fderiv ℝ F p0 (p - p0)) + fderiv ℝ F p0 e := by
    have hlin : fderiv ℝ F p0 e =
        fderiv ℝ F p0 (p - p0) - fderiv ℝ F p0 (A (0, q)) := by
      dsimp [e]
      rw [map_sub]
    rw [hlin]
    abel
  have hDF : |fderiv ℝ F p0 e| ≤ DF * (M1 * (|δ| + ‖q‖) * ‖q‖) := by
    have h1 : |fderiv ℝ F p0 e| ≤ ‖fderiv ℝ F p0‖ * ‖e‖ := by
      simpa [Real.norm_eq_abs] using (fderiv ℝ F p0).le_opNorm e
    have h2 := mul_le_mul_of_nonneg_left he (norm_nonneg (fderiv ℝ F p0))
    dsimp [DF]
    nlinarith [h1, h2]
  have hTle : |F p - F p0 - fderiv ℝ F p0 (p - p0)| ≤
      M2 * (CA + 1) ^ 2 * ((|δ| + ‖q‖) * ‖q‖) := by
    have hsq : ‖p - p0‖ ^ 2 ≤ ((CA + 1) * ‖q‖) ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg (p - p0)) hdist 2
      simpa using this
    have hnn : 0 ≤ (|δ| + ‖q‖) * ‖q‖ := by positivity
    have hq2 : ‖q‖ ^ 2 ≤ (|δ| + ‖q‖) * ‖q‖ := by
      have h1 : ‖q‖ ≤ |δ| + ‖q‖ := by linarith [abs_nonneg δ]
      nlinarith [norm_nonneg q]
    calc |F p - F p0 - fderiv ℝ F p0 (p - p0)| ≤ M2 * ‖p - p0‖ ^ 2 := hT'
      _ ≤ M2 * ((CA + 1) * ‖q‖) ^ 2 := by
          exact mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = M2 * (CA + 1) ^ 2 * ‖q‖ ^ 2 := by ring
      _ ≤ M2 * (CA + 1) ^ 2 * ((|δ| + ‖q‖) * ‖q‖) := by
          exact mul_le_mul_of_nonneg_left hq2 (by positivity)
  have hsum := abs_add_le (F p - F p0 - fderiv ℝ F p0 (p - p0)) (fderiv ℝ F p0 e)
  have hDFnn : 0 ≤ DF := norm_nonneg _
  have hmain : |(F p - F p0 - fderiv ℝ F p0 (p - p0)) + fderiv ℝ F p0 e| ≤
      (M2 * (CA + 1) ^ 2 + DF * M1) * ((|δ| + ‖q‖) * ‖q‖) := by
    calc |(F p - F p0 - fderiv ℝ F p0 (p - p0)) + fderiv ℝ F p0 e|
        ≤ |F p - F p0 - fderiv ℝ F p0 (p - p0)| + |fderiv ℝ F p0 e| := hsum
      _ ≤ M2 * (CA + 1) ^ 2 * ((|δ| + ‖q‖) * ‖q‖) +
            DF * (M1 * (|δ| + ‖q‖) * ‖q‖) := add_le_add hTle hDF
      _ = (M2 * (CA + 1) ^ 2 + DF * M1) * ((|δ| + ‖q‖) * ‖q‖) := by ring
  have hgoal : |F (slackPt δ q) - F (rootParam δ) -
        fderiv ℝ F (rootParam δ) (slackA.symm (0, q))| =
      |(F p - F p0 - fderiv ℝ F p0 (p - p0)) + fderiv ℝ F p0 e| := by
    rw [← hsplit]
    rfl
  rw [hgoal]
  have hcoef : (M2 * (CA + 1) ^ 2 + DF * M1) ≤
      M2 * (CA + 1) ^ 2 + DF * M1 + 1 := by linarith
  have hnn : 0 ≤ (|δ| + ‖q‖) * ‖q‖ := by positivity
  calc |(F p - F p0 - fderiv ℝ F p0 (p - p0)) + fderiv ℝ F p0 e|
      ≤ (M2 * (CA + 1) ^ 2 + DF * M1) * ((|δ| + ‖q‖) * ‖q‖) := hmain
    _ ≤ (M2 * (CA + 1) ^ 2 + DF * M1 + 1) * (|δ| + ‖q‖) * ‖q‖ := by
        nlinarith [hcoef, hnn]

end Sphere.Proofs.M528Work.M3Inv
