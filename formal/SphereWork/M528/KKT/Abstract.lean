import Mathlib

/-!
# Quantitative Newton–Kantorovich and finite-dimensional KKT linear algebra

Generic lemmas: a Banach fixed-point Newton–Kantorovich uniqueness statement,
a perturbation principle for continuous linear equivalences, and the abstract
KKT lower bound for matrices of the form `[[H, B], [J, 0]]` with `J` onto,
`H` positive on `ker J` and `B` injective and vanishing on `ker J`.
-/

noncomputable section
open Filter Topology Set

namespace Sphere.Proofs.M528Work.KKT

/-! ## Abstract Newton–Kantorovich -/

/-- Quantitative Newton–Kantorovich: if `Φ` has a left/right inverse `T` of
`DΦ z0` with `‖T‖ ≤ a`, `DΦ` is `M`-Lipschitz on the closed ball of radius `R`
around `z0`, and `a M R ≤ 1/2`, `a ‖Φ z0‖ ≤ R/2`, then `Φ` has a unique zero
in the ball, with explicit bound `‖z - z0‖ ≤ 2 a ‖Φ z0‖`. -/
theorem nk_zero {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Φ : E → F} {z0 : E} {R a M : ℝ}
    (hR : 0 < R) (ha : 0 ≤ a) (hM : 0 ≤ M)
    (hT : ∃ T : F →L[ℝ] E,
      (∀ v, T (fderiv ℝ Φ z0 v) = v) ∧
      (∀ w, fderiv ℝ Φ z0 (T w) = w) ∧ ‖T‖ ≤ a)
    (hdiff : ∀ z ∈ Metric.closedBall z0 R, DifferentiableAt ℝ Φ z)
    (hlip : ∀ z ∈ Metric.closedBall z0 R, ∀ z' ∈ Metric.closedBall z0 R,
      ‖fderiv ℝ Φ z - fderiv ℝ Φ z'‖ ≤ M * ‖z - z'‖)
    (hsmall : a * M * R ≤ 1 / 2)
    (hres : a * ‖Φ z0‖ ≤ R / 2) :
    ∃ z : E, ‖z - z0‖ ≤ 2 * a * ‖Φ z0‖ ∧ Φ z = 0 ∧
      ∀ z' ∈ Metric.closedBall z0 R, Φ z' = 0 → z' = z := by
  obtain ⟨T, hTleft, hTright, hTnorm⟩ := hT
  let N : E → E := fun z => z - T (Φ z)
  have hball_mem : z0 ∈ Metric.closedBall z0 R := Metric.mem_closedBall_self hR.le
  let L0 : E →L[ℝ] F := fderiv ℝ Φ z0
  let g : E → F := fun z => Φ z - L0 z
  have hgdiff : ∀ z ∈ Metric.closedBall z0 R, DifferentiableAt ℝ g z := by
    intro z hz
    exact (hdiff z hz).sub L0.differentiableAt
  have hgderiv : ∀ z ∈ Metric.closedBall z0 R, fderiv ℝ g z = fderiv ℝ Φ z - L0 := by
    intro z hz
    have hlin : fderiv ℝ (fun y : E => L0 y) z = L0 := L0.hasFDerivAt.fderiv
    have hfun : g = Φ - ⇑L0 := rfl
    rw [hfun, fderiv_sub (hdiff z hz) L0.differentiableAt, hlin]
  have hg_bound : ∀ z ∈ Metric.closedBall z0 R, ‖fderiv ℝ g z‖ ≤ M * R := by
    intro z hz
    rw [hgderiv z hz]
    have h := hlip z hz z0 hball_mem
    have hdist : ‖z - z0‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hz
    have hle : M * ‖z - z0‖ ≤ M * R := mul_le_mul_of_nonneg_left hdist hM
    linarith
  have hg_lip : ∀ z ∈ Metric.closedBall z0 R, ∀ z' ∈ Metric.closedBall z0 R,
      ‖g z - g z'‖ ≤ (M * R) * ‖z - z'‖ := by
    intro z hz z' hz'
    exact Convex.norm_image_sub_le_of_norm_fderiv_le (s := Metric.closedBall z0 R)
      hgdiff hg_bound (convex_closedBall z0 R) hz' hz
  have hN_lip : ∀ z ∈ Metric.closedBall z0 R, ∀ z' ∈ Metric.closedBall z0 R,
      ‖N z - N z'‖ ≤ (1 / 2) * ‖z - z'‖ := by
    intro z hz z' hz'
    have hNz : N z - N z' = -(T (g z - g z')) := by
      have h1 : g z - g z' = (Φ z - Φ z') - L0 (z - z') := by
        simp only [g, map_sub]
        abel
      have h2 : T (Φ z - Φ z') = T (g z - g z') + (z - z') := by
        have h0 : T (L0 (z - z')) = z - z' := hTleft (z - z')
        have hg : g z - g z' = (Φ z - Φ z') - L0 (z - z') := by
          simp only [g, map_sub]
          abel
        rw [hg, map_sub T (Φ z - Φ z') (L0 (z - z')), map_sub T (Φ z) (Φ z'), h0]
        abel
      calc
        N z - N z' = (z - z') - (T (Φ z) - T (Φ z')) := by simp only [N]; abel
        _ = (z - z') - T (Φ z - Φ z') := by rw [map_sub]
        _ = (z - z') - (T (g z - g z') + (z - z')) := by rw [h2]
        _ = -(T (g z - g z')) := by abel
    rw [hNz, norm_neg]
    calc ‖T (g z - g z')‖ ≤ ‖T‖ * ‖g z - g z'‖ := ContinuousLinearMap.le_opNorm T _
      _ ≤ a * ((M * R) * ‖z - z'‖) :=
          mul_le_mul hTnorm (hg_lip z hz z' hz') (norm_nonneg _) ha
      _ = (a * M * R) * ‖z - z'‖ := by ring
      _ ≤ (1 / 2) * ‖z - z'‖ :=
          mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)
  have hN_map : ∀ z ∈ Metric.closedBall z0 R, N z ∈ Metric.closedBall z0 R := by
    intro z hz
    have hz_dist : ‖z - z0‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hz
    have hN0_bound : ‖N z0 - z0‖ ≤ R / 2 := by
      have : N z0 - z0 = -(T (Φ z0)) := by simp only [N]; abel
      rw [this, norm_neg]
      calc ‖T (Φ z0)‖ ≤ ‖T‖ * ‖Φ z0‖ := ContinuousLinearMap.le_opNorm T _
        _ ≤ a * ‖Φ z0‖ := mul_le_mul_of_nonneg_right hTnorm (norm_nonneg _)
        _ ≤ R / 2 := hres
    have hlipN : ‖N z - N z0‖ ≤ (1 / 2) * ‖z - z0‖ := hN_lip z hz z0 hball_mem
    have hNz' : N z - z0 = (N z - N z0) + (N z0 - z0) := by abel
    rw [Metric.mem_closedBall, dist_eq_norm, hNz']
    calc ‖(N z - N z0) + (N z0 - z0)‖
        ≤ ‖N z - N z0‖ + ‖N z0 - z0‖ := norm_add_le _ _
      _ ≤ (1 / 2) * ‖z - z0‖ + R / 2 := add_le_add hlipN hN0_bound
      _ ≤ (1 / 2) * R + R / 2 := by
          have := mul_le_mul_of_nonneg_left hz_dist (by norm_num : (0 : ℝ) ≤ 1 / 2)
          linarith
      _ = R := by ring
  let s : Set E := Metric.closedBall z0 R
  have hs_complete : IsComplete s := Metric.isClosed_closedBall.isComplete
  have hN_restrict : Set.MapsTo N s s := fun z hz => hN_map z hz
  let K : NNReal := ⟨1 / 2, by norm_num⟩
  have hKcoef : (K : ℝ) = 1 / 2 := by dsimp [K]; exact NNReal.coe_mk _ _
  have hK : ContractingWith K (Set.MapsTo.restrict N s s hN_restrict) := by
    constructor
    · change (K : ℝ) < 1
      rw [hKcoef]; norm_num
    · apply LipschitzWith.of_dist_le_mul
      intro z z'
      have h := hN_lip z.1 z.2 z'.1 z'.2
      have hd1 : dist (Set.MapsTo.restrict N s s hN_restrict z)
          (Set.MapsTo.restrict N s s hN_restrict z') = ‖N z.1 - N z'.1‖ := by
        simp [Subtype.dist_eq, dist_eq_norm]
      have hd2 : dist z z' = ‖z.1 - z'.1‖ := by
        simp [Subtype.dist_eq, dist_eq_norm]
      rw [hd1, hd2, hKcoef]
      exact h
  have hz0s : z0 ∈ s := hball_mem
  have hed : edist z0 (N z0) ≠ ⊤ := by simp [edist_dist]
  obtain ⟨y, hys, hyfix, -, -⟩ := hK.exists_fixedPoint' hs_complete hN_restrict (x := z0) hz0s hed
  have hTy : T (Φ y) = 0 := by
    have h1 : y - T (Φ y) = y := hyfix
    have h2 : (y - T (Φ y)) - y = 0 := by rw [h1, sub_self]
    have h3 : (y - T (Φ y)) - y = - T (Φ y) := by abel
    rw [h3] at h2
    simpa using h2
  have hΦy : Φ y = 0 := by
    have h := hTright (Φ y)
    rw [hTy, map_zero] at h
    exact h.symm
  have hy_bound : ‖y - z0‖ ≤ 2 * a * ‖Φ z0‖ := by
    have hyN : ‖y - N z0‖ ≤ (1 / 2) * ‖y - z0‖ := by
      have h := hN_lip y hys z0 hball_mem
      rw [hyfix] at h
      exact h
    have hN0_bound : ‖N z0 - z0‖ ≤ a * ‖Φ z0‖ := by
      have : N z0 - z0 = -(T (Φ z0)) := by simp only [N]; abel
      rw [this, norm_neg]
      calc ‖T (Φ z0)‖ ≤ ‖T‖ * ‖Φ z0‖ := ContinuousLinearMap.le_opNorm T _
        _ ≤ a * ‖Φ z0‖ := mul_le_mul_of_nonneg_right hTnorm (norm_nonneg _)
    have hy_eq : y - z0 = (y - N z0) + (N z0 - z0) := by abel
    have htri : ‖y - z0‖ ≤ ‖y - N z0‖ + ‖N z0 - z0‖ := by
      rw [hy_eq]; exact norm_add_le _ _
    linarith
  refine ⟨y, hy_bound, hΦy, ?_⟩
  intro z' hz' hΦz'
  have hz's : z' ∈ s := hz'
  have hfix' : N z' = z' := by simp [N, hΦz']
  have hdist := hN_lip z' hz' y hys
  rw [hfix', hyfix] at hdist
  have hzero : ‖z' - y‖ = 0 := by
    have h := norm_nonneg (z' - y)
    nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- Stability estimate: under the same contraction bounds, the zero is at
distance at most `2 a ‖Φ z'‖` from any point `z'` in the ball. -/
theorem nk_zero_approx {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Φ : E → F} {z0 : E} {R a M : ℝ}
    (hR : 0 < R) (ha : 0 ≤ a) (hM : 0 ≤ M)
    (hT : ∃ T : F →L[ℝ] E,
      (∀ v, T (fderiv ℝ Φ z0 v) = v) ∧
      (∀ w, fderiv ℝ Φ z0 (T w) = w) ∧ ‖T‖ ≤ a)
    (hdiff : ∀ z ∈ Metric.closedBall z0 R, DifferentiableAt ℝ Φ z)
    (hlip : ∀ z ∈ Metric.closedBall z0 R, ∀ z' ∈ Metric.closedBall z0 R,
      ‖fderiv ℝ Φ z - fderiv ℝ Φ z'‖ ≤ M * ‖z - z'‖)
    (hsmall : a * M * R ≤ 1 / 2)
    (hres : a * ‖Φ z0‖ ≤ R / 2)
    {z : E} (hz : z ∈ Metric.closedBall z0 R) :
    ∃ zStar, Φ zStar = 0 ∧ ‖z - zStar‖ ≤ 2 * a * ‖Φ z‖ := by
  obtain ⟨T, hTleft, hTright, hTnorm⟩ := hT
  let N : E → E := fun z => z - T (Φ z)
  let L0 : E →L[ℝ] F := fderiv ℝ Φ z0
  let g : E → F := fun z => Φ z - L0 z
  have hball_mem : z0 ∈ Metric.closedBall z0 R := Metric.mem_closedBall_self hR.le
  have hgdiff : ∀ z ∈ Metric.closedBall z0 R, DifferentiableAt ℝ g z :=
    fun z hz => (hdiff z hz).sub L0.differentiableAt
  have hg_bound : ∀ z ∈ Metric.closedBall z0 R, ‖fderiv ℝ g z‖ ≤ M * R := by
    intro z hz
    have hlin : fderiv ℝ (fun y : E => L0 y) z = L0 := L0.hasFDerivAt.fderiv
    have hder : fderiv ℝ g z = fderiv ℝ Φ z - L0 := by
      have hfun : g = Φ - ⇑L0 := rfl
      rw [hfun, fderiv_sub (hdiff z hz) L0.differentiableAt, hlin]
    rw [hder]
    have h := hlip z hz z0 hball_mem
    have hdist : ‖z - z0‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hz
    have hle : M * ‖z - z0‖ ≤ M * R := mul_le_mul_of_nonneg_left hdist hM
    linarith
  have hg_lip : ∀ z ∈ Metric.closedBall z0 R, ∀ z' ∈ Metric.closedBall z0 R,
      ‖g z - g z'‖ ≤ (M * R) * ‖z - z'‖ :=
    fun z hz z' hz' => Convex.norm_image_sub_le_of_norm_fderiv_le
      (s := Metric.closedBall z0 R) hgdiff hg_bound (convex_closedBall z0 R) hz' hz
  have hN_lip : ∀ z ∈ Metric.closedBall z0 R, ∀ z' ∈ Metric.closedBall z0 R,
      ‖N z - N z'‖ ≤ (1 / 2) * ‖z - z'‖ := by
    intro z hz z' hz'
    have hNz : N z - N z' = -(T (g z - g z')) := by
      have h1 : g z - g z' = (Φ z - Φ z') - L0 (z - z') := by
        simp only [g, map_sub]
        abel
      have h2 : T (Φ z - Φ z') = T (g z - g z') + (z - z') := by
        have h0 : T (L0 (z - z')) = z - z' := hTleft (z - z')
        have hg : g z - g z' = (Φ z - Φ z') - L0 (z - z') := by
          simp only [g, map_sub]
          abel
        rw [hg, map_sub T (Φ z - Φ z') (L0 (z - z')), map_sub T (Φ z) (Φ z'), h0]
        abel
      calc
        N z - N z' = (z - z') - (T (Φ z) - T (Φ z')) := by simp only [N]; abel
        _ = (z - z') - T (Φ z - Φ z') := by rw [map_sub]
        _ = (z - z') - (T (g z - g z') + (z - z')) := by rw [h2]
        _ = -(T (g z - g z')) := by abel
    rw [hNz, norm_neg]
    calc ‖T (g z - g z')‖ ≤ ‖T‖ * ‖g z - g z'‖ := ContinuousLinearMap.le_opNorm T _
      _ ≤ a * ((M * R) * ‖z - z'‖) :=
          mul_le_mul hTnorm (hg_lip z hz z' hz') (norm_nonneg _) ha
      _ = (a * M * R) * ‖z - z'‖ := by ring
      _ ≤ (1 / 2) * ‖z - z'‖ :=
          mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)
  have hN_map : ∀ z ∈ Metric.closedBall z0 R, N z ∈ Metric.closedBall z0 R := by
    intro z hz
    have hz_dist : ‖z - z0‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hz
    have hN0_bound : ‖N z0 - z0‖ ≤ R / 2 := by
      have : N z0 - z0 = -(T (Φ z0)) := by simp only [N]; abel
      rw [this, norm_neg]
      calc ‖T (Φ z0)‖ ≤ ‖T‖ * ‖Φ z0‖ := ContinuousLinearMap.le_opNorm T _
        _ ≤ a * ‖Φ z0‖ := mul_le_mul_of_nonneg_right hTnorm (norm_nonneg _)
        _ ≤ R / 2 := hres
    have hlipN : ‖N z - N z0‖ ≤ (1 / 2) * ‖z - z0‖ := hN_lip z hz z0 hball_mem
    have hNz' : N z - z0 = (N z - N z0) + (N z0 - z0) := by abel
    rw [Metric.mem_closedBall, dist_eq_norm, hNz']
    calc ‖(N z - N z0) + (N z0 - z0)‖
        ≤ ‖N z - N z0‖ + ‖N z0 - z0‖ := norm_add_le _ _
      _ ≤ (1 / 2) * ‖z - z0‖ + R / 2 := add_le_add hlipN hN0_bound
      _ ≤ (1 / 2) * R + R / 2 := by
          have := mul_le_mul_of_nonneg_left hz_dist (by norm_num : (0 : ℝ) ≤ 1 / 2)
          linarith
      _ = R := by ring
  let s : Set E := Metric.closedBall z0 R
  have hs_complete : IsComplete s := Metric.isClosed_closedBall.isComplete
  have hN_restrict : Set.MapsTo N s s := fun z hz => hN_map z hz
  let K : NNReal := ⟨1 / 2, by norm_num⟩
  have hKcoef : (K : ℝ) = 1 / 2 := by dsimp [K]; exact NNReal.coe_mk _ _
  have hK : ContractingWith K (Set.MapsTo.restrict N s s hN_restrict) := by
    constructor
    · change (K : ℝ) < 1
      rw [hKcoef]; norm_num
    · apply LipschitzWith.of_dist_le_mul
      intro z z'
      have h := hN_lip z.1 z.2 z'.1 z'.2
      have hd1 : dist (Set.MapsTo.restrict N s s hN_restrict z)
          (Set.MapsTo.restrict N s s hN_restrict z') = ‖N z.1 - N z'.1‖ := by
        simp [Subtype.dist_eq, dist_eq_norm]
      have hd2 : dist z z' = ‖z.1 - z'.1‖ := by
        simp [Subtype.dist_eq, dist_eq_norm]
      rw [hd1, hd2, hKcoef]
      exact h
  have hz0s : z0 ∈ s := hball_mem
  have hed : edist z0 (N z0) ≠ ⊤ := by simp [edist_dist]
  obtain ⟨y, hys, hyfix, -, -⟩ := hK.exists_fixedPoint' hs_complete hN_restrict (x := z0) hz0s hed
  have hTy : T (Φ y) = 0 := by
    have h1 : y - T (Φ y) = y := hyfix
    have h2 : (y - T (Φ y)) - y = 0 := by rw [h1, sub_self]
    have h3 : (y - T (Φ y)) - y = - T (Φ y) := by abel
    rw [h3] at h2
    simpa using h2
  have hΦy : Φ y = 0 := by
    have h := hTright (Φ y)
    rw [hTy, map_zero] at h
    exact h.symm
  refine ⟨y, hΦy, ?_⟩
  have hdist := hN_lip z hz y hys
  have hrel : z - y = T (Φ z) + (N z - N y) := by
    have hNy : y - T (Φ y) = y := hyfix
    simp only [N]
    rw [hNy]
    abel
  have ht := norm_add_le (T (Φ z)) (N z - N y)
  rw [← hrel] at ht
  have hTz : ‖T (Φ z)‖ ≤ a * ‖Φ z‖ := by
    calc ‖T (Φ z)‖ ≤ ‖T‖ * ‖Φ z‖ := ContinuousLinearMap.le_opNorm T _
      _ ≤ a * ‖Φ z‖ := mul_le_mul_of_nonneg_right hTnorm (norm_nonneg _)
  have : ‖z - y‖ ≤ a * ‖Φ z‖ + (1 / 2) * ‖z - y‖ := by
    linarith
  linarith

/-! ## Linear algebra -/

/-- An injective continuous linear map between finite-dimensional spaces of the
same dimension gives a continuous linear equivalence, with inverse norm
controlled by a lower bound. -/
theorem equiv_of_lower_bound {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (T : E →L[ℝ] F) (hfin : Module.finrank ℝ E = Module.finrank ℝ F)
    {c : ℝ} (hc : 0 < c) (hlow : ∀ x, c * ‖x‖ ≤ ‖T x‖) :
    ∃ e : E ≃L[ℝ] F, (e : E →L[ℝ] F) = T ∧ ‖(e.symm : F →L[ℝ] E)‖ ≤ 1 / c := by
  have hinj : Function.Injective T := by
    intro x y hxy
    have hsub : T (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have h1 := hlow (x - y)
    rw [hsub, norm_zero] at h1
    have h2 : c * ‖x - y‖ ≤ 0 := h1
    have hnn : 0 ≤ ‖x - y‖ := norm_nonneg _
    have hz : ‖x - y‖ = 0 := by nlinarith
    exact sub_eq_zero.mp (norm_eq_zero.mp hz)
  have hsurj : Function.Surjective T := by
    have h := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := T.toLinearMap) hfin).mp hinj
    simpa using h
  let e0 : E ≃ₗ[ℝ] F := LinearEquiv.ofBijective T.toLinearMap ⟨hinj, hsurj⟩
  let e : E ≃L[ℝ] F := e0.toContinuousLinearEquiv
  have he : (e : E →L[ℝ] F) = T := by ext x; rfl
  refine ⟨e, he, ?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro y
  let es : F →L[ℝ] E := e.symm
  have h := hlow (es y)
  have hy : T (es y) = y := by
    rw [← he]
    change (e : E →L[ℝ] F) (e.symm y) = y
    simp
  rw [hy] at h
  have hcpos : 0 < c := hc
  change ‖es y‖ ≤ (1 / c) * ‖y‖
  calc ‖es y‖ = (1 / c) * (c * ‖es y‖) := by field_simp [hcpos.ne']
    _ ≤ (1 / c) * ‖y‖ := by gcongr

/-- `finrank` of the continuous dual equals `finrank` of the space. -/
theorem finrank_clm_dual (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] :
    Module.finrank ℝ (V →L[ℝ] ℝ) = Module.finrank ℝ V := by
  let e : (V →L[ℝ] ℝ) ≃ₗ[ℝ] (V →ₗ[ℝ] ℝ) :=
    { toFun := ContinuousLinearMap.toLinearMap
      invFun := LinearMap.toContinuousLinearMap
      left_inv := fun f => by ext v; rfl
      right_inv := fun f => by ext v; rfl
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl }
  rw [LinearEquiv.finrank_eq e]
  exact Subspace.dual_finrank_eq

/-- The unperturbed KKT matrix `[[H,B],[J,0]]` has a positive lower bound. -/
theorem kkt_lower_bound {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (J : V →L[ℝ] W) (hJ : Function.Surjective J)
    (B : W →L[ℝ] (V →L[ℝ] ℝ))
    (hBker : ∀ μ v, J v = 0 → (B μ) v = 0)
    (hBant : ∃ Kb > 0, ∀ μ, ‖μ‖ ≤ Kb * ‖B μ‖)
    (H : V →L[ℝ] (V →L[ℝ] ℝ))
    (μ0 : ℝ) (hμ0 : 0 < μ0)
    (hpos : ∀ u, J u = 0 → μ0 * ‖u‖ ^ 2 ≤ (H u) u) :
    ∃ c0 > 0, ∀ z : V × W,
      c0 * ‖z‖ ≤ ‖(H z.1 + B z.2, J z.1)‖ := by
  obtain ⟨Kb, hKbpos, hKb⟩ := hBant
  obtain ⟨Rlin, hRlin⟩ := LinearMap.exists_rightInverse_of_surjective J.toLinearMap
    (LinearMap.range_eq_top.mpr hJ)
  let R : W →L[ℝ] V := LinearMap.toContinuousLinearMap Rlin
  have hJR : ∀ w, J (R w) = w := by
    intro w
    have h := congrArg (fun f : W →ₗ[ℝ] W => f w) hRlin
    simpa [R] using h
  let Hn : ℝ := ‖H‖
  let Rn : ℝ := ‖R‖
  let C1 : ℝ := 1 / μ0 + Hn * Rn / μ0 + Rn + 1
  have hHnn : 0 ≤ Hn := norm_nonneg H
  have hRnn : 0 ≤ Rn := norm_nonneg R
  have hC1pos : 0 < C1 := by dsimp [C1]; positivity
  let C2 : ℝ := Kb * (1 + Hn * C1)
  have hC2pos : 0 < C2 := by dsimp [C2]; positivity
  refine ⟨1 / (2 * max C1 C2), by positivity, ?_⟩
  rintro ⟨v, μ⟩
  let f : V →L[ℝ] ℝ := H v + B μ
  let g : W := J v
  let u : V := v - R g
  have huK : J u = 0 := by simp [u, g, hJR]
  have hposu := hpos u huK
  have hHu : (H u) u = f u - (H (R g)) u := by
    have h1 : H u = H v - H (R g) := by simp [u, map_sub]
    rw [h1]
    rw [ContinuousLinearMap.sub_apply]
    have h2 : (H v) u = f u := by
      have h3 : (B μ) u = 0 := hBker μ u huK
      simp only [f]
      rw [ContinuousLinearMap.add_apply, h3, add_zero]
    rw [h2]
  have hBnd : μ0 * ‖u‖ ^ 2 ≤ (‖f‖ + Hn * Rn * ‖g‖) * ‖u‖ := by
    have hfu_abs : |f u| ≤ ‖f‖ * ‖u‖ := by
      simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm f u
    have hHu_abs : |(H (R g)) u| ≤ Hn * Rn * ‖g‖ * ‖u‖ := by
      have h1 : |(H (R g)) u| ≤ ‖H (R g)‖ * ‖u‖ := by
        simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (H (R g)) u
      have h2 : ‖H (R g)‖ ≤ Hn * (Rn * ‖g‖) := by
        calc ‖H (R g)‖ = ‖(H.comp R) g‖ := rfl
          _ ≤ ‖H.comp R‖ * ‖g‖ := ContinuousLinearMap.le_opNorm (H.comp R) g
          _ ≤ (‖H‖ * ‖R‖) * ‖g‖ := by
              gcongr; exact ContinuousLinearMap.opNorm_comp_le H R
          _ = Hn * (Rn * ‖g‖) := by dsimp [Hn, Rn]; ring
      calc |(H (R g)) u| ≤ ‖H (R g)‖ * ‖u‖ := h1
        _ ≤ (Hn * (Rn * ‖g‖)) * ‖u‖ := by gcongr
        _ = Hn * Rn * ‖g‖ * ‖u‖ := by ring
    have hsum : (H u) u ≤ |f u| + |(H (R g)) u| := by
      rw [hHu]
      have h1 := le_abs_self (f u)
      have h2 := neg_le_abs (f u)
      have h3 := le_abs_self ((H (R g)) u)
      have h4 := neg_le_abs ((H (R g)) u)
      linarith
    calc μ0 * ‖u‖ ^ 2 ≤ (H u) u := hposu
      _ ≤ |f u| + |(H (R g)) u| := hsum
      _ ≤ ‖f‖ * ‖u‖ + Hn * Rn * ‖g‖ * ‖u‖ := add_le_add hfu_abs hHu_abs
      _ = (‖f‖ + Hn * Rn * ‖g‖) * ‖u‖ := by ring
  have hu_bound : ‖u‖ ≤ (‖f‖ + Hn * Rn * ‖g‖) / μ0 := by
    by_cases hu0 : ‖u‖ = 0
    · simp [hu0]; positivity
    · have hupos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
      have h' : μ0 * ‖u‖ ≤ ‖f‖ + Hn * Rn * ‖g‖ := by
        have h2 := hBnd
        have h3 : μ0 * ‖u‖ ^ 2 = (μ0 * ‖u‖) * ‖u‖ := by ring
        rw [h3] at h2
        exact le_of_mul_le_mul_right h2 hupos
      rw [le_div_iff₀ hμ0]
      calc ‖u‖ * μ0 = μ0 * ‖u‖ := by ring
        _ ≤ ‖f‖ + Hn * Rn * ‖g‖ := h'
  have hfs : ‖f‖ ≤ ‖f‖ + ‖g‖ := by linarith [norm_nonneg g]
  have hgs : ‖g‖ ≤ ‖f‖ + ‖g‖ := by linarith [norm_nonneg f]
  have hv_bound : ‖v‖ ≤ C1 * (‖f‖ + ‖g‖) := by
    have h1 : ‖v‖ ≤ ‖u‖ + ‖R g‖ := by
      have : v = u + R g := by simp [u]
      rw [this]; exact norm_add_le _ _
    have h2 : ‖R g‖ ≤ Rn * ‖g‖ := ContinuousLinearMap.le_opNorm R g
    have h3 : ‖u‖ ≤ (‖f‖ + Hn * Rn * ‖g‖) / μ0 := hu_bound
    have hnnHR : 0 ≤ Hn * Rn := by positivity
    have hnum : ‖f‖ + Hn * Rn * ‖g‖ ≤ (1 + Hn * Rn) * (‖f‖ + ‖g‖) := by
      nlinarith [norm_nonneg f, norm_nonneg g, hfs, hgs]
    have hu2 : ‖u‖ ≤ ((1 + Hn * Rn) / μ0) * (‖f‖ + ‖g‖) := by
      calc ‖u‖ ≤ (‖f‖ + Hn * Rn * ‖g‖) / μ0 := h3
        _ ≤ ((1 + Hn * Rn) * (‖f‖ + ‖g‖)) / μ0 := by gcongr
        _ = ((1 + Hn * Rn) / μ0) * (‖f‖ + ‖g‖) := by ring
    have hRg2 : Rn * ‖g‖ ≤ Rn * (‖f‖ + ‖g‖) :=
      mul_le_mul_of_nonneg_left hgs hRnn
    have hstep : ((1 + Hn * Rn) / μ0) * (‖f‖ + ‖g‖) + Rn * (‖f‖ + ‖g‖)
        ≤ C1 * (‖f‖ + ‖g‖) := by
      have hS : 0 ≤ ‖f‖ + ‖g‖ := by positivity
      have hCeq : C1 = (1 + Hn * Rn) / μ0 + Rn + 1 := by
        dsimp [C1]
        field_simp [hμ0.ne']
      rw [hCeq]
      have hcoef : (1 + Hn * Rn) / μ0 + Rn ≤ (1 + Hn * Rn) / μ0 + Rn + 1 := by linarith
      nlinarith [mul_le_mul_of_nonneg_right hcoef hS]
    calc ‖v‖ ≤ ‖u‖ + ‖R g‖ := h1
      _ ≤ ((1 + Hn * Rn) / μ0) * (‖f‖ + ‖g‖) + Rn * (‖f‖ + ‖g‖) := by
          linarith [h2, hu2, hRg2]
      _ ≤ C1 * (‖f‖ + ‖g‖) := hstep
  have hBmu_bound : ‖B μ‖ ≤ (1 + Hn * C1) * (‖f‖ + ‖g‖) := by
    have hB : B μ = f - H v := by
      simp only [f]
      abel
    have h1 : ‖B μ‖ ≤ ‖f‖ + ‖H v‖ := by
      rw [hB]; exact norm_sub_le _ _
    have h2 : ‖H v‖ ≤ Hn * ‖v‖ := by
      simpa [Hn] using ContinuousLinearMap.le_opNorm H v
    have h3 : ‖v‖ ≤ C1 * (‖f‖ + ‖g‖) := hv_bound
    have h4 : Hn * ‖v‖ ≤ Hn * C1 * (‖f‖ + ‖g‖) := by
      have := mul_le_mul_of_nonneg_left h3 hHnn
      nlinarith
    have h5 : ‖f‖ ≤ 1 * (‖f‖ + ‖g‖) := by nlinarith [norm_nonneg g]
    nlinarith
  have hμ_bound : ‖μ‖ ≤ C2 * (‖f‖ + ‖g‖) := by
    have h1 : ‖μ‖ ≤ Kb * ‖B μ‖ := hKb μ
    have h2 : Kb * ‖B μ‖ ≤ Kb * ((1 + Hn * C1) * (‖f‖ + ‖g‖)) :=
      mul_le_mul_of_nonneg_left hBmu_bound hKbpos.le
    dsimp [C2]
    nlinarith
  have hmax : ‖(v, μ)‖ ≤ max C1 C2 * (‖f‖ + ‖g‖) := by
    rw [Prod.norm_def]
    apply max_le
    · calc ‖v‖ ≤ C1 * (‖f‖ + ‖g‖) := hv_bound
        _ ≤ max C1 C2 * (‖f‖ + ‖g‖) := by
            gcongr; exact le_max_left _ _
    · calc ‖μ‖ ≤ C2 * (‖f‖ + ‖g‖) := hμ_bound
        _ ≤ max C1 C2 * (‖f‖ + ‖g‖) := by
            gcongr; exact le_max_right _ _
  have hfgmax : ‖f‖ + ‖g‖ ≤ 2 * max ‖f‖ ‖g‖ := by
    have := le_max_left ‖f‖ ‖g‖
    have := le_max_right ‖f‖ ‖g‖
    linarith
  have hnorm_eq : ‖(f, g)‖ = max ‖f‖ ‖g‖ := Prod.norm_def (f, g)
  have hfinal : ‖(v, μ)‖ ≤ (2 * max C1 C2) * ‖(f, g)‖ := by
    rw [hnorm_eq]
    calc ‖(v, μ)‖ ≤ max C1 C2 * (‖f‖ + ‖g‖) := hmax
      _ ≤ max C1 C2 * (2 * max ‖f‖ ‖g‖) := by
          gcongr
      _ = (2 * max C1 C2) * max ‖f‖ ‖g‖ := by ring
  have hposmax : 0 < 2 * max C1 C2 := by positivity
  calc (1 / (2 * max C1 C2)) * ‖(v, μ)‖
      ≤ (1 / (2 * max C1 C2)) * ((2 * max C1 C2) * ‖(f, g)‖) := by gcongr
    _ = ‖(f, g)‖ := by field_simp [hposmax.ne']

/-- Perturbed KKT matrix `[[H,B],[J,-I/H]]`: uniform lower bound and a
continuous linear equivalence for `H ≥ 2/c0`. -/
theorem kkt_perturbed_equiv {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (J : V →L[ℝ] W) (hJ : Function.Surjective J)
    (B : W →L[ℝ] (V →L[ℝ] ℝ))
    (hBker : ∀ μ v, J v = 0 → (B μ) v = 0)
    (hBant : ∃ Kb > 0, ∀ μ, ‖μ‖ ≤ Kb * ‖B μ‖)
    (H : V →L[ℝ] (V →L[ℝ] ℝ))
    (μ0 : ℝ) (hμ0 : 0 < μ0)
    (hpos : ∀ u, J u = 0 → μ0 * ‖u‖ ^ 2 ≤ (H u) u) :
    ∃ c0 > 0, ∀ Hc : ℝ, Hc ≥ 2 / c0 →
      ∃ e : (V × W) ≃L[ℝ] ((V →L[ℝ] ℝ) × W),
        (∀ z : V × W, e z = (H z.1 + B z.2, J z.1 - (1 / Hc) • z.2)) ∧
        ‖(e.symm : ((V →L[ℝ] ℝ) × W) →L[ℝ] (V × W))‖ ≤ 2 / c0 := by
  obtain ⟨c0, hc0pos, hlow⟩ := kkt_lower_bound J hJ B hBker hBant H μ0 hμ0 hpos
  refine ⟨c0, hc0pos, ?_⟩
  intro Hc hHc
  have hHcpos : 0 < Hc := lt_of_lt_of_le (by positivity) hHc
  have hinv_le : 1 / Hc ≤ c0 / 2 := by
    rw [div_le_iff₀ hHcpos]
    have h2 : 2 ≤ Hc * c0 := by
      have hHc' : (2 : ℝ) / c0 ≤ Hc := hHc
      exact (div_le_iff₀ hc0pos).mp hHc'
    nlinarith
  let T0 : (V × W) →L[ℝ] ((V →L[ℝ] ℝ) × W) :=
    ((H.comp (ContinuousLinearMap.fst ℝ V W)) +
      (B.comp (ContinuousLinearMap.snd ℝ V W))).prod
      (J.comp (ContinuousLinearMap.fst ℝ V W))
  let E2 : (V × W) →L[ℝ] ((V →L[ℝ] ℝ) × W) :=
    (0 : (V × W) →L[ℝ] (V →L[ℝ] ℝ)).prod
      ((-(1 / Hc) : ℝ) • (ContinuousLinearMap.snd ℝ V W))
  let TH : (V × W) →L[ℝ] ((V →L[ℝ] ℝ) × W) := T0 + E2
  have hTH_apply : ∀ z : V × W, TH z = (H z.1 + B z.2, J z.1 - (1 / Hc) • z.2) := by
    intro z
    simp [TH, T0, E2, ContinuousLinearMap.prod_apply, sub_eq_add_neg]
  have hTH_low : ∀ z : V × W, (c0 / 2) * ‖z‖ ≤ ‖TH z‖ := by
    intro z
    have h0 := hlow z
    have hsplit : TH z = T0 z + E2 z := by simp [TH]
    have htri := norm_add_le (T0 z) (E2 z)
    have hE2 : ‖E2 z‖ ≤ (1 / Hc) * ‖z‖ := by
      have : E2 z = (0, -(1 / Hc) • z.2) := by simp [E2]
      rw [this, Prod.norm_def]
      simp only [norm_zero, max_eq_right (norm_nonneg _)]
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity : 0 < 1 / Hc)]
      calc (1 / Hc) * ‖z.2‖ ≤ (1 / Hc) * ‖z‖ := by
            gcongr; exact norm_snd_le z
        _ = (1 / Hc) * ‖z‖ := rfl
    have hE2' : ‖E2 z‖ ≤ (c0 / 2) * ‖z‖ :=
      hE2.trans (mul_le_mul_of_nonneg_right hinv_le (norm_nonneg z))
    have hT0z : T0 z = (H z.1 + B z.2, J z.1) := rfl
    have h : ‖TH z‖ ≥ ‖T0 z‖ - ‖E2 z‖ := by
      rw [hsplit]
      have h1 := norm_sub_le (T0 z + E2 z) (E2 z)
      simpa using h1
    have hT0low : c0 * ‖z‖ ≤ ‖T0 z‖ := by
      simpa [hT0z] using h0
    linarith
  have hfin : Module.finrank ℝ (V × W) = Module.finrank ℝ ((V →L[ℝ] ℝ) × W) := by
    simp only [Module.finrank_prod]
    rw [finrank_clm_dual V]
  obtain ⟨e, he, hes⟩ := equiv_of_lower_bound TH hfin (by positivity : 0 < c0 / 2) hTH_low
  refine ⟨e, ?_, ?_⟩
  · intro z
    have := congrArg (fun L : (V × W) →L[ℝ] ((V →L[ℝ] ℝ) × W) => L z) he
    simpa [hTH_apply] using this
  · -- `‖e.symm‖ ≤ 1/(c0/2) = 2/c0`
    have := hes
    rw [one_div] at this
    convert this using 2 <;> ring

end Sphere.Proofs.M528Work.KKT
