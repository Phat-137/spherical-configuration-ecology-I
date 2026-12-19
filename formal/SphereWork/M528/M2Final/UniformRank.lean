import SphereWork.M528.KKT.Geometry
import SphereWork.M528.M3P.Slice
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Uniform right inverses for the active-edge derivative maps

For a family of configurations `Zf δ → optSeven` with chart linears `Lf δ`
converging to a fixed chart linear `baseL` at `optSeven`, the active-edge
derivative maps `v ↦ (p ↦ edgeD (Zf δ) (Lf δ v) p)` have right inverses whose
operator norms are bounded uniformly in `δ`.  This yields a uniform constant
`K0` for the coercivity constant `Kcoer` on both branches, and hence the linear
in `δ` localization radius needed for the local type theorem.
-/

set_option maxHeartbeats 2500000

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set

namespace Sphere.Proofs.M528Work.M2Final

open Sphere Sphere.Tasks Sphere.Proofs.M528Work.M3P Sphere.Proofs.M528Work.KKT

/-! ## A general perturbation lemma for right inverses -/

/-- An injective continuous linear map between finite-dimensional spaces of the
same dimension gives a continuous linear equivalence, with inverse norm
controlled by a lower bound. -/
private theorem equiv_of_lower_bound_local {E F : Type*}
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
    have hnn : 0 ≤ ‖x - y‖ := norm_nonneg _
    have hz : ‖x - y‖ = 0 := by nlinarith
    exact sub_eq_zero.mp (norm_eq_zero.mp hz)
  have hsurj : Function.Surjective T := by
    have h := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := T.toLinearMap) hfin).mp hinj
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
  change ‖es y‖ ≤ (1 / c) * ‖y‖
  calc ‖es y‖ = (1 / c) * (c * ‖es y‖) := by field_simp [hc.ne']
    _ ≤ (1 / c) * ‖y‖ := by gcongr

/-- If `J δ → J 0` in operator norm and `R0` is a right inverse of `J 0`, then
for small positive `δ` the map `J δ` has a right inverse with a norm bound
uniform in `δ`. -/
theorem uniform_rightInverse_of_tendsto
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (J : ℝ → (V →L[ℝ] W)) (J0 : V →L[ℝ] W) (R0 : W →L[ℝ] V)
    (hR0 : ∀ w, J0 (R0 w) = w)
    (hcont : Tendsto J (𝓝[>] (0 : ℝ)) (𝓝 J0)) :
    ∃ δ0 > 0, ∃ K > 0, ∀ δ, 0 < δ → δ < δ0 →
      ∃ R : W →L[ℝ] V, (∀ w, J δ (R w) = w) ∧ ‖R‖ ≤ K := by
  have hdiff : Tendsto (fun δ => ‖J δ - J0‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (hcont.sub (tendsto_const_nhds (x := J0))).norm
    simpa using h
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖J δ - J0‖ < 1 / (2 * (‖R0‖ + 1)) :=
    hdiff.eventually (Iio_mem_nhds (by positivity))
  obtain ⟨δ0, hδ0pos, hδ0⟩ := KKT.eventually_nhdsGT_iff_exists.mp hev
  refine ⟨δ0, hδ0pos, 2 * (‖R0‖ + 1), by positivity, ?_⟩
  intro δ hδpos hδlt
  set E : V →L[ℝ] W := J δ - J0 with hEdef
  set A : W →L[ℝ] W := (J δ).comp R0 with hAdef
  have hE : ‖E‖ ≤ 1 / (2 * (‖R0‖ + 1)) := le_of_lt (hδ0 δ hδpos hδlt)
  have hlow : ∀ w : W, (1 / 2 : ℝ) * ‖w‖ ≤ ‖A w‖ := by
    intro w
    have hsub : A w - w = E (R0 w) := by
      simp only [A, E, ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
        hR0 w]
    have h1 : ‖A w - w‖ ≤ (1 / 2) * ‖w‖ := by
      rw [hsub]
      have h2 : ‖E (R0 w)‖ ≤ ‖E‖ * ‖R0 w‖ := E.le_opNorm (R0 w)
      have h3 : ‖R0 w‖ ≤ ‖R0‖ * ‖w‖ := R0.le_opNorm w
      have h4 : ‖E‖ * ‖R0 w‖ ≤ ‖E‖ * (‖R0‖ * ‖w‖) := by
        gcongr
      have h5 : ‖E‖ * (‖R0‖ * ‖w‖) ≤ (1 / 2) * ‖w‖ := by
        have hE' : ‖E‖ * (‖R0‖ * ‖w‖) ≤ (1 / (2 * (‖R0‖ + 1))) * (‖R0‖ * ‖w‖) := by
          gcongr
        refine hE'.trans ?_
        have hw : 0 ≤ ‖w‖ := norm_nonneg w
        have hR : 0 ≤ ‖R0‖ := norm_nonneg R0
        have hfrac : ‖R0‖ / (‖R0‖ + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith
        have heq : (1 / (2 * (‖R0‖ + 1))) * (‖R0‖ * ‖w‖) =
            (‖R0‖ / (‖R0‖ + 1)) * (‖w‖ / 2) := by
          field_simp
        rw [heq]
        nlinarith
      linarith
    have htri : ‖w‖ ≤ ‖A w‖ + ‖A w - w‖ := by
      calc ‖w‖ = ‖A w - (A w - w)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖A w‖ + ‖A w - w‖ := norm_sub_le _ _
    linarith
  obtain ⟨e, he, hsymm⟩ :=
    equiv_of_lower_bound_local A rfl (by norm_num : (0 : ℝ) < 1 / 2) hlow
  refine ⟨R0.comp (e.symm : W →L[ℝ] W), ?_, ?_⟩
  · intro w
    change J δ (R0 (e.symm w)) = w
    rw [show J δ (R0 (e.symm w)) = A (e.symm w) from rfl, ← he]
    exact e.apply_symm_apply w
  · calc ‖R0.comp (e.symm : W →L[ℝ] W)‖
        ≤ ‖R0‖ * ‖(e.symm : W →L[ℝ] W)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖R0‖ * 2 := by
          gcongr
          have h2 : (1 : ℝ) / (1 / 2) = 2 := by norm_num
          rwa [h2] at hsymm
      _ ≤ 2 * (‖R0‖ + 1) := by linarith [norm_nonneg R0]

/-! ## Fixed data at `optSeven` -/

/-- An unscaled linear parametrization of the normal slice at `optSeven`. -/
def baseL0 : Vec 11 →ₗ[ℝ] Points 7 :=
  Classical.choose (shape_coordinates (n := 7) KKT.optSeven_config KKT.optSeven_fullRank)

lemma baseL0_inj : Function.Injective baseL0 :=
  (Classical.choose_spec
    (shape_coordinates (n := 7) KKT.optSeven_config KKT.optSeven_fullRank)).1

lemma baseL0_range : Set.range baseL0 = {v | normalSlice optSeven v} :=
  (Classical.choose_spec
    (shape_coordinates (n := 7) KKT.optSeven_config KKT.optSeven_fullRank)).2

/-- A fixed linear parametrization of the normal slice at `optSeven`, scaled so
that its operator norm is at most `1/2`. -/
def baseL : Vec 11 →ₗ[ℝ] Points 7 :=
  (1 / (2 * (‖baseL0.toContinuousLinearMap‖ + 1))) • baseL0

lemma baseL_scale_ne : (1 / (2 * (‖baseL0.toContinuousLinearMap‖ + 1)) : ℝ) ≠ 0 := by
  positivity

lemma baseL_inj : Function.Injective baseL := by
  intro x y hxy
  have h : baseL0 x = baseL0 y := by
    set c : ℝ := 1 / (2 * (‖baseL0.toContinuousLinearMap‖ + 1)) with hcdef
    have hc : c ≠ 0 := by rw [hcdef]; positivity
    have h2' : c • baseL0 x = c • baseL0 y := by
      have h := hxy
      rw [show baseL = c • baseL0 from by rw [baseL, hcdef]] at h
      simpa using h
    have h3 := congrArg (fun v : Points 7 => c⁻¹ • v) h2'
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul, smul_smul, inv_mul_cancel₀ hc, one_smul] at h3
    exact h3
  exact baseL0_inj h

lemma baseL_range : Set.range baseL = {v | normalSlice optSeven v} := by
  have hrange : Set.range baseL = Set.range baseL0 := by
    ext v
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨(1 / (2 * (‖baseL0.toContinuousLinearMap‖ + 1))) • x, ?_⟩
      simp only [baseL, LinearMap.smul_apply, map_smul]
    · rintro ⟨x, rfl⟩
      refine ⟨(1 / (2 * (‖baseL0.toContinuousLinearMap‖ + 1)))⁻¹ • x, ?_⟩
      simp only [baseL, LinearMap.smul_apply, map_smul, smul_smul]
      rw [inv_mul_cancel₀ baseL_scale_ne, one_smul]
  rw [hrange, baseL0_range]

lemma baseL_normal (v : Vec 11) : normalSlice optSeven (baseL v) := by
  have h : baseL v ∈ Set.range baseL := ⟨v, rfl⟩
  rw [baseL_range] at h
  exact h

private lemma edgeD_add_local (X v w : Points 7) (i j : Fin 7) :
    edgeD X (v + w) i j = edgeD X v i j + edgeD X w i j := by
  simp only [edgeD, Pi.add_apply, inner_add_left, inner_add_right]
  ring

private lemma edgeD_smul_local (X v : Points 7) (r : ℝ) (i j : Fin 7) :
    edgeD X (r • v) i j = r * edgeD X v i j := by
  simp only [edgeD, Pi.smul_apply, real_inner_smul_left, real_inner_smul_right]
  ring

/-- The active-edge derivative map `v ↦ (p ↦ edgeD Z (L v) p)` at a fixed
finite set `S` of edges. -/
def actEdgeLin (S : Finset (Fin 7 × Fin 7)) (Z : Points 7)
    (L : Vec 11 →ₗ[ℝ] Points 7) :
    Vec 11 →ₗ[ℝ] ({p : Fin 7 × Fin 7 // p ∈ S} → ℝ) where
  toFun v p := edgeD Z (L v) p.1.1 p.1.2
  map_add' v w := by
    funext p
    change edgeD Z (L (v + w)) p.1.1 p.1.2 =
      edgeD Z (L v) p.1.1 p.1.2 + edgeD Z (L w) p.1.1 p.1.2
    rw [map_add, edgeD_add_local]
  map_smul' r v := by
    funext p
    change edgeD Z (L (r • v)) p.1.1 p.1.2 = r * edgeD Z (L v) p.1.1 p.1.2
    rw [map_smul, edgeD_smul_local]

/-- Surjectivity of the active-edge derivative map at `optSeven`. -/
lemma actEdgeLin_optSeven_surjective (S : Finset (Fin 7 × Fin 7))
    (hS : ∀ t : {p : Fin 7 × Fin 7 // p ∈ S} → ℝ,
      ∃ v : Points 7, Tangent optSeven v ∧
        ∀ p : {p : Fin 7 × Fin 7 // p ∈ S}, edgeD optSeven v p.1.1 p.1.2 = t p) :
    Function.Surjective (actEdgeLin S optSeven baseL) := by
  intro t
  obtain ⟨v, hvtan, hvt⟩ := hS t
  obtain ⟨w, a, hwn, hveq⟩ := tangent_split KKT.optSeven_config KKT.optSeven_fullRank hvtan
  have hwr : w ∈ Set.range baseL := by rw [baseL_range]; exact hwn
  obtain ⟨x, hx⟩ := hwr
  refine ⟨x, funext fun p => ?_⟩
  have h := hvt p
  have hrot : edgeD optSeven (rot optSeven a) p.1.1 p.1.2 = 0 :=
    edgeD_rot optSeven a p.1.1 p.1.2
  have hsplit : edgeD optSeven v p.1.1 p.1.2 =
      edgeD optSeven (baseL x) p.1.1 p.1.2 := by
    rw [hveq, hx, edgeD_add_local, hrot, add_zero]
  change edgeD optSeven (baseL x) p.1.1 p.1.2 = t p
  rw [← hsplit]
  exact h

/-- Coordinatewise bound for an edge derivative difference. -/
private lemma abs_edgeD_sub_le (X X0 v v0 : Points 7) (p : Fin 7 × Fin 7)
    (hX : UnitPoints X) (hX0 : UnitPoints X0) :
    |edgeD X v p.1 p.2 - edgeD X0 v0 p.1 p.2| ≤
      2 * ‖v - v0‖ + 2 * ‖v0‖ * ‖X - X0‖ := by
  have hv1 : ‖v p.1 - v0 p.1‖ ≤ ‖v - v0‖ := norm_le_pi_norm (v - v0) p.1
  have hv2 : ‖v p.2 - v0 p.2‖ ≤ ‖v - v0‖ := norm_le_pi_norm (v - v0) p.2
  have hX1 : ‖X p.1 - X0 p.1‖ ≤ ‖X - X0‖ := norm_le_pi_norm (X - X0) p.1
  have hX2 : ‖X p.2 - X0 p.2‖ ≤ ‖X - X0‖ := norm_le_pi_norm (X - X0) p.2
  have hXp2 : ‖X p.2‖ = 1 := hX p.2
  have hXp1 : ‖X p.1‖ = 1 := hX p.1
  have hv01 : ‖v0 p.1‖ ≤ ‖v0‖ := norm_le_pi_norm v0 p.1
  have hv02 : ‖v0 p.2‖ ≤ ‖v0‖ := norm_le_pi_norm v0 p.2
  have hsplit : edgeD X v p.1 p.2 - edgeD X0 v0 p.1 p.2 =
      ⟪v p.1 - v0 p.1, X p.2⟫ + ⟪v0 p.1, X p.2 - X0 p.2⟫ +
        ⟪X p.1 - X0 p.1, v0 p.2⟫ + ⟪X p.1, v p.2 - v0 p.2⟫ := by
    simp only [edgeD, inner_sub_left, inner_sub_right]
    ring
  rw [hsplit]
  set A := ⟪v p.1 - v0 p.1, X p.2⟫
  set B := ⟪v0 p.1, X p.2 - X0 p.2⟫
  set C := ⟪X p.1 - X0 p.1, v0 p.2⟫
  set D := ⟪X p.1, v p.2 - v0 p.2⟫
  have b1 : |A| ≤ ‖v - v0‖ := by
    have h := abs_real_inner_le_norm (v p.1 - v0 p.1) (X p.2)
    rw [hXp2, mul_one] at h
    exact h.trans hv1
  have b2 : |B| ≤ ‖v0‖ * ‖X - X0‖ := by
    have h := abs_real_inner_le_norm (v0 p.1) (X p.2 - X0 p.2)
    exact h.trans (mul_le_mul hv01 hX2 (norm_nonneg _) (norm_nonneg _))
  have b3 : |C| ≤ ‖v0‖ * ‖X - X0‖ := by
    have h := abs_real_inner_le_norm (X p.1 - X0 p.1) (v0 p.2)
    calc |C| ≤ ‖X p.1 - X0 p.1‖ * ‖v0 p.2‖ := h
      _ ≤ ‖X - X0‖ * ‖v0‖ := mul_le_mul hX1 hv02 (norm_nonneg _) (norm_nonneg _)
      _ = ‖v0‖ * ‖X - X0‖ := mul_comm _ _
  have b4 : |D| ≤ ‖v - v0‖ := by
    have h := abs_real_inner_le_norm (X p.1) (v p.2 - v0 p.2)
    rw [hXp1, one_mul] at h
    exact h.trans hv2
  have s1 := abs_add_le (A + B + C) D
  have s2 := abs_add_le (A + B) C
  have s3 := abs_add_le A B
  linarith

/-- Along any family of configurations tending to `optSeven`, there is a family
of chart linears `Lf δ` with uniform two-sided norm bounds, uniformly close to
`baseL`, and converging to `baseL` in operator norm. -/
theorem exists_chart_family
    (Zf : ℝ → Points 7) (hcont : Tendsto Zf (𝓝[>] (0 : ℝ)) (𝓝 optSeven))
    (hgood : ∀ᶠ δ in 𝓝[>] (0 : ℝ), Configuration (Zf δ) ∧ FullRank (Zf δ)) :
    ∃ δ0 > 0, ∃ cL > 0, ∃ CL > 0, CL ≤ 10 ∧ ∃ Ccl > 0, ∃ Lf : ℝ → (Vec 11 →ₗ[ℝ] Points 7),
      (∀ δ, 0 < δ → δ < δ0 →
        Function.Injective (Lf δ) ∧
        Set.range (Lf δ) = {v | normalSlice (Zf δ) v} ∧
        (∀ x : Vec 11, cL * ‖x‖ ≤ ‖Lf δ x‖) ∧
        (∀ x : Vec 11, ‖Lf δ x‖ ≤ CL * ‖x‖) ∧
        (∀ x : Vec 11, ‖Lf δ x - baseL x‖ ≤ Ccl * ‖Zf δ - optSeven‖ * ‖baseL x‖)) ∧
      Tendsto (fun δ => (Lf δ).toContinuousLinearMap) (𝓝[>] (0 : ℝ))
        (𝓝 baseL.toContinuousLinearMap) := by
  obtain ⟨δr, hδrpos, cR, hcRpos, hrot⟩ := KKT.exists_uniform_rotC_lower hcont hgood
  obtain ⟨δg, hδgpos, hgoodδ⟩ := KKT.eventually_nhdsGT_iff_exists.mp hgood
  obtain ⟨K0, hK0pos, hK0⟩ :=
    baseL.exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr baseL_inj)
  let cL0 : ℝ := 1 / (K0 : ℝ)
  have hcL0pos : 0 < cL0 := by
    dsimp [cL0]
    exact one_div_pos.mpr (by exact_mod_cast hK0pos)
  have hL0_low : ∀ x : Vec 11, cL0 * ‖x‖ ≤ ‖baseL x‖ := by
    intro x
    have h := hK0.le_mul_norm (map_zero baseL) x
    have hK : 0 < (K0 : ℝ) := by exact_mod_cast hK0pos
    dsimp [cL0]
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hK]
    simpa [mul_comm] using h
  let CL0 : ℝ := ‖baseL.toContinuousLinearMap‖ + 1
  have hCL0pos : 0 < CL0 := by
    dsimp [CL0]
    have := norm_nonneg baseL.toContinuousLinearMap
    linarith
  have hL0_up : ∀ x : Vec 11, ‖baseL x‖ ≤ CL0 * ‖x‖ := by
    intro x
    have h := ContinuousLinearMap.le_opNorm baseL.toContinuousLinearMap x
    have hnn := norm_nonneg x
    have h2 : ‖baseL.toContinuousLinearMap‖ * ‖x‖ ≤ CL0 * ‖x‖ := by
      dsimp [CL0]
      nlinarith
    exact h.trans h2
  let Cdiff : ℝ := 1 + 42 / cR ^ 2
  have hCdiffpos : 0 < Cdiff := by dsimp [Cdiff]; positivity
  let cLmax : ℝ := min cL0 (10 - CL0)
  have hCL0lt : CL0 < 10 := by
    have hb : ‖baseL.toContinuousLinearMap‖ ≤ 1 / 2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => ?_
      have hc : ‖(1 / (2 * (‖baseL0.toContinuousLinearMap‖ + 1)) : ℝ)‖ =
          (1 / (2 * (‖baseL0.toContinuousLinearMap‖ + 1)) : ℝ) := by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hx : 0 ≤ ‖x‖ := norm_nonneg x
      have h := baseL0.toContinuousLinearMap.le_opNorm x
      have hxs : ‖baseL x‖ =
          (1 / (2 * (‖baseL0.toContinuousLinearMap‖ + 1))) * ‖baseL0 x‖ := by
        simp only [baseL, LinearMap.smul_apply, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * (‖baseL0.toContinuousLinearMap‖ + 1)))]
      rw [show (baseL.toContinuousLinearMap) x = baseL x from rfl, hxs]
      have hden : 0 < 2 * (‖baseL0.toContinuousLinearMap‖ + 1) := by positivity
      have hfrac : ‖baseL0.toContinuousLinearMap‖ /
          (2 * (‖baseL0.toContinuousLinearMap‖ + 1)) ≤ 1 / 2 := by
        rw [div_le_iff₀ hden]
        nlinarith [norm_nonneg baseL0.toContinuousLinearMap]
      have hle : (1 / (2 * (‖baseL0.toContinuousLinearMap‖ + 1))) * ‖baseL0 x‖ ≤
          (1 / (2 * (‖baseL0.toContinuousLinearMap‖ + 1))) *
            (‖baseL0.toContinuousLinearMap‖ * ‖x‖) := by
        exact mul_le_mul_of_nonneg_left h (by positivity)
      have heq : (1 / (2 * (‖baseL0.toContinuousLinearMap‖ + 1))) *
          (‖baseL0.toContinuousLinearMap‖ * ‖x‖) =
          (‖baseL0.toContinuousLinearMap‖ /
            (2 * (‖baseL0.toContinuousLinearMap‖ + 1))) * ‖x‖ := by ring
      rw [heq] at hle
      exact hle.trans (mul_le_mul_of_nonneg_right hfrac hx)
    dsimp [CL0]
    linarith
  have hcLmaxpos : 0 < cLmax := lt_min hcL0pos (by linarith)
  have hcLmax_le : cLmax ≤ cL0 := min_le_left _ _
  have hcLmax_le' : cLmax ≤ 10 - CL0 := min_le_right _ _
  let eps : ℝ := cLmax / (2 * (Cdiff + 1) * (CL0 + 1))
  have hepspos : 0 < eps := by dsimp [eps]; positivity
  have hconv : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖Zf δ - optSeven‖ < eps := by
    have hb := Metric.ball_mem_nhds optSeven hepspos
    have h := hcont.eventually hb
    simpa [Metric.mem_ball, dist_eq_norm] using h
  obtain ⟨δc, hδcpos, hconvδ⟩ := KKT.eventually_nhdsGT_iff_exists.mp hconv
  let δ0 : ℝ := min (min δr δg) δc
  have hδ0pos : 0 < δ0 := by
    dsimp [δ0]
    exact lt_min (lt_min hδrpos hδgpos) hδcpos
  have hδr_le : δ0 ≤ δr := (min_le_left _ _).trans (min_le_left _ _)
  have hδg_le : δ0 ≤ δg := (min_le_left _ _).trans (min_le_right _ _)
  have hδc_le : δ0 ≤ δc := min_le_right _ _
  let Lf : ℝ → (Vec 11 →ₗ[ℝ] Points 7) := fun δ =>
    if hδ : δ ∈ Set.Ioo (0 : ℝ) δ0 then
      (PVLin (Zf δ) hcRpos (fun a => by
        have hδr' : δ < δr := lt_of_lt_of_le hδ.2 hδr_le
        simpa [rotC_apply] using hrot δ hδ.1 hδr' a)).comp baseL
    else baseL
  have hLf_eq : ∀ (δ : ℝ) (hδpos : 0 < δ) (hδlt : δ < δ0),
      Lf δ = (PVLin (Zf δ) hcRpos (fun a => by
        have hδr' : δ < δr := lt_of_lt_of_le hδlt hδr_le
        simpa [rotC_apply] using hrot δ hδpos hδr' a)).comp baseL := by
    intro δ hδpos hδlt
    simp only [Lf, dif_pos (show δ ∈ Set.Ioo (0 : ℝ) δ0 from ⟨hδpos, hδlt⟩)]
  have hclose_all : ∀ δ, 0 < δ → δ < δ0 → ∀ x : Vec 11,
      ‖Lf δ x - baseL x‖ ≤ Cdiff * ‖Zf δ - optSeven‖ * ‖baseL x‖ := by
    intro δ hδpos hδlt x
    have hδg' : δ < δg := lt_of_lt_of_le hδlt hδg_le
    have hZunit : UnitPoints (Zf δ) := (hgoodδ δ hδpos hδg').1.2
    have hlow : ∀ a : E, cR * ‖a‖ ≤ ‖rot (Zf δ) a‖ := fun a => by
      have hδr' : δ < δr := lt_of_lt_of_le hδlt hδr_le
      simpa [rotC_apply] using hrot δ hδpos hδr' a
    rw [hLf_eq δ hδpos hδlt]
    exact PVLin_close hZunit hcRpos hlow (baseL_normal x)
  have hclose_half : ∀ δ, 0 < δ → δ < δ0 → ∀ x : Vec 11,
      ‖Lf δ x - baseL x‖ ≤ (cLmax / 2) * ‖x‖ := by
    intro δ hδpos hδlt x
    have hδc' : δ < δc := lt_of_lt_of_le hδlt hδc_le
    have hd_lt : ‖Zf δ - optSeven‖ < eps := hconvδ δ hδpos hδc'
    have h1 : Cdiff * ‖Zf δ - optSeven‖ * ‖baseL x‖ ≤
        Cdiff * eps * (CL0 * ‖x‖) := by
      have hle : Cdiff * ‖Zf δ - optSeven‖ * ‖baseL x‖ ≤
          Cdiff * eps * ‖baseL x‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd_lt.le hCdiffpos.le)
          (norm_nonneg _)
      have h2 : Cdiff * eps * ‖baseL x‖ ≤ Cdiff * eps * (CL0 * ‖x‖) :=
        mul_le_mul_of_nonneg_left (hL0_up x) (mul_nonneg hCdiffpos.le hepspos.le)
      linarith
    have hcoef : Cdiff * eps * CL0 ≤ cLmax / 2 := by
      have hden : 0 < 2 * (Cdiff + 1) * (CL0 + 1) := by positivity
      have hle : Cdiff * CL0 / (2 * (Cdiff + 1) * (CL0 + 1)) ≤ 1 / 2 := by
        rw [div_le_iff₀ hden]
        nlinarith [hCdiffpos, hCL0pos]
      have heq : Cdiff * eps * CL0 =
          cLmax * (Cdiff * CL0 / (2 * (Cdiff + 1) * (CL0 + 1))) := by
        dsimp [eps]
        field_simp [hCdiffpos.ne', hCL0pos.ne', hcLmaxpos.ne']
      rw [heq]
      calc cLmax * (Cdiff * CL0 / (2 * (Cdiff + 1) * (CL0 + 1)))
          ≤ cLmax * (1 / 2) := mul_le_mul_of_nonneg_left hle hcLmaxpos.le
        _ = cLmax / 2 := by ring
    have h3 := mul_le_mul_of_nonneg_right hcoef (norm_nonneg x)
    have h4 : Cdiff * eps * (CL0 * ‖x‖) = (Cdiff * eps * CL0) * ‖x‖ := by ring
    rw [h4] at h1
    have h5 : ‖Lf δ x - baseL x‖ ≤ Cdiff * ‖Zf δ - optSeven‖ * ‖baseL x‖ :=
      hclose_all δ hδpos hδlt x
    linarith
  have hCLle : CL0 + cLmax / 2 ≤ 10 := by
    have h1 : cLmax / 2 ≤ (10 - CL0) / 2 := by linarith [hcLmax_le']
    linarith
  refine ⟨δ0, hδ0pos, cLmax / 2, by positivity, CL0 + cLmax / 2, by positivity, hCLle, Cdiff,
    hCdiffpos, Lf, ?_, ?_⟩
  · intro δ hδpos hδlt
    have hδg' : δ < δg := lt_of_lt_of_le hδlt hδg_le
    have hgood' := hgoodδ δ hδpos hδg'
    have hZunit : UnitPoints (Zf δ) := hgood'.1.2
    have hZfull : FullRank (Zf δ) := hgood'.2
    have hlow : ∀ a : E, cR * ‖a‖ ≤ ‖rot (Zf δ) a‖ := fun a => by
      have hδr' : δ < δr := lt_of_lt_of_le hδlt hδr_le
      simpa [rotC_apply] using hrot δ hδpos hδr' a
    have hinj : Function.Injective (Lf δ) := by
      refine injective_of_close (c := cLmax / 2) hcL0pos (by linarith [hcLmax_le]) hL0_low ?_
      intro x
      exact hclose_half δ hδpos hδlt x
    have hrange : Set.range (Lf δ) = {v | normalSlice (Zf δ) v} := by
      have heqL : Lf δ = (PVLin (Zf δ) hcRpos hlow).comp baseL :=
        hLf_eq δ hδpos hδlt
      have hinj' : Function.Injective ((PVLin (Zf δ) hcRpos hlow).comp baseL) := by
        rw [← heqL]
        exact hinj
      rw [heqL]
      ext v
      constructor
      · rintro ⟨x, rfl⟩
        exact PVLin_normalSlice hZunit hcRpos hlow (baseL x)
      · intro hv
        have hle : LinearMap.range ((PVLin (Zf δ) hcRpos hlow).comp baseL) ≤
            M3P.normal (Zf δ) := by
          rintro v ⟨x, rfl⟩
          rw [M3P.normal_iff]
          exact PVLin_normalSlice hZunit hcRpos hlow (baseL x)
        have hdim : Module.finrank ℝ
            (LinearMap.range ((PVLin (Zf δ) hcRpos hlow).comp baseL)) = 11 := by
          rw [LinearMap.finrank_range_of_inj hinj']
          simp [Vec]
        have hnormal_dim : Module.finrank ℝ (M3P.normal (Zf δ)) = 11 := by
          have h := M3P.normal_dim (n := 7) hgood'.1 hZfull
          omega
        have heq : LinearMap.range ((PVLin (Zf δ) hcRpos hlow).comp baseL) =
            M3P.normal (Zf δ) :=
          Submodule.eq_of_le_of_finrank_eq hle (by rw [hdim, hnormal_dim])
        have hvnorm : v ∈ M3P.normal (Zf δ) := M3P.normal_iff.mpr hv
        rw [← heq] at hvnorm
        exact hvnorm
    refine ⟨hinj, hrange, ?_, ?_, hclose_all δ hδpos hδlt⟩
    · intro x
      have hl := hL0_low x
      have hc := hclose_half δ hδpos hδlt x
      have hrev : ‖baseL x‖ - ‖Lf δ x‖ ≤ ‖baseL x - Lf δ x‖ :=
        norm_sub_norm_le (baseL x) (Lf δ x)
      have hsym : ‖baseL x - Lf δ x‖ = ‖Lf δ x - baseL x‖ := norm_sub_rev _ _
      have hxnn : 0 ≤ ‖x‖ := norm_nonneg x
      have hmul : (cLmax / 2) * ‖x‖ ≤ (cL0 / 2) * ‖x‖ := by
        have := mul_le_mul_of_nonneg_right hcLmax_le hxnn
        nlinarith
      nlinarith
    · intro x
      have hu := hL0_up x
      have hc := hclose_half δ hδpos hδlt x
      have htri : ‖Lf δ x‖ ≤ ‖Lf δ x - baseL x‖ + ‖baseL x‖ := by
        calc ‖Lf δ x‖ = ‖(Lf δ x - baseL x) + baseL x‖ := by rw [sub_add_cancel]
          _ ≤ ‖Lf δ x - baseL x‖ + ‖baseL x‖ := norm_add_le _ _
      nlinarith [norm_nonneg x]
  · -- operator-norm convergence to `baseL`
    have hZ : Tendsto (fun δ => ‖Zf δ - optSeven‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h := (hcont.sub (tendsto_const_nhds (x := optSeven))).norm
      simpa using h
    have hδ0ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < δ0 :=
      nhdsWithin_le_nhds (Iio_mem_nhds hδ0pos)
    have hbound : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        ‖(Lf δ).toContinuousLinearMap - baseL.toContinuousLinearMap‖ ≤
          Cdiff * ‖baseL.toContinuousLinearMap‖ * ‖Zf δ - optSeven‖ := by
      filter_upwards [self_mem_nhdsWithin, hδ0ev] with δ hδpos hδlt
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
      have h := hclose_all δ hδpos hδlt x
      calc ‖((Lf δ).toContinuousLinearMap - baseL.toContinuousLinearMap) x‖
          = ‖Lf δ x - baseL x‖ := rfl
        _ ≤ Cdiff * ‖Zf δ - optSeven‖ * ‖baseL x‖ := h
        _ ≤ Cdiff * ‖Zf δ - optSeven‖ *
              (‖baseL.toContinuousLinearMap‖ * ‖x‖) := by
            gcongr
            exact baseL.toContinuousLinearMap.le_opNorm x
        _ = Cdiff * ‖baseL.toContinuousLinearMap‖ * ‖Zf δ - optSeven‖ * ‖x‖ := by ring
    have hzero : Tendsto (fun δ => Cdiff * ‖baseL.toContinuousLinearMap‖ *
        ‖Zf δ - optSeven‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have := hZ.const_mul (Cdiff * ‖baseL.toContinuousLinearMap‖)
      simpa [mul_comm, mul_left_comm, mul_assoc] using this
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun δ => norm_nonneg _) hbound hzero

/-- Right inverses of the active-edge derivative map, uniformly bounded along a
family with a controlled chart linear. -/
theorem branch_rightInverse_of_chart_family
    (S : Finset (Fin 7 × Fin 7))
    (hS : ∀ t : {p : Fin 7 × Fin 7 // p ∈ S} → ℝ,
      ∃ v : Points 7, Tangent optSeven v ∧
        ∀ p : {p : Fin 7 × Fin 7 // p ∈ S}, edgeD optSeven v p.1.1 p.1.2 = t p)
    (Zf : ℝ → Points 7) (hcont : Tendsto Zf (𝓝[>] (0 : ℝ)) (𝓝 optSeven))
    (hgood : ∀ᶠ δ in 𝓝[>] (0 : ℝ), Configuration (Zf δ) ∧ FullRank (Zf δ))
    (Lf : ℝ → (Vec 11 →ₗ[ℝ] Points 7))
    (hLtend : Tendsto (fun δ => (Lf δ).toContinuousLinearMap) (𝓝[>] (0 : ℝ))
      (𝓝 baseL.toContinuousLinearMap)) :
    ∃ δ0 > 0, ∃ K > 0, ∀ δ, 0 < δ → δ < δ0 →
      ∃ R : ({p : Fin 7 × Fin 7 // p ∈ S} → ℝ) →L[ℝ] Vec 11,
        (∀ t, actEdgeLin S (Zf δ) (Lf δ) (R t) = t) ∧ ‖R‖ ≤ K := by
  classical
  let J : ℝ → (Vec 11 →L[ℝ] ({p : Fin 7 × Fin 7 // p ∈ S} → ℝ)) := fun δ =>
    (actEdgeLin S (Zf δ) (Lf δ)).toContinuousLinearMap
  let J0 : Vec 11 →L[ℝ] ({p : Fin 7 × Fin 7 // p ∈ S} → ℝ) :=
    (actEdgeLin S optSeven baseL).toContinuousLinearMap
  obtain ⟨R0lin, hR0lin⟩ := LinearMap.exists_rightInverse_of_surjective
    (actEdgeLin S optSeven baseL)
    (LinearMap.range_eq_top.mpr (actEdgeLin_optSeven_surjective S hS))
  let R0 : ({p : Fin 7 × Fin 7 // p ∈ S} → ℝ) →L[ℝ] Vec 11 :=
    R0lin.toContinuousLinearMap
  have hR0 : ∀ t, J0 (R0 t) = t := by
    intro t
    have h := congrArg (fun f : ({p : Fin 7 × Fin 7 // p ∈ S} → ℝ) →ₗ[ℝ]
      ({p : Fin 7 × Fin 7 // p ∈ S} → ℝ) => f t) hR0lin
    simpa [J0, R0] using h
  have hJ : Tendsto J (𝓝[>] (0 : ℝ)) (𝓝 J0) := by
    have hZ : Tendsto (fun δ => ‖Zf δ - optSeven‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h := (hcont.sub (tendsto_const_nhds (x := optSeven))).norm
      simpa using h
    have hL : Tendsto (fun δ => ‖(Lf δ).toContinuousLinearMap -
        baseL.toContinuousLinearMap‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h := (hLtend.sub (tendsto_const_nhds (x := baseL.toContinuousLinearMap))).norm
      simpa using h
    have hzero : Tendsto (fun δ => 2 * ‖(Lf δ).toContinuousLinearMap -
        baseL.toContinuousLinearMap‖ +
          2 * ‖baseL.toContinuousLinearMap‖ * ‖Zf δ - optSeven‖)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h1 : Tendsto (fun δ => 2 * ‖(Lf δ).toContinuousLinearMap -
          baseL.toContinuousLinearMap‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using hL.const_mul 2
      have h2 : Tendsto (fun δ => 2 * ‖baseL.toContinuousLinearMap‖ *
          ‖Zf δ - optSeven‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have := hZ.const_mul (2 * ‖baseL.toContinuousLinearMap‖)
        simpa [mul_comm, mul_left_comm, mul_assoc] using this
      simpa using h1.add h2
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun δ => norm_nonneg _) ?_ hzero
    filter_upwards [hgood] with δ hgoodδ
    have hZunit : UnitPoints (Zf δ) := hgoodδ.1.2
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun p => ?_
    have hcoord : (J δ - J0) v p = edgeD (Zf δ) (Lf δ v) p.1.1 p.1.2 -
        edgeD optSeven (baseL v) p.1.1 p.1.2 := rfl
    rw [Real.norm_eq_abs, hcoord]
    have hb := abs_edgeD_sub_le (Zf δ) optSeven (Lf δ v) (baseL v) p.1
      hZunit KKT.optSeven_unit
    have h1 : ‖Lf δ v - baseL v‖ ≤ ‖(Lf δ).toContinuousLinearMap -
        baseL.toContinuousLinearMap‖ * ‖v‖ := by
      have h := ContinuousLinearMap.le_opNorm
        ((Lf δ).toContinuousLinearMap - baseL.toContinuousLinearMap) v
      simpa using h
    have h2 : ‖baseL v‖ ≤ ‖baseL.toContinuousLinearMap‖ * ‖v‖ :=
      baseL.toContinuousLinearMap.le_opNorm v
    have h3 : 2 * ‖Lf δ v - baseL v‖ ≤
        2 * (‖(Lf δ).toContinuousLinearMap - baseL.toContinuousLinearMap‖ * ‖v‖) := by
      gcongr
    have h4 : 2 * ‖baseL v‖ * ‖Zf δ - optSeven‖ ≤
        2 * (‖baseL.toContinuousLinearMap‖ * ‖v‖) * ‖Zf δ - optSeven‖ := by
      have := mul_le_mul_of_nonneg_right h2 (norm_nonneg (Zf δ - optSeven))
      nlinarith
    calc |edgeD (Zf δ) (Lf δ v) p.1.1 p.1.2 -
          edgeD optSeven (baseL v) p.1.1 p.1.2|
        ≤ 2 * ‖Lf δ v - baseL v‖ + 2 * ‖baseL v‖ * ‖Zf δ - optSeven‖ := hb
      _ ≤ 2 * (‖(Lf δ).toContinuousLinearMap - baseL.toContinuousLinearMap‖ * ‖v‖) +
            2 * (‖baseL.toContinuousLinearMap‖ * ‖v‖) * ‖Zf δ - optSeven‖ := by
          linarith
      _ = (2 * ‖(Lf δ).toContinuousLinearMap - baseL.toContinuousLinearMap‖ +
            2 * ‖baseL.toContinuousLinearMap‖ * ‖Zf δ - optSeven‖) * ‖v‖ := by ring
  obtain ⟨δ0, hδ0pos, K, hKpos, hK⟩ :=
    uniform_rightInverse_of_tendsto J J0 R0 hR0 hJ
  refine ⟨δ0, hδ0pos, K, hKpos, ?_⟩
  intro δ hδpos hδlt
  obtain ⟨R, hR, hRnorm⟩ := hK δ hδpos hδlt
  refine ⟨R, ?_, hRnorm⟩
  intro t
  have h := hR t
  simpa [J] using h

end Sphere.Proofs.M528Work.M2Final
