import SphereWork.M528.KKT.Geometry
import SphereWork.M528.KKT.Abstract

/-!
# Quantitative derivative lower bound for the slice chart

For a configuration `Z` and a controlled linear parametrization `L` of
`normalSlice Z`, the derivative at `0` of the slice chart `chart Z L` has a
positive lower bound controlled by the linear and rotational constants.
-/

set_option maxHeartbeats 2000000

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set

namespace Sphere.Proofs.M528Work.KKT

open Sphere Sphere.Tasks Sphere.Proofs.M528Work.M3P

/-! ## Adjoint and spin preliminaries -/

lemma adj_add (A B : Mat) : adj (A + B) = adj A + adj B := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℝ
  intro y
  simp [adj_inner, inner_add_left, inner_add_right]

lemma adj_neg (A : Mat) : adj (-A) = -adj A := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℝ
  intro y
  simp [adj_inner]

lemma adj_adj (A : Mat) : adj (adj A) = A := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℝ
  intro y
  rw [adj_inner]
  exact adj_right A x y

lemma adj_sub (A B : Mat) : adj (A - B) = adj A - adj B := by
  simpa [sub_eq_add_neg, adj_add, adj_neg] using adj_add A (-B)

lemma adj_spinL (w : E) : adj (spinL w) = - spinL w := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℝ
  intro y
  rw [adj_inner]
  have h := skew_spin w x y
  have h' : ⟪x, spinL w y⟫ = -⟪spinL w x, y⟫ := by
    change ⟪x, spin w y⟫ = -⟪spin w x, y⟫
    linarith
  rw [h']
  simp

lemma spinL_injective : Function.Injective spinL := by
  intro w z h
  have h0 : spinL (w - z) = 0 := by rw [map_sub, h, sub_self]
  have h1 : spin (w - z) = 0 := by
    apply LinearMap.ext
    intro x
    change spinL (w - z) x = 0
    rw [h0]; rfl
  have h2 := congrArg extract h1
  have h2' : w - z = extract 0 := by
    simpa [extract_spin] using h2
  have hzero : extract (0 : E →ₗ[ℝ] E) = 0 := by
    apply PiLp.ext; intro i; fin_cases i <;> simp [extract, xyz]
  rw [hzero] at h2'
  exact sub_eq_zero.mp h2'

lemma spinL_antilipschitz : ∃ Ks > 0, ∀ w : E, ‖w‖ ≤ Ks * ‖spinL w‖ := by
  obtain ⟨Ks, hKs, hanti⟩ := LinearMap.exists_antilipschitzWith (𝕜 := ℝ) (E := E) (F := Mat)
    (spinL.toLinearMap) (LinearMap.ker_eq_bot.mpr spinL_injective)
  refine ⟨(Ks : ℝ), by exact_mod_cast hKs, fun w => ?_⟩
  have h := hanti.le_mul_norm (map_zero spinL.toLinearMap) w
  simpa using h

lemma spinL_norm_le (w : E) : ‖spinL w‖ ≤ ‖w‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg w) ?_
  intro x
  change ‖spin w x‖ ≤ ‖w‖ * ‖x‖
  exact spin_norm_le w x

/-! ## Quantitative splitting of `A + adj A + spinL w` -/

/-- A uniform bound expressing the symmetric part and the spin variable in
terms of `A + adj A + spinL w`. -/
lemma sym_spin_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : Mat) (w : E),
      let e := A + adj A + spinL w
      ‖A + adj A‖ ≤ C * ‖e‖ ∧ ‖w‖ ≤ C * ‖e‖ := by
  have hadj : 0 ≤ ‖adj‖ := norm_nonneg adj
  obtain ⟨Ks, hKs, hKsbound⟩ := spinL_antilipschitz
  let C0 : ℝ := (1 + ‖adj‖) / 2 + 1
  let C : ℝ := C0 * (Ks + 1)
  have hC0 : 0 < C0 := by dsimp [C0]; linarith
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun A w => ?_⟩
  let e := A + adj A + spinL w
  have he_sum : e + adj e = (A + adj A) + (A + adj A) := by
    dsimp [e]
    rw [map_add, map_add, adj_adj, adj_spinL]
    abel
  have he_diff : e - adj e = (spinL w) + (spinL w) := by
    dsimp [e]
    rw [map_add, map_add, adj_adj, adj_spinL]
    abel
  have half_add : ∀ x : Mat, (1 / 2 : ℝ) • (x + x) = x := by
    intro x
    rw [smul_add, ← add_smul]
    norm_num
  have hsym_eq : A + adj A = (1 / 2 : ℝ) • (e + adj e) := by
    rw [he_sum]
    exact (half_add (A + adj A)).symm
  have hspin_eq : spinL w = (1 / 2 : ℝ) • (e - adj e) := by
    rw [he_diff]
    exact (half_add (spinL w)).symm
  have he_adj_bound : ‖adj e‖ ≤ ‖adj‖ * ‖e‖ := ContinuousLinearMap.le_opNorm adj e
  have hC0leC : C0 ≤ C := by
    dsimp [C]; have hKs1 : 1 ≤ Ks + 1 := by linarith
    nlinarith [hC0]
  have hsym_bound : ‖A + adj A‖ ≤ C0 * ‖e‖ := by
    rw [hsym_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    have h1 : ‖e + adj e‖ ≤ ‖e‖ + ‖adj e‖ := norm_add_le _ _
    have h12 : ‖e + adj e‖ ≤ ‖e‖ + ‖adj‖ * ‖e‖ := by linarith [h1, he_adj_bound]
    have hmult := mul_le_mul_of_nonneg_left h12 (by norm_num : (0:ℝ) ≤ 1/2)
    have hrewrite : (1 / 2) * (‖e‖ + ‖adj‖ * ‖e‖) = (1 + ‖adj‖) / 2 * ‖e‖ := by ring
    have hle : (1 + ‖adj‖) / 2 * ‖e‖ ≤ C0 * ‖e‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg e)
      dsimp [C0]; linarith
    linarith [hmult, hrewrite, hle]
  have hspin_bound : ‖spinL w‖ ≤ C0 * ‖e‖ := by
    rw [hspin_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    have h1 : ‖e - adj e‖ ≤ ‖e‖ + ‖adj e‖ := norm_sub_le _ _
    have h12 : ‖e - adj e‖ ≤ ‖e‖ + ‖adj‖ * ‖e‖ := by linarith [h1, he_adj_bound]
    have hmult := mul_le_mul_of_nonneg_left h12 (by norm_num : (0:ℝ) ≤ 1/2)
    have hrewrite : (1 / 2) * (‖e‖ + ‖adj‖ * ‖e‖) = (1 + ‖adj‖) / 2 * ‖e‖ := by ring
    have hle : (1 + ‖adj‖) / 2 * ‖e‖ ≤ C0 * ‖e‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg e)
      dsimp [C0]; linarith
    linarith [hmult, hrewrite, hle]
  constructor
  · have := hsym_bound
    have hC0C : C0 * ‖e‖ ≤ C * ‖e‖ := mul_le_mul_of_nonneg_right hC0leC (norm_nonneg e)
    linarith
  · have hw := hKsbound w
    have h1 : ‖w‖ ≤ Ks * ‖spinL w‖ := hw
    have h2 : Ks * ‖spinL w‖ ≤ Ks * (C0 * ‖e‖) := by gcongr
    have hcoef : Ks * C0 ≤ C0 * (Ks + 1) := by
      have : C0 * (Ks + 1) = C0 * Ks + C0 := by ring
      have h0 : 0 < C0 := hC0
      nlinarith
    have h3 : Ks * (C0 * ‖e‖) ≤ C0 * (Ks + 1) * ‖e‖ := by
      calc Ks * (C0 * ‖e‖) = (Ks * C0) * ‖e‖ := by ring
        _ ≤ (C0 * (Ks + 1)) * ‖e‖ := mul_le_mul_of_nonneg_right hcoef (norm_nonneg e)
    have hCe : C0 * (Ks + 1) = C := rfl
    linarith [h1, h2, h3]

/-- Lower bound of the Gram operator from the rotational lower bound. -/
lemma gramOp_lower {Z : Points 7} {cR : ℝ} (hcR : 0 < cR)
    (hlow : ∀ a : E, cR * ‖a‖ ≤ ‖rotC Z a‖) (a : E) :
    cR ^ 2 * ‖a‖ ≤ ‖gramOp Z a‖ := by
  have hpos : cR ^ 2 * ‖a‖ ^ 2 ≤ ⟪gramOp Z a, a⟫ := by
    rw [gramOp_inner]
    have hrot : ‖rot Z a‖ = ‖rotC Z a‖ := by rw [rotC_apply]
    calc cR ^ 2 * ‖a‖ ^ 2 = (cR * ‖a‖) ^ 2 := by ring
      _ ≤ ‖rot Z a‖ ^ 2 := by
          have hnn : 0 ≤ cR * ‖a‖ := by positivity
          exact pow_le_pow_left₀ hnn (by simpa [hrot] using hlow a) 2
      _ ≤ pInner (rot Z a) (rot Z a) := norm_sq_le_pInner_self _
  have hcs : ⟪gramOp Z a, a⟫ ≤ ‖gramOp Z a‖ * ‖a‖ := by
    simpa using real_inner_le_norm (gramOp Z a) a
  by_cases ha0 : ‖a‖ = 0
  · simp [ha0]
  · have hapos : 0 < ‖a‖ := lt_of_le_of_ne (norm_nonneg a) (Ne.symm ha0)
    have h2 : cR ^ 2 * ‖a‖ ^ 2 ≤ ‖gramOp Z a‖ * ‖a‖ := le_trans hpos hcs
    have h2' : cR ^ 2 * ‖a‖ * ‖a‖ ≤ ‖gramOp Z a‖ * ‖a‖ := by
      calc cR ^ 2 * ‖a‖ * ‖a‖ = cR ^ 2 * ‖a‖ ^ 2 := by ring
        _ ≤ ‖gramOp Z a‖ * ‖a‖ := h2
    exact le_of_mul_le_mul_right h2' hapos


/-! ## Symmetric and skew parts of a matrix -/

/-- Symmetric part of a matrix. -/
def symPart (A : Mat) : Mat := (1 / 2 : ℝ) • (A + adj A)

/-- Skew part of a matrix. -/
def skewPart (A : Mat) : Mat := (1 / 2 : ℝ) • (A - adj A)

lemma symPart_add_skewPart (A : Mat) : symPart A + skewPart A = A := by
  dsimp [symPart, skewPart]
  have h : (A + adj A) + (A - adj A) = A + A := by abel
  calc (1 / 2 : ℝ) • (A + adj A) + (1 / 2 : ℝ) • (A - adj A)
      = (1 / 2 : ℝ) • ((A + adj A) + (A - adj A)) := (smul_add _ _ _).symm
    _ = (1 / 2 : ℝ) • (A + A) := by rw [h]
    _ = A := by
      rw [smul_add, ← add_smul]
      norm_num

lemma skewPart_skew (A : Mat) (x y : E) :
    ⟪skewPart A x, y⟫ + ⟪x, skewPart A y⟫ = 0 := by
  dsimp [skewPart]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    adj_inner, adj_right, real_inner_comm x (A y), real_inner_comm x (adj A y)]
  ring

/-- Every skew matrix is a spin matrix. -/
noncomputable def skewVec (A : Mat) : E := extract (skewPart A).toLinearMap

lemma skewPart_eq_spinL (A : Mat) : skewPart A = spinL (skewVec A) := by
  have h := spin_extract (A := (skewPart A).toLinearMap) (skewPart_skew A)
  apply ContinuousLinearMap.ext
  intro x
  have hx := LinearMap.congr_fun h x
  change skewPart A x = spin (skewVec A) x
  exact hx.symm

/-! ## Quantitative lower bound for the slice chart derivative -/

/-- The derivative at `0` of the slice chart has a positive lower bound which
is uniform for all configurations and linear parametrizations satisfying fixed
metric bounds. -/
theorem chart_deriv_lower_uniform {cL cR : ℝ} (hcL : 0 < cL) (hcR : 0 < cR) :
    ∃ cH > 0, ∀ (Z : Points 7) (L : Vec 11 →ₗ[ℝ] Points 7),
      Configuration Z → FullRank Z → Function.Injective L →
      Set.range L = {v | normalSlice Z v} →
      (∀ x : Vec 11, cL * ‖x‖ ≤ ‖L x‖) →
      (∀ a : E, cR * ‖a‖ ≤ ‖rotC Z a‖) →
      ∀ u : M3P.Dom 7,
        cH * ‖u‖ ≤ ‖(fderiv ℝ (M3P.chart Z L) 0) u‖ := by
  obtain ⟨Cs, hCspos, hsymspin⟩ := sym_spin_bounds
  let CA : ℝ := Cs + 2 * (7 / cR ^ 2) + (Cs + 2 * Cs * (7 / cR ^ 2))
  let Cz : ℝ := (1 / cL) * ((2 + 2 * Cs) + (7 / cR ^ 2) * (2 + 2 * Cs))
  let K0 : ℝ := CA + Cz + (1 + Cs) + Cs + 1
  have hK0pos : 0 < K0 := by
    dsimp [K0]
    have h1 : 0 ≤ CA := by
      dsimp [CA]
      have h7 : 0 ≤ 7 / cR ^ 2 := by positivity
      have := hCspos.le
      positivity
    have h2 : 0 ≤ Cz := by
      dsimp [Cz]
      have h7 : 0 ≤ 7 / cR ^ 2 := by positivity
      have := hCspos.le
      positivity
    have h3 : 0 ≤ 1 + Cs := by linarith [hCspos.le]
    have h4 : 0 ≤ Cs := hCspos.le
    linarith
  refine ⟨1 / (2 * K0), by positivity, ?_⟩
  intro Z L hZc hfull hLinj hLrange hLlow hRlow u
  let A : Mat := u.1
  let z : Vec 11 := u.2.1
  let s : Vec 7 := u.2.2.1
  let w : E := u.2.2.2
  obtain ⟨H, hHstrict, hH1, hH2⟩ := M3P.chart_deriv (n := 7) hZc L
  have hHfd : fderiv ℝ (M3P.chart Z L) 0 = H := hHstrict.hasFDerivAt.fderiv
  rw [hHfd]
  let h : Points 7 := (H u).1
  let e : Mat := (H u).2
  have he : e = A + adj A + spinL w := hH2 u
  have hzu : L z ∈ {v | normalSlice Z v} := by
    rw [← hLrange]; exact ⟨z, rfl⟩
  have hLz_tan : Tangent Z (L z) := hzu.1
  have hLz_normal : normalSlice Z (L z) := hzu
  have hZunit : UnitPoints Z := hZc.2
  -- bounds on symmetric part and w from e
  have hsym_e := (hsymspin A w).1
  have hw_e := (hsymspin A w).2
  have hsymA_bound : ‖symPart A‖ ≤ Cs * ‖e‖ := by
    have h1 : ‖A + adj A‖ ≤ Cs * ‖e‖ := by
      have h' := (hsymspin A w).1
      rw [← he] at h'
      exact h'
    have : symPart A = (1 / 2 : ℝ) • (A + adj A) := rfl
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    have h2 : (1 / 2) * ‖A + adj A‖ ≤ (1 / 2) * (Cs * ‖e‖) := by gcongr
    have h3 : (1 / 2) * (Cs * ‖e‖) ≤ Cs * ‖e‖ := by
      have hCsnn : 0 ≤ Cs := hCspos.le
      have hnn : 0 ≤ ‖e‖ := norm_nonneg e
      nlinarith
    linarith
  -- skew part and spin vector
  let a : E := skewVec A
  have hskew : skewPart A = spinL a := skewPart_eq_spinL A
  -- bound on s
  have hs_bound : ‖s‖ ≤ ‖h‖ + Cs * ‖e‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    have hi := hH1 u i
    have hinner : ⟪h i, Z i⟫ = ⟪L z i, Z i⟫ + s i * ⟪Z i, Z i⟫ + ⟪A (Z i), Z i⟫ := by
      have hi' : h i = L z i + s i • Z i + A (Z i) := hi
      rw [hi', inner_add_left, inner_add_left, real_inner_smul_left]
    have hLzero : ⟪L z i, Z i⟫ = 0 := by
      rw [real_inner_comm]; exact hLz_tan i
    have hZself : ⟪Z i, Z i⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, hZunit i]; norm_num
    have hskewzero : ⟪skewPart A (Z i), Z i⟫ = 0 := by
      have h := skewPart_skew A (Z i) (Z i)
      have hcomm : ⟪Z i, skewPart A (Z i)⟫ = ⟪skewPart A (Z i), Z i⟫ := real_inner_comm _ _
      linarith
    have hAdecomp : A (Z i) = symPart A (Z i) + skewPart A (Z i) := by
      have := congrArg (fun B : Mat => B (Z i)) (symPart_add_skewPart A) |> fun h => h.symm
      simpa using this
    have hsi : s i = ⟪h i, Z i⟫ - ⟪symPart A (Z i), Z i⟫ := by
      have h := hinner
      rw [hLzero, hZself, hAdecomp, inner_add_left, hskewzero, add_zero] at h
      linarith
    rw [hsi]
    have hb1 : |⟪h i, Z i⟫| ≤ ‖h i‖ := by
      have := abs_real_inner_le_norm (h i) (Z i)
      rw [hZunit i, mul_one] at this
      exact this
    have hb2 : |⟪symPart A (Z i), Z i⟫| ≤ ‖symPart A‖ := by
      have h1 := abs_real_inner_le_norm (symPart A (Z i)) (Z i)
      rw [hZunit i, mul_one] at h1
      have h2 : ‖symPart A (Z i)‖ ≤ ‖symPart A‖ := by
        have h := ContinuousLinearMap.le_opNorm (symPart A) (Z i)
        rw [hZunit i, mul_one] at h
        exact h
      linarith
    have hle : |⟪h i, Z i⟫ - ⟪symPart A (Z i), Z i⟫| ≤
        ‖h i‖ + ‖symPart A‖ := by
      calc |⟪h i, Z i⟫ - ⟪symPart A (Z i), Z i⟫|
          ≤ |⟪h i, Z i⟫| + |⟪symPart A (Z i), Z i⟫| := abs_sub _ _
        _ ≤ ‖h i‖ + ‖symPart A‖ := add_le_add hb1 hb2
    have hhi : ‖h i‖ ≤ ‖h‖ := norm_le_pi_norm h i
    have hsymle := hsymA_bound
    calc |⟪h i, Z i⟫ - ⟪symPart A (Z i), Z i⟫|
        ≤ ‖h i‖ + ‖symPart A‖ := hle
      _ ≤ ‖h‖ + Cs * ‖e‖ := by linarith
  -- R vector
  let Rvec : Points 7 := fun i => h i - s i • Z i - symPart A (Z i)
  have hRnorm : ‖Rvec‖ ≤ 2 * ‖h‖ + 2 * Cs * ‖e‖ := by
    have h1 : ‖Rvec‖ ≤ ‖h‖ + ‖(fun i => s i • Z i)‖ + ‖(fun i => symPart A (Z i))‖ := by
      have hs1 : Rvec = h - (fun i => s i • Z i) - (fun i => symPart A (Z i)) := rfl
      rw [hs1]
      have htri := norm_tri_P (h) (fun i => s i • Z i) (fun i => symPart A (Z i))
      -- this gives ‖h - symA‖? need three-term; use norm_sub_le twice
      have hA := norm_sub_le h (fun i => s i • Z i)
      have hB := norm_sub_le (h - (fun i => s i • Z i)) (fun i => symPart A (Z i))
      -- easier: triangle via abel
      have heq : h - (fun i => s i • Z i) - (fun i => symPart A (Z i)) =
          (h - (fun i => s i • Z i)) - (fun i => symPart A (Z i)) := rfl
      have := norm_sub_le (h - (fun i => s i • Z i)) (fun i => symPart A (Z i))
      have := norm_sub_le h (fun i => s i • Z i)
      linarith
    have h2 : ‖(fun i => s i • Z i)‖ ≤ ‖s‖ := by
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg s)).mpr fun i => ?_
      rw [norm_smul, hZunit i, mul_one]
      exact norm_le_pi_norm s i
    have h3 : ‖(fun i => symPart A (Z i))‖ ≤ ‖symPart A‖ := by
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg (symPart A))).mpr fun i => ?_
      exact ContinuousLinearMap.le_opNorm (symPart A) (Z i) |>.trans (by rw [hZunit i, mul_one])
    have hs := hs_bound
    have hsA := hsymA_bound
    have hhnn : 0 ≤ ‖h‖ := norm_nonneg h
    linarith
  have hRdecomp : Rvec = L z + rotC Z a := by
    funext i
    have hi := hH1 u i
    have hAdecomp : A (Z i) = symPart A (Z i) + skewPart A (Z i) := by
      have := congrArg (fun B : Mat => B (Z i)) (symPart_add_skewPart A) |> fun h => h.symm
      simpa using this
    rw [show Rvec i = h i - s i • Z i - symPart A (Z i) from rfl,
      show h i = L z i + s i • Z i + A (Z i) from hi, hAdecomp, hskew]
    simp only [Pi.add_apply]
    rw [rotC_apply]
    change L z i + s i • Z i + (symPart A (Z i) + spinL a (Z i)) - s i • Z i -
      symPart A (Z i) = L z i + spin a (Z i)
    abel
  -- Gram bounds
  have hgram_abs : ∀ b : E, |⟪gramOp Z a, b⟫| ≤ 7 * ‖Rvec‖ * ‖b‖ := by
    intro b
    have hp : pInner Rvec (rotC Z b) = ⟪gramOp Z a, b⟫ := by
      rw [hRdecomp, pInner_add_left]
      have hLzero : pInner (L z) (rotC Z b) = 0 := by
        apply hLz_normal.2
        rw [rotC_apply]
        exact rot_mem.mp ⟨b, rfl⟩
      rw [hLzero, zero_add]
      have hgram := gramOp_inner Z a b
      rw [rotC_apply, rotC_apply]
      exact hgram.symm
    rw [← hp]
    calc |pInner Rvec (rotC Z b)| ≤ 7 * ‖Rvec‖ * ‖rotC Z b‖ := abs_pInner_le _ _
      _ ≤ 7 * ‖Rvec‖ * ‖b‖ := by
          have hrotle := rotC_norm_le hZunit b
          gcongr
  have hgram_a : ‖gramOp Z a‖ ≤ 7 * ‖Rvec‖ := by
    have h := hgram_abs (gramOp Z a)
    have hself : ⟪gramOp Z a, gramOp Z a⟫ = ‖gramOp Z a‖ ^ 2 := by
      rw [real_inner_self_eq_norm_sq]
    rw [hself] at h
    by_cases h0 : ‖gramOp Z a‖ = 0
    · rw [h0]; positivity
    · have hpos : 0 < ‖gramOp Z a‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have h1 : ‖gramOp Z a‖ ≤ 7 * ‖Rvec‖ := by
        have := h
        have h2 : ‖gramOp Z a‖ ^ 2 = ‖gramOp Z a‖ * ‖gramOp Z a‖ := by ring
        rw [h2] at this
        exact le_of_mul_le_mul_right (by simpa [mul_assoc] using this) hpos
      exact h1
  have ha_bound : ‖a‖ ≤ (7 / cR ^ 2) * ‖Rvec‖ := by
    have h1 := gramOp_lower hcR (Z := Z) ?_ a
    · have h2 : cR ^ 2 * ‖a‖ ≤ 7 * ‖Rvec‖ := le_trans h1 hgram_a
      rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hcR)]
      nlinarith
    · intro b
      rw [rotC_apply]
      exact hRlow b
  have hLz_bound : ‖L z‖ ≤ ‖Rvec‖ + ‖a‖ := by
    -- R = Lz + rotCa => Lz = R - rotCa
    have heq : L z = Rvec - rotC Z a := by rw [hRdecomp]; abel
    rw [heq]
    calc ‖Rvec - rotC Z a‖ ≤ ‖Rvec‖ + ‖rotC Z a‖ := norm_sub_le _ _
      _ ≤ ‖Rvec‖ + ‖a‖ := by gcongr; exact rotC_norm_le hZunit a
  have hz_bound : cL * ‖z‖ ≤ ‖Rvec‖ + ‖a‖ := by
    have hl := hLlow z
    exact le_trans hl hLz_bound
  have hz_le : ‖z‖ ≤ (1 / cL) * (‖Rvec‖ + ‖a‖) := by
    have h := hz_bound
    have h2 : ‖z‖ * cL ≤ ‖Rvec‖ + ‖a‖ := by nlinarith
    calc ‖z‖ = (‖z‖ * cL) * (1 / cL) := by field_simp [hcL.ne']
      _ ≤ (‖Rvec‖ + ‖a‖) * (1 / cL) := by gcongr
      _ = (1 / cL) * (‖Rvec‖ + ‖a‖) := by ring
  -- A bound
  have hAle : ‖A‖ ≤ ‖symPart A‖ + ‖a‖ := by
    have hA : A = symPart A + skewPart A := (symPart_add_skewPart A).symm
    calc ‖A‖ = ‖symPart A + skewPart A‖ := congrArg norm hA
      _ ≤ ‖symPart A‖ + ‖skewPart A‖ := norm_add_le _ _
      _ ≤ ‖symPart A‖ + ‖a‖ := by
          gcongr
          rw [hskew]
          exact spinL_norm_le a
  have hA_bound : ‖A‖ ≤ Cs * ‖e‖ + (7 / cR ^ 2) * ‖Rvec‖ := by
    have := hAle
    have := hsymA_bound
    have := ha_bound
    linarith
  -- collect bounds
  have hR_le : ‖Rvec‖ ≤ 2 * ‖h‖ + 2 * Cs * ‖e‖ := hRnorm
  have h7 : 0 ≤ 7 / cR ^ 2 := by positivity
  have hA_le : ‖A‖ ≤ (Cs + 2 * (7 / cR ^ 2) + (Cs + 2 * Cs * (7 / cR ^ 2))) *
      (‖h‖ + ‖e‖) := by
    have hAb := hA_bound
    have hh := norm_nonneg h
    have he := norm_nonneg e
    have h1 : (7 / cR ^ 2) * ‖Rvec‖ ≤ (7 / cR ^ 2) * (2 * ‖h‖ + 2 * Cs * ‖e‖) := by gcongr
    have h2 : ‖A‖ ≤ Cs * ‖e‖ + (7 / cR ^ 2) * (2 * ‖h‖ + 2 * Cs * ‖e‖) := by linarith
    have hC := hCspos.le
    nlinarith [h2, hh, he, h7, hC, mul_nonneg h7 hh, mul_nonneg h7 he,
      mul_nonneg hC hh, mul_nonneg hC he, mul_nonneg (mul_nonneg hC h7) hh,
      mul_nonneg (mul_nonneg hC h7) he]
  have hz_coeff : ‖z‖ ≤ ((1 / cL) * ((2 + 2 * Cs) + (7 / cR ^ 2) * (2 + 2 * Cs))) *
      (‖h‖ + ‖e‖) := by
    have hR' : ‖Rvec‖ ≤ (2 + 2 * Cs) * (‖h‖ + ‖e‖) := by
      have hh := norm_nonneg h
      have he := norm_nonneg e
      nlinarith [hR_le]
    have ha' : ‖a‖ ≤ (7 / cR ^ 2) * ((2 + 2 * Cs) * (‖h‖ + ‖e‖)) := by
      calc ‖a‖ ≤ (7 / cR ^ 2) * ‖Rvec‖ := ha_bound
        _ ≤ (7 / cR ^ 2) * ((2 + 2 * Cs) * (‖h‖ + ‖e‖)) := by gcongr
    have hsum : ‖Rvec‖ + ‖a‖ ≤ ((1 + 7 / cR ^ 2) * (2 + 2 * Cs)) * (‖h‖ + ‖e‖) := by
      nlinarith [hR', ha', h7, mul_nonneg h7 (norm_nonneg h), mul_nonneg h7 (norm_nonneg e),
        mul_nonneg (norm_nonneg h) (by linarith : (0:ℝ) ≤ 2 + 2 * Cs)]
    calc ‖z‖ ≤ (1 / cL) * (‖Rvec‖ + ‖a‖) := hz_le
      _ ≤ (1 / cL) * (((1 + 7 / cR ^ 2) * (2 + 2 * Cs)) * (‖h‖ + ‖e‖)) := by gcongr
      _ = ((1 / cL) * ((2 + 2 * Cs) + (7 / cR ^ 2) * (2 + 2 * Cs))) * (‖h‖ + ‖e‖) := by ring
  have hs_le : ‖s‖ ≤ ‖h‖ + Cs * ‖e‖ := hs_bound
  have hw_le : ‖w‖ ≤ Cs * ‖e‖ := by
    have h := (hsymspin A w).2
    rw [← he] at h
    exact h
  have hsum_he : ‖h‖ + ‖e‖ ≤ 2 * ‖(H u)‖ := by
    have hh : ‖h‖ ≤ ‖(H u)‖ := by
      have := norm_fst_le (H u)
      simpa [h] using this
    have hee : ‖e‖ ≤ ‖(H u)‖ := by
      have := norm_snd_le (H u)
      simpa [e] using this
    linarith
  let CA : ℝ := Cs + 2 * (7 / cR ^ 2) + (Cs + 2 * Cs * (7 / cR ^ 2))
  let Cz : ℝ := (1 / cL) * ((2 + 2 * Cs) + (7 / cR ^ 2) * (2 + 2 * Cs))
  let K0 : ℝ := CA + Cz + (1 + Cs) + Cs + 1
  have hK0pos : 0 < K0 := by
    dsimp [K0, CA, Cz]
    have h1 : 0 ≤ Cs + 2 * (7 / cR ^ 2) := by positivity
    have h2 : 0 ≤ Cs + 2 * Cs * (7 / cR ^ 2) := by positivity
    have h3 : 0 ≤ (1 / cL) * ((2 + 2 * Cs) + (7 / cR ^ 2) * (2 + 2 * Cs)) := by positivity
    have h4 : 0 ≤ 1 + Cs := by linarith
    have h5 : 0 ≤ Cs := hCspos.le
    linarith
  have hBnn : 0 ≤ ‖h‖ + ‖e‖ := by positivity
  have hCAnn : 0 ≤ CA := by
    dsimp [CA]
    have h7 : 0 ≤ 7 / cR ^ 2 := by positivity
    have := hCspos.le
    positivity
  have hCznn : 0 ≤ Cz := by
    dsimp [Cz]
    have h7 : 0 ≤ 7 / cR ^ 2 := by positivity
    have := hCspos.le
    positivity
  have hu_bound : ‖u‖ ≤ K0 * (‖h‖ + ‖e‖) := by
    have hu : u = (A, z, s, w) := rfl
    rw [hu, Prod.norm_def]
    refine max_le ?_ (max_le ?_ (max_le ?_ ?_))
    · have h1 : ‖A‖ ≤ CA * (‖h‖ + ‖e‖) := hA_le
      have hCA : CA ≤ K0 := by dsimp [K0]; linarith [hCznn, hCspos.le]
      exact le_trans h1 (by gcongr)
    · have h1 : ‖z‖ ≤ Cz * (‖h‖ + ‖e‖) := hz_coeff
      have hCz : Cz ≤ K0 := by dsimp [K0]; linarith [hCAnn, hCspos.le]
      exact le_trans h1 (by gcongr)
    · have h1 : ‖s‖ ≤ (1 + Cs) * (‖h‖ + ‖e‖) := by
        have hh := norm_nonneg h
        have he := norm_nonneg e
        nlinarith [hs_le, hCspos.le]
      have hCs : (1 + Cs) ≤ K0 := by dsimp [K0]; linarith [hCAnn, hCznn, hCspos.le]
      exact le_trans h1 (by gcongr)
    · have h1 : ‖w‖ ≤ Cs * (‖h‖ + ‖e‖) := by
        have hh := norm_nonneg h
        have he := norm_nonneg e
        nlinarith [hw_le]
      have hCs : Cs ≤ K0 := by dsimp [K0]; linarith [hCAnn, hCznn, hCspos.le]
      exact le_trans h1 (by gcongr)
  calc (1 / (2 * K0)) * ‖u‖
      ≤ (1 / (2 * K0)) * (K0 * (‖h‖ + ‖e‖)) := by gcongr
    _ = (1 / 2) * (‖h‖ + ‖e‖) := by field_simp [hK0pos.ne']
    _ ≤ (1 / 2) * (2 * ‖(H u)‖) := by gcongr
    _ = ‖(H u)‖ := by ring

end Sphere.Proofs.M528Work.KKT
