import SphereWork.M528.M3P.Slice
import SphereWork.M528.M3P.Trans
import SphereWork.M528.M3P.Geometry7
import SphereWork.M528.M526.Assembly
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Controlled normal-slice chart linear data

We construct, for configurations `Z` near `optSeven`, a linear isomorphism
`A_Z : Vec 11 → Points 7` onto `normalSlice Z` with uniform norm bounds,
using the pointwise inner product `pInner` and the three-dimensional
rotational Gram operator.  This is the controlled chart needed for the
quantitative local inverse theorem.
-/

set_option maxHeartbeats 800000

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set

namespace Sphere.Proofs.M528Work.KKT

open Sphere Sphere.Tasks Sphere.Proofs.M528Work.M3P

/-! ## Pointwise inner product on `Points 7` -/

/-- Pointwise inner product on configurations. -/
def pInner (u v : Points 7) : ℝ := ∑ i : Fin 7, ⟪u i, v i⟫

lemma pInner_add_left (u v w : Points 7) : pInner (u + v) w = pInner u w + pInner v w := by
  simp [pInner, inner_add_left, Finset.sum_add_distrib]

lemma pInner_add_right (u v w : Points 7) : pInner u (v + w) = pInner u v + pInner u w := by
  simp [pInner, inner_add_right, Finset.sum_add_distrib]

lemma pInner_smul_left (c : ℝ) (u v : Points 7) : pInner (c • u) v = c * pInner u v := by
  simp [pInner, real_inner_smul_left, Finset.mul_sum]

lemma pInner_smul_right (c : ℝ) (u v : Points 7) : pInner u (c • v) = c * pInner u v := by
  simp [pInner, real_inner_smul_right, Finset.mul_sum]

lemma pInner_sub_left (u v w : Points 7) : pInner (u - v) w = pInner u w - pInner v w := by
  simp [pInner, inner_sub_left, Finset.sum_sub_distrib]

lemma pInner_sub_right (u v w : Points 7) : pInner u (v - w) = pInner u v - pInner u w := by
  simp [pInner, inner_sub_right, Finset.sum_sub_distrib]


lemma pInner_sum_left {ι : Type*} (s : Finset ι) (u : ι → Points 7) (v : Points 7) :
    pInner (∑ i ∈ s, u i) v = ∑ i ∈ s, pInner (u i) v := by
  simp only [pInner, Finset.sum_apply, sum_inner]
  rw [Finset.sum_comm]

lemma pInner_sum_right {ι : Type*} (s : Finset ι) (u : Points 7) (v : ι → Points 7) :
    pInner u (∑ i ∈ s, v i) = ∑ i ∈ s, pInner u (v i) := by
  simp only [pInner, Finset.sum_apply, inner_sum]
  rw [Finset.sum_comm]

lemma pInner_self_nonneg (u : Points 7) : 0 ≤ pInner u u := by
  unfold pInner
  exact Finset.sum_nonneg fun i _ => real_inner_self_nonneg

lemma pInner_self_eq_zero {u : Points 7} (h : pInner u u = 0) : u = 0 := by
  unfold pInner at h
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => real_inner_self_nonneg (x := u i))).mp h
  funext i
  exact inner_self_eq_zero.mp (hz i (Finset.mem_univ i))

lemma abs_pInner_le (u v : Points 7) : |pInner u v| ≤ 7 * ‖u‖ * ‖v‖ := by
  unfold pInner
  calc |∑ i : Fin 7, ⟪u i, v i⟫|
      ≤ ∑ i : Fin 7, |⟪u i, v i⟫| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 7, ‖u‖ * ‖v‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        calc |⟪u i, v i⟫| ≤ ‖u i‖ * ‖v i‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖u‖ * ‖v‖ := by
              gcongr <;> exact norm_le_pi_norm _ _
    _ = 7 * ‖u‖ * ‖v‖ := by
        simp [Finset.sum_const, Finset.card_univ, mul_assoc]

lemma norm_sq_le_pInner_self (u : Points 7) : ‖u‖ ^ 2 ≤ pInner u u := by
  have hpi : ‖u‖ ≤ Real.sqrt (pInner u u) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
    have hmem : ‖u i‖ ^ 2 ≤ pInner u u := by
      unfold pInner
      refine Finset.single_le_sum (f := fun j : Fin 7 => ‖u j‖ ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i) |>.trans ?_
      exact Finset.sum_le_sum fun j _ => (real_inner_self_eq_norm_sq (x := u j)).ge
    rw [← Real.sqrt_sq (norm_nonneg (u i))]
    exact Real.sqrt_le_sqrt hmem
  have := pow_le_pow_left₀ (norm_nonneg u) hpi 2
  simpa [Real.sq_sqrt (pInner_self_nonneg u)] using this

/-! ## Orthonormal basis of `E` -/

/-- The standard basis of `E`. -/
def e3 : Fin 3 → E := fun k => EuclideanSpace.single k (1 : ℝ)

lemma e3_inner (k l : Fin 3) : ⟪e3 k, e3 l⟫ = if k = l then (1 : ℝ) else 0 := by
  unfold e3
  rw [EuclideanSpace.inner_single_left]
  simp [eq_comm]

lemma e3_norm (k : Fin 3) : ‖e3 k‖ = 1 := by
  have h := e3_inner k k
  simpa using congrArg (fun t : ℝ => Real.sqrt t) h

lemma inner_e3 (k : Fin 3) (a : E) : ⟪e3 k, a⟫ = a.ofLp k := by
  unfold e3
  rw [EuclideanSpace.inner_single_left]
  simp

lemma inner_e3_right (k : Fin 3) (a : E) : ⟪a, e3 k⟫ = a.ofLp k := by
  unfold e3
  rw [EuclideanSpace.inner_single_right]
  simp

lemma decompE (a : E) : (∑ k : Fin 3, a.ofLp k • e3 k) = a := by
  apply PiLp.ext
  intro k
  simp [e3, Pi.single_apply, Finset.sum_ite_eq, Finset.mem_univ]

/-! ## Rotational Gram operator -/

/-- The Gram operator of the rotation map `a ↦ rot Z a` with respect to `pInner`. -/
def gramLin (Z : Points 7) : E →ₗ[ℝ] E where
  toFun a := ∑ k : Fin 3, pInner (rot Z a) (rot Z (e3 k)) • e3 k
  map_add' a b := by
    simp only [map_add, pInner_add_left, add_smul, Finset.sum_add_distrib]
  map_smul' c a := by
    simp only [map_smul, pInner_smul_left, RingHom.id_apply]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [smul_smul, mul_assoc]

/-- The Gram operator as a continuous linear map. -/
def gramOp (Z : Points 7) : E →L[ℝ] E := (gramLin Z).toContinuousLinearMap

lemma gramOp_apply (Z : Points 7) (a : E) :
    gramOp Z a = ∑ k : Fin 3, pInner (rot Z a) (rot Z (e3 k)) • e3 k := rfl

lemma gramOp_inner (Z : Points 7) (a b : E) :
    ⟪gramOp Z a, b⟫ = pInner (rot Z a) (rot Z b) := by
  have hb : b = ∑ k : Fin 3, b.ofLp k • e3 k := (decompE b).symm
  conv_rhs => rw [hb]
  simp only [map_sum, map_smul]
  rw [pInner_sum_right]
  simp only [pInner_smul_right]
  rw [gramOp_apply, sum_inner]
  simp only [real_inner_smul_left, inner_e3]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

lemma gramOp_injective {Z : Points 7} {cR : ℝ} (hcR : 0 < cR)
    (hlow : ∀ a : E, cR * ‖a‖ ≤ ‖rot Z a‖) :
    Function.Injective (gramOp Z) := by
  intro a b hab
  have hsub : gramOp Z (a - b) = 0 := by rw [map_sub, hab, sub_self]
  have hpos : ∀ u : E, cR ^ 2 * ‖u‖ ^ 2 ≤ ⟪gramOp Z u, u⟫ := by
    intro u
    rw [gramOp_inner]
    calc cR ^ 2 * ‖u‖ ^ 2 = (cR * ‖u‖) ^ 2 := by ring
      _ ≤ ‖rot Z u‖ ^ 2 := by
          have hnn : 0 ≤ cR * ‖u‖ := by positivity
          exact pow_le_pow_left₀ hnn (hlow u) 2
      _ ≤ pInner (rot Z u) (rot Z u) := norm_sq_le_pInner_self _
  have h1 := hpos (a - b)
  rw [hsub] at h1
  simp only [ContinuousLinearMap.zero_apply, inner_zero_left] at h1
  have h3 : cR ^ 2 * ‖a - b‖ ^ 2 ≤ 0 := h1
  have h4 : ‖a - b‖ = 0 := by
    have hnn : 0 ≤ ‖a - b‖ ^ 2 := sq_nonneg _
    have hcR2 : 0 < cR ^ 2 := sq_pos_of_pos hcR
    have hnn2 : 0 ≤ cR ^ 2 * ‖a - b‖ ^ 2 := mul_nonneg hcR2.le hnn
    have hzer : cR ^ 2 * ‖a - b‖ ^ 2 = 0 := le_antisymm h3 hnn2
    have hsq : ‖a - b‖ ^ 2 = 0 := (mul_eq_zero.mp hzer).resolve_left hcR2.ne'
    exact sq_eq_zero_iff.mp hsq
  exact sub_eq_zero.mp (norm_eq_zero.mp h4)

/-- The inverse of the rotational Gram operator. -/
def gramEquiv (Z : Points 7) {cR : ℝ} (hcR : 0 < cR)
    (hlow : ∀ a : E, cR * ‖a‖ ≤ ‖rot Z a‖) : E ≃L[ℝ] E := by
  have hinj := gramOp_injective hcR hlow
  have hfin : Module.finrank ℝ E = Module.finrank ℝ E := rfl
  have hsurj : Function.Surjective (gramOp Z) := by
    have h := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (gramOp Z).toLinearMap) hfin).mp hinj
    simpa using h
  let e0 : E ≃ₗ[ℝ] E := LinearEquiv.ofBijective (gramOp Z).toLinearMap ⟨hinj, hsurj⟩
  exact e0.toContinuousLinearEquiv

lemma gramEquiv_coe (Z : Points 7) {cR : ℝ} (hcR : 0 < cR)
    (hlow : ∀ a : E, cR * ‖a‖ ≤ ‖rot Z a‖) :
    (gramEquiv Z hcR hlow : E →L[ℝ] E) = gramOp Z := by
  ext a; rfl

lemma gramEquiv_apply (Z : Points 7) {cR : ℝ} (hcR : 0 < cR)
    (hlow : ∀ a : E, cR * ‖a‖ ≤ ‖rot Z a‖) (a : E) :
    gramEquiv Z hcR hlow a = gramOp Z a := by
  have := congrArg (fun L : E →L[ℝ] E => L a) (gramEquiv_coe Z hcR hlow)
  simpa using this

lemma gramEquiv_symm_bound (Z : Points 7) {cR : ℝ} (hcR : 0 < cR)
    (hlow : ∀ a : E, cR * ‖a‖ ≤ ‖rot Z a‖) (b : E) :
    ‖(gramEquiv Z hcR hlow).symm b‖ ≤ (1 / cR ^ 2) * ‖b‖ := by
  let a := (gramEquiv Z hcR hlow).symm b
  have ha : gramOp Z a = b := by
    have h := (gramEquiv Z hcR hlow).apply_symm_apply b
    rw [gramEquiv_apply] at h
    exact h
  have hpos : cR ^ 2 * ‖a‖ ^ 2 ≤ ⟪gramOp Z a, a⟫ := by
    rw [gramOp_inner]
    calc cR ^ 2 * ‖a‖ ^ 2 = (cR * ‖a‖) ^ 2 := by ring
      _ ≤ ‖rot Z a‖ ^ 2 := by
          have hnn : 0 ≤ cR * ‖a‖ := by positivity
          exact pow_le_pow_left₀ hnn (hlow a) 2
      _ ≤ pInner (rot Z a) (rot Z a) := norm_sq_le_pInner_self _
  have hcs : ⟪gramOp Z a, a⟫ ≤ ‖gramOp Z a‖ * ‖a‖ := by
    simpa using real_inner_le_norm (gramOp Z a) a
  rw [ha] at hcs
  have hle : cR ^ 2 * ‖a‖ ^ 2 ≤ ‖b‖ * ‖a‖ := by
    calc cR ^ 2 * ‖a‖ ^ 2 ≤ ⟪gramOp Z a, a⟫ := hpos
      _ ≤ ‖b‖ * ‖a‖ := by simpa [ha] using hcs
  by_cases ha0 : ‖a‖ = 0
  · simp only [a] at ha0 ⊢
    simp [ha0]
    positivity
  · have hapos : 0 < ‖a‖ := lt_of_le_of_ne (norm_nonneg a) (Ne.symm ha0)
    have h1 : cR ^ 2 * ‖a‖ ≤ ‖b‖ := by
      exact le_of_mul_le_mul_right (by nlinarith [hle]) hapos
    calc ‖a‖ ≤ (1 / cR ^ 2) * ‖b‖ := by
          rw [one_div, inv_mul_eq_div]
          rw [le_div_iff₀ (sq_pos_of_pos hcR)]
          nlinarith [h1]


/-! ## Radial projection, rotation correction and normal slice projection -/

/-- Remove the radial component at each point. -/
def PtanLin (Z : Points 7) : Points 7 →ₗ[ℝ] Points 7 where
  toFun t := fun i => t i - ⟪t i, Z i⟫ • Z i
  map_add' t s := by
    funext i
    simp only [Pi.add_apply, inner_add_left, add_smul, sub_add_sub_comm]
  map_smul' c t := by
    funext i
    change c • t i - ⟪c • t i, Z i⟫ • Z i = c • (t i - ⟪t i, Z i⟫ • Z i)
    rw [real_inner_smul_left, smul_sub, smul_smul]

/-- Radial projection as a continuous linear map. -/
def Ptan (Z : Points 7) : Points 7 →L[ℝ] Points 7 :=
  (PtanLin Z).toContinuousLinearMap

lemma Ptan_apply (Z t : Points 7) (i : Fin 7) :
    Ptan Z t i = t i - ⟪t i, Z i⟫ • Z i := rfl

lemma Ptan_apply_eq (Z t : Points 7) :
    Ptan Z t = fun i => t i - ⟪t i, Z i⟫ • Z i := rfl

lemma Ptan_tangent {Z : Points 7} (hZ : UnitPoints Z) (t : Points 7) :
    Tangent Z (Ptan Z t) := by
  intro i
  rw [Ptan_apply Z t i, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hZ i]
  have hcomm : ⟪Z i, t i⟫ = ⟪t i, Z i⟫ := real_inner_comm _ _
  rw [hcomm]
  ring

lemma Ptan_norm_le {Z : Points 7} (hZ : UnitPoints Z) (t : Points 7) :
    ‖Ptan Z t‖ ≤ 2 * ‖t‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [Ptan_apply Z t i]
  have h1 : ‖t i‖ ≤ ‖t‖ := norm_le_pi_norm t i
  have h2 : ‖⟪t i, Z i⟫ • Z i‖ = ‖⟪t i, Z i⟫‖ * ‖Z i‖ := norm_smul _ _
  have h3 : ‖⟪t i, Z i⟫‖ ≤ ‖t i‖ * ‖Z i‖ := by
    simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (t i) (Z i)
  have hZi : ‖Z i‖ = 1 := hZ i
  calc ‖t i - ⟪t i, Z i⟫ • Z i‖ ≤ ‖t i‖ + ‖⟪t i, Z i⟫ • Z i‖ := norm_sub_le _ _
    _ ≤ ‖t‖ + ‖t i‖ * ‖Z i‖ * ‖Z i‖ := by
        rw [h2]
        gcongr
    _ = ‖t‖ + ‖t i‖ := by rw [hZi]; ring
    _ ≤ 2 * ‖t‖ := by linarith

/-- The Riesz vector of `b ↦ pInner t (rot Z b)`. -/
def rhsLin (Z : Points 7) : Points 7 →ₗ[ℝ] E where
  toFun t := ∑ k : Fin 3, pInner t (rot Z (e3 k)) • e3 k
  map_add' t s := by
    simp only [pInner_add_left, add_smul, Finset.sum_add_distrib]
  map_smul' c t := by
    simp only [pInner_smul_left, RingHom.id_apply]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [smul_smul]

def rhsVec (Z t : Points 7) : E := rhsLin Z t

lemma rhsVec_apply (Z t : Points 7) :
    rhsVec Z t = ∑ k : Fin 3, pInner t (rot Z (e3 k)) • e3 k := rfl

lemma inner_rhsVec (Z t : Points 7) (b : E) :
    ⟪rhsVec Z t, b⟫ = pInner t (rot Z b) := by
  have hb : b = ∑ k : Fin 3, b.ofLp k • e3 k := (decompE b).symm
  conv_rhs => rw [hb]
  simp only [map_sum, map_smul]
  rw [pInner_sum_right]
  simp only [pInner_smul_right]
  rw [rhsVec_apply, sum_inner]
  simp only [real_inner_smul_left, inner_e3]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

lemma rhsVec_diff_bound {Z Z0 t : Points 7} (hZ : UnitPoints Z) (hZ0 : UnitPoints Z0)
    (ht : normalSlice Z0 t) :
    ‖rhsVec Z (Ptan Z t)‖ ≤ 42 * ‖Z - Z0‖ * ‖t‖ := by
  -- coefficients
  have hcoef : ∀ k : Fin 3,
      |pInner (Ptan Z t) (rot Z (e3 k)) - pInner t (rot Z0 (e3 k))| ≤
        14 * ‖Z - Z0‖ * ‖t‖ := by
    intro k
    have hsplit : pInner (Ptan Z t) (rot Z (e3 k)) - pInner t (rot Z0 (e3 k)) =
        pInner (Ptan Z t - t) (rot Z (e3 k)) +
          pInner t (rot Z (e3 k) - rot Z0 (e3 k)) := by
      rw [pInner_sub_left, pInner_sub_right]; ring
    rw [hsplit]
    have h1 : |pInner (Ptan Z t - t) (rot Z (e3 k))| ≤ 7 * ‖Ptan Z t - t‖ * ‖rot Z (e3 k)‖ :=
      abs_pInner_le _ _
    have h2 : |pInner t (rot Z (e3 k) - rot Z0 (e3 k))| ≤
        7 * ‖t‖ * ‖rot Z (e3 k) - rot Z0 (e3 k)‖ := abs_pInner_le _ _
    have hrot1 : ‖rot Z (e3 k)‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
      have := spin_norm_le (e3 k) (Z i)
      rw [e3_norm] at this
      have hZi : ‖Z i‖ = 1 := hZ i
      rw [hZi, mul_one] at this
      exact this
    have hrotdiff : ‖rot Z (e3 k) - rot Z0 (e3 k)‖ ≤ ‖Z - Z0‖ := by
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
      change ‖spin (e3 k) (Z i) - spin (e3 k) (Z0 i)‖ ≤ ‖Z - Z0‖
      rw [← map_sub]
      have h := spin_norm_le (e3 k) (Z i - Z0 i)
      rw [e3_norm, one_mul] at h
      have hle : ‖Z i - Z0 i‖ ≤ ‖Z - Z0‖ := by
        rw [← dist_eq_norm, ← dist_eq_norm]
        exact dist_le_pi_dist Z Z0 i
      exact h.trans hle
    have hPtan_diff : ‖Ptan Z t - t‖ ≤ ‖Z - Z0‖ * ‖t‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
      have hti : ⟪t i, Z0 i⟫ = 0 := by rw [real_inner_comm]; exact ht.1 i
      have heq : (Ptan Z t - t) i = -(⟪t i, Z i⟫ • Z i) := by
        simp only [Pi.sub_apply, Ptan_apply, sub_sub_cancel_left]
      rw [heq, norm_neg, norm_smul, Real.norm_eq_abs]
      have hinner : ⟪t i, Z i⟫ = ⟪t i, Z i - Z0 i⟫ := by
        rw [inner_sub_right, hti, sub_zero]
      rw [hinner]
      have hb : |⟪t i, Z i - Z0 i⟫| ≤ ‖t i‖ * ‖Z i - Z0 i‖ := abs_real_inner_le_norm _ _
      have hti_le : ‖t i‖ ≤ ‖t‖ := norm_le_pi_norm t i
      have hZi_le : ‖Z i - Z0 i‖ ≤ ‖Z - Z0‖ := by
        rw [← dist_eq_norm, ← dist_eq_norm]
        exact dist_le_pi_dist Z Z0 i
      calc |⟪t i, Z i - Z0 i⟫| * ‖Z i‖
          ≤ (‖t i‖ * ‖Z i - Z0 i‖) * ‖Z i‖ := by gcongr
        _ ≤ (‖t‖ * ‖Z - Z0‖) * 1 := by
            gcongr
            exact le_of_eq (hZ i)
        _ = ‖Z - Z0‖ * ‖t‖ := by ring
    have hrot0 : ‖rot Z0 (e3 k)‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
      have := spin_norm_le (e3 k) (Z0 i)
      rw [e3_norm] at this
      have hZi : ‖Z0 i‖ = 1 := hZ0 i
      rw [hZi, mul_one] at this
      exact this
    calc |pInner (Ptan Z t - t) (rot Z (e3 k)) + pInner t (rot Z (e3 k) - rot Z0 (e3 k))|
        ≤ |pInner (Ptan Z t - t) (rot Z (e3 k))| +
            |pInner t (rot Z (e3 k) - rot Z0 (e3 k))| := abs_add_le _ _
      _ ≤ 7 * ‖Ptan Z t - t‖ * ‖rot Z (e3 k)‖ +
            7 * ‖t‖ * ‖rot Z (e3 k) - rot Z0 (e3 k)‖ := add_le_add h1 h2
      _ ≤ 7 * (‖Z - Z0‖ * ‖t‖) * 1 + 7 * ‖t‖ * ‖Z - Z0‖ := by
          gcongr
      _ = 14 * ‖Z - Z0‖ * ‖t‖ := by ring
  -- sum of the three coordinates
  have hnorm : ‖rhsVec Z (Ptan Z t)‖ ≤ ∑ k : Fin 3, |pInner (Ptan Z t) (rot Z (e3 k))| := by
    rw [rhsVec_apply]
    refine (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum fun k _ => ?_
    rw [norm_smul, Real.norm_eq_abs, e3_norm, mul_one]
  have hcoord0 : ∀ k, pInner t (rot Z0 (e3 k)) = 0 := fun k =>
    ht.2 _ (rot_mem.mp ⟨e3 k, rfl⟩)
  have hsum : ‖rhsVec Z (Ptan Z t)‖ ≤ ∑ k : Fin 3,
      |pInner (Ptan Z t) (rot Z (e3 k)) - pInner t (rot Z0 (e3 k))| := by
    refine hnorm.trans ?_
    refine Finset.sum_le_sum fun k _ => ?_
    rw [hcoord0 k, sub_zero]
  calc ‖rhsVec Z (Ptan Z t)‖
      ≤ ∑ k : Fin 3, |pInner (Ptan Z t) (rot Z (e3 k)) - pInner t (rot Z0 (e3 k))| := hsum
    _ ≤ ∑ k : Fin 3, 14 * ‖Z - Z0‖ * ‖t‖ := Finset.sum_le_sum fun k _ => hcoef k
    _ = 42 * ‖Z - Z0‖ * ‖t‖ := by
        simp [Finset.sum_const, Finset.card_univ]
        ring

/-- Normal-slice projection along the rotational subspace. -/
def PVLin (Z : Points 7) {cR : ℝ} (hcR : 0 < cR)
    (hlow : ∀ a : E, cR * ‖a‖ ≤ ‖rot Z a‖) : Points 7 →ₗ[ℝ] Points 7 :=
  PtanLin Z - (rot Z).comp
    ((((gramEquiv Z hcR hlow).symm : E →L[ℝ] E).toLinearMap).comp
      ((rhsLin Z).comp (PtanLin Z)))

lemma PVLin_apply (Z : Points 7) {cR : ℝ} (hcR : 0 < cR)
    (hlow : ∀ a : E, cR * ‖a‖ ≤ ‖rot Z a‖) (t : Points 7) :
    PVLin Z hcR hlow t =
      Ptan Z t - rot Z ((gramEquiv Z hcR hlow).symm (rhsVec Z (Ptan Z t))) := rfl

lemma PVLin_normalSlice {Z : Points 7} (hZ : UnitPoints Z) {cR : ℝ} (hcR : 0 < cR)
    (hlow : ∀ a : E, cR * ‖a‖ ≤ ‖rot Z a‖) (t : Points 7) :
    normalSlice Z (PVLin Z hcR hlow t) := by
  have hPt := Ptan_tangent hZ t
  have hrot := tangent_rot Z ((gramEquiv Z hcR hlow).symm (rhsVec Z (Ptan Z t)))
  constructor
  · intro i
    rw [PVLin_apply, Pi.sub_apply, inner_sub_right, hPt i, hrot i, sub_zero]
  · intro w hw
    obtain ⟨b, rfl⟩ := rot_mem.mpr hw
    let a := (gramEquiv Z hcR hlow).symm (rhsVec Z (Ptan Z t))
    have hPV : PVLin Z hcR hlow t = Ptan Z t - rot Z a := rfl
    rw [hPV]
    change pInner (Ptan Z t - rot Z a) (rot Z b) = 0
    rw [pInner_sub_left]
    have h1 : pInner (Ptan Z t) (rot Z b) = pInner t (rot Z b) := by
      unfold pInner
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Ptan_apply Z t i, inner_sub_left, real_inner_smul_left, tangent_rot Z b i, mul_zero, sub_zero]
    rw [h1]
    have h2 : pInner (rot Z ((gramEquiv Z hcR hlow).symm (rhsVec Z (Ptan Z t)))) (rot Z b) =
        ⟪rhsVec Z (Ptan Z t), b⟫ := by
      have hg := gramOp_inner Z ((gramEquiv Z hcR hlow).symm (rhsVec Z (Ptan Z t))) b
      have hga : gramOp Z ((gramEquiv Z hcR hlow).symm (rhsVec Z (Ptan Z t))) =
          rhsVec Z (Ptan Z t) := by
        have := (gramEquiv Z hcR hlow).apply_symm_apply (rhsVec Z (Ptan Z t))
        rw [gramEquiv_apply] at this
        exact this
      rw [hga] at hg
      exact hg.symm
    rw [h2, inner_rhsVec]
    exact sub_eq_zero.mpr h1.symm

lemma PVLin_norm_le {Z : Points 7} (hZ : UnitPoints Z) {cR : ℝ} (hcR : 0 < cR)
    (hlow : ∀ a : E, cR * ‖a‖ ≤ ‖rot Z a‖) (t : Points 7) :
    ‖PVLin Z hcR hlow t‖ ≤ (2 + 42 / cR ^ 2) * ‖t‖ := by
  have hPt := Ptan_norm_le hZ t
  let a := (gramEquiv Z hcR hlow).symm (rhsVec Z (Ptan Z t))
  have ha : ‖a‖ ≤ (1 / cR ^ 2) * ‖rhsVec Z (Ptan Z t)‖ := gramEquiv_symm_bound Z hcR hlow _
  have hrhs : ‖rhsVec Z (Ptan Z t)‖ ≤ 21 * ‖Ptan Z t‖ := by
    -- same bound as above, without the comparison
    rw [rhsVec_apply]
    refine (norm_sum_le _ _).trans ?_
    have hrot : ∀ k, ‖rot Z (e3 k)‖ ≤ 1 := fun k => by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
      have := spin_norm_le (e3 k) (Z i)
      rw [e3_norm] at this
      rw [hZ i, mul_one] at this
      exact this
    calc ∑ k : Fin 3, ‖pInner (Ptan Z t) (rot Z (e3 k)) • e3 k‖
        ≤ ∑ k : Fin 3, 7 * ‖Ptan Z t‖ * 1 := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_smul, Real.norm_eq_abs, e3_norm, mul_one]
          have h := abs_pInner_le (Ptan Z t) (rot Z (e3 k))
          calc |pInner (Ptan Z t) (rot Z (e3 k))| ≤ 7 * ‖Ptan Z t‖ * ‖rot Z (e3 k)‖ := h
            _ ≤ 7 * ‖Ptan Z t‖ * 1 := by gcongr; exact hrot k
      _ = 3 * (7 * ‖Ptan Z t‖) := by simp [Finset.sum_const, Finset.card_univ]
      _ = 21 * ‖Ptan Z t‖ := by ring
  have hrot_norm : ‖rot Z a‖ ≤ ‖a‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg a)).mpr fun i => ?_
    have h := spin_norm_le a (Z i)
    rw [hZ i, mul_one] at h
    exact h
  have hnorm := norm_sub_le (Ptan Z t) (rot Z a)
  rw [PVLin_apply]
  have hna : ‖a‖ ≤ (1 / cR ^ 2) * (21 * ‖Ptan Z t‖) := ha.trans (mul_le_mul_of_nonneg_left hrhs (by positivity))
  have hna2 : ‖a‖ ≤ (42 / cR ^ 2) * ‖t‖ := by
    have h1 : (1 / cR ^ 2) * (21 * ‖Ptan Z t‖) ≤ (1 / cR ^ 2) * (21 * (2 * ‖t‖)) := by
      gcongr
    have h2 : (1 / cR ^ 2) * (21 * (2 * ‖t‖)) = (42 / cR ^ 2) * ‖t‖ := by field_simp; ring
    linarith
  calc ‖Ptan Z t - rot Z a‖ ≤ ‖Ptan Z t‖ + ‖rot Z a‖ := norm_sub_le _ _
    _ ≤ 2 * ‖t‖ + (42 / cR ^ 2) * ‖t‖ := by linarith [hrot_norm, hna2]
    _ = (2 + 42 / cR ^ 2) * ‖t‖ := by ring


/-! ## Uniform control for a family tending to `optSeven` -/

lemma optSeven_config : Configuration optSeven := by
  have h := Sphere.Proofs.M528Work.center_config (m := codeM) le_rfl
    (by linarith [Sphere.Proofs.M526Work.codeM_quarter])
  simpa [Sphere.Tasks.optSeven, Sphere.Proofs.M526Work.center_eq_gap_zero] using h

lemma optSeven_unit : UnitPoints optSeven := optSeven_config.2

lemma optSeven_fullRank : FullRank optSeven := by
  have h := M3P.fullRank_center (m := codeM) Sphere.Proofs.M526Work.codeM_pos (by linarith [Sphere.Proofs.M526Work.codeM_quarter])
  simpa [Sphere.Tasks.optSeven, Sphere.Proofs.M526Work.center_eq_gap_zero] using h

lemma rot_norm_le {Z : Points 7} (hZ : UnitPoints Z) (a : E) : ‖rot Z a‖ ≤ ‖a‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg a)).mpr fun i => ?_
  have h := spin_norm_le a (Z i)
  rw [hZ i, mul_one] at h
  exact h

/-- `rot` as a continuous linear map in the rotation vector. -/
def rotC (Z : Points 7) : E →L[ℝ] Points 7 := (rot Z).toContinuousLinearMap

lemma rotC_apply (Z : Points 7) (a : E) : rotC Z a = rot Z a := rfl

lemma rotC_norm_le {Z : Points 7} (hZ : UnitPoints Z) (a : E) : ‖rotC Z a‖ ≤ ‖a‖ :=
  rot_norm_le hZ a

lemma rotC_sub_norm (X Y : Points 7) (w : E) :
    ‖rotC X w - rotC Y w‖ ≤ ‖w‖ * ‖X - Y‖ := rot_sub_norm X Y w

lemma norm_tri_P (a b c : Points 7) : ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := by
  simpa [dist_eq_norm] using dist_triangle a b c

/-- Uniform rotational lower bound for a family tending to `optSeven`. -/
theorem exists_uniform_rotC_lower {Zf : ℝ → Points 7}
    (hcont : Tendsto Zf (𝓝[>] (0 : ℝ)) (𝓝 optSeven))
    (hgood : ∀ᶠ δ in 𝓝[>] (0 : ℝ), Configuration (Zf δ) ∧ FullRank (Zf δ)) :
    ∃ δr > 0, ∃ cR > 0, ∀ δ, 0 < δ → δ < δr → ∀ a : E,
      cR * ‖a‖ ≤ ‖rotC (Zf δ) a‖ := by
  have hgood' : ∃ δg > 0, ∀ δ, 0 < δ → δ < δg →
      Configuration (Zf δ) ∧ FullRank (Zf δ) := by
    rw [Filter.eventually_iff, Metric.mem_nhdsWithin_iff] at hgood
    obtain ⟨ε, hε, hsub⟩ := hgood
    refine ⟨ε, hε, fun δ hδ hδε => hsub ?_⟩
    rw [Set.mem_inter_iff]
    constructor
    · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ]; exact hδε
    · exact hδ
  obtain ⟨δg, hδgpos, hgoodδ⟩ := hgood'
  by_contra hcon
  push_neg at hcon
  have hbad : ∀ n : ℕ, ∃ δ : ℝ, 0 < δ ∧ δ < min (1 / ((n : ℝ) + 1)) δg ∧
      ∃ u : E, ‖u‖ = 1 ∧ ‖rotC (Zf δ) u‖ < 1 / ((n : ℝ) + 1) := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hminpos : 0 < min (1 / ((n : ℝ) + 1)) δg := lt_min hpos hδgpos
    obtain ⟨δ, hδpos, hδlt, a, ha⟩ := hcon (min (1 / ((n : ℝ) + 1)) δg) hminpos
      (1 / ((n : ℝ) + 1)) hpos
    have ha_ne : a ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at ha
      simp at ha
    refine ⟨δ, hδpos, hδlt, ‖a‖⁻¹ • a, ?_, ?_⟩
    · simp only [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha_ne)
    · rw [map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
      have h1 : ‖a‖⁻¹ * ‖rotC (Zf δ) a‖ <
          ‖a‖⁻¹ * ((1 / ((n : ℝ) + 1)) * ‖a‖) :=
        mul_lt_mul_of_pos_left ha (inv_pos.mpr (norm_pos_iff.mpr ha_ne))
      calc ‖a‖⁻¹ * ‖rotC (Zf δ) a‖
          < ‖a‖⁻¹ * ((1 / ((n : ℝ) + 1)) * ‖a‖) := h1
        _ = 1 / ((n : ℝ) + 1) := by
            field_simp [norm_ne_zero_iff.mpr ha_ne]
  choose δs hδpos hδlt us hus hrot using hbad
  have hmem : ∀ n, us n ∈ Metric.sphere (0 : E) (1 : ℝ) := by
    intro n
    rw [Metric.mem_sphere, dist_zero_right]
    exact hus n
  obtain ⟨u, hu_mem, φ, hφ, hulim⟩ :=
    (isCompact_sphere (0 : E) (1 : ℝ)).tendsto_subseq hmem
  have hu : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu_mem
  have hδlim0 : Tendsto (fun n => δs (φ n)) atTop (𝓝 (0 : ℝ)) := by
    have hcomp : Tendsto (fun n : ℕ => (1 : ℝ) / ((φ n : ℝ) + 1)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      exact h0.comp hφ.tendsto_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcomp
      (fun n => le_of_lt (hδpos (φ n))) ?_
    intro n
    exact (hδlt (φ n)).le.trans (min_le_left _ _)
  have hδlim_sub : Tendsto (fun n => δs (φ n)) atTop (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨hδlim0, Eventually.of_forall fun n => hδpos (φ n)⟩
  have hZlim : Tendsto (fun n => Zf (δs (φ n))) atTop (𝓝 optSeven) :=
    hcont.comp hδlim_sub
  have hZn_cfg : ∀ n, Configuration (Zf (δs (φ n))) := fun n =>
    (hgoodδ (δs (φ n)) (hδpos (φ n))
      (lt_of_lt_of_le (hδlt (φ n)) (min_le_right _ _))).1
  have hrot_lim : Tendsto (fun n => rotC (Zf (δs (φ n))) (us (φ n))) atTop
      (𝓝 (rotC optSeven u)) := by
    have hnorm_lim : Tendsto
        (fun n => ‖us (φ n) - u‖ + ‖u‖ * ‖Zf (δs (φ n)) - optSeven‖)
        atTop (𝓝 0) := by
      have hulim' : Tendsto (fun n => ‖us (φ n) - u‖) atTop (𝓝 0) := by
        have hul : Tendsto (fun n => us (φ n)) atTop (𝓝 u) := by
          simpa only [Function.comp_def] using hulim
        have h := (hul.sub (tendsto_const_nhds (x := u))).norm
        simpa only [sub_self, norm_zero] using h
      have hZlim' : Tendsto (fun n => ‖u‖ * ‖Zf (δs (φ n)) - optSeven‖) atTop (𝓝 0) := by
        have hsub : Tendsto (fun n => Zf (δs (φ n)) - optSeven) atTop (𝓝 0) := by
          simpa [sub_self] using hZlim.sub (tendsto_const_nhds (x := optSeven))
        have hnorm : Tendsto (fun n => ‖Zf (δs (φ n)) - optSeven‖) atTop (𝓝 0) := by
          simpa using hsub.norm
        simpa using hnorm.const_mul ‖u‖
      simpa using hulim'.add hZlim'
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hnorm_lim
    calc ‖rotC (Zf (δs (φ n))) (us (φ n)) - rotC optSeven u‖
        ≤ ‖rotC (Zf (δs (φ n))) (us (φ n)) - rotC (Zf (δs (φ n))) u‖ +
          ‖rotC (Zf (δs (φ n))) u - rotC optSeven u‖ := norm_tri_P _ _ _
      _ ≤ ‖us (φ n) - u‖ + ‖u‖ * ‖Zf (δs (φ n)) - optSeven‖ := by
          refine add_le_add ?_ (rotC_sub_norm (Zf (δs (φ n))) optSeven u)
          rw [← map_sub]
          exact rotC_norm_le (hZn_cfg n).2 (us (φ n) - u)
  have hrot_zero : Tendsto (fun n => rotC (Zf (δs (φ n))) (us (φ n))) atTop (𝓝 0) := by
    have hcomp : Tendsto (fun n : ℕ => (1 : ℝ) / ((φ n : ℝ) + 1)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      exact h0.comp hφ.tendsto_atTop
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hcomp
    exact (hrot (φ n)).le
  have hrot_eq : rotC optSeven u = 0 := tendsto_nhds_unique hrot_lim hrot_zero
  have hu0 : u = 0 := rot_inj optSeven_fullRank (by
    have h : rot optSeven u = 0 := by simpa [rotC_apply] using hrot_eq
    simpa using h)
  rw [hu0, norm_zero] at hu
  norm_num at hu

/-- Version with `rot` (as a linear map). -/
theorem exists_uniform_rot_lower {Zf : ℝ → Points 7}
    (hcont : Tendsto Zf (𝓝[>] (0 : ℝ)) (𝓝 optSeven))
    (hgood : ∀ᶠ δ in 𝓝[>] (0 : ℝ), Configuration (Zf δ) ∧ FullRank (Zf δ)) :
    ∃ δr > 0, ∃ cR > 0, ∀ δ, 0 < δ → δ < δr → ∀ a : E,
      cR * ‖a‖ ≤ ‖rot (Zf δ) a‖ := by
  obtain ⟨δr, hδr, cR, hcR, h⟩ := exists_uniform_rotC_lower hcont hgood
  refine ⟨δr, hδr, cR, hcR, fun δ hδ hδlt a => ?_⟩
  rw [← rotC_apply]
  exact h δ hδ hδlt a


/-- Turn eventual statements at `0⁺` into an explicit threshold. -/
lemma eventually_nhdsGT_iff_exists {P : ℝ → Prop} :
    (∀ᶠ δ in 𝓝[>] (0 : ℝ), P δ) ↔ ∃ δ0, 0 < δ0 ∧ ∀ δ, 0 < δ → δ < δ0 → P δ := by
  rw [Filter.eventually_iff, Metric.mem_nhdsWithin_iff]
  constructor
  · rintro ⟨ε, hε, hsub⟩
    refine ⟨ε, hε, fun δ hδ hδε => hsub ?_⟩
    rw [Set.mem_inter_iff]
    refine ⟨?_, hδ⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ]
    exact hδε
  · rintro ⟨δ0, hδ0, h⟩
    refine ⟨δ0, hδ0, fun y hy => h y ?_ ?_⟩
    · rw [Set.mem_inter_iff] at hy; exact hy.2
    · have hyb := hy.1
      rw [Set.mem_inter_iff] at hy
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hy.2] at hyb
      exact hyb

/-- Comparing `Ptan Z t` with a tangent vector `t` at another configuration. -/
lemma Ptan_sub_self_norm_le {Z Z0 : Points 7} (hZ : UnitPoints Z) (hZ0 : UnitPoints Z0)
    {t : Points 7} (ht : normalSlice Z0 t) :
    ‖Ptan Z t - t‖ ≤ ‖Z - Z0‖ * ‖t‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  have hti : ⟪t i, Z0 i⟫ = 0 := by rw [real_inner_comm]; exact ht.1 i
  have heq : (Ptan Z t - t) i = -(⟪t i, Z i⟫ • Z i) := by
    simp only [Pi.sub_apply, Ptan_apply, sub_sub_cancel_left]
  rw [heq, norm_neg, norm_smul, Real.norm_eq_abs]
  have hinner : ⟪t i, Z i⟫ = ⟪t i, Z i - Z0 i⟫ := by
    rw [inner_sub_right, hti, sub_zero]
  rw [hinner]
  have hb : |⟪t i, Z i - Z0 i⟫| ≤ ‖t i‖ * ‖Z i - Z0 i‖ := abs_real_inner_le_norm _ _
  have hti_le : ‖t i‖ ≤ ‖t‖ := norm_le_pi_norm t i
  have hZi_le : ‖Z i - Z0 i‖ ≤ ‖Z - Z0‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact dist_le_pi_dist Z Z0 i
  have hZle : ‖Z i‖ ≤ 1 := le_of_eq (hZ i)
  calc |⟪t i, Z i - Z0 i⟫| * ‖Z i‖
      ≤ (‖t i‖ * ‖Z i - Z0 i‖) * ‖Z i‖ := by gcongr
    _ ≤ (‖t‖ * ‖Z - Z0‖) * 1 := by gcongr
    _ = ‖Z - Z0‖ * ‖t‖ := by ring

/-- `PVLin Z t` stays close to `t` when `t` is tangent to the reference
`normalSlice optSeven`. -/
lemma PVLin_close {Z : Points 7} (hZ : UnitPoints Z) {cR : ℝ} (hcR : 0 < cR)
    (hlow : ∀ a : E, cR * ‖a‖ ≤ ‖rot Z a‖) {t : Points 7}
    (ht : normalSlice optSeven t) :
    ‖PVLin Z hcR hlow t - t‖ ≤ (1 + 42 / cR ^ 2) * ‖Z - optSeven‖ * ‖t‖ := by
  let a := (gramEquiv Z hcR hlow).symm (rhsVec Z (Ptan Z t))
  have hPV : PVLin Z hcR hlow t = Ptan Z t - rot Z a := rfl
  rw [hPV]
  have htri : ‖(Ptan Z t - rot Z a) - t‖ ≤ ‖Ptan Z t - t‖ + ‖rot Z a‖ := by
    have h := norm_tri_P (Ptan Z t) t (rot Z a)
    -- norm_tri_P gives ‖Ptan - rot a‖? no; use direct rewrite
    have heq : (Ptan Z t - rot Z a) - t = (Ptan Z t - t) - rot Z a := by abel
    rw [heq]
    exact norm_sub_le (a := Ptan Z t - t) (b := rot Z a)
  have h1 : ‖Ptan Z t - t‖ ≤ ‖Z - optSeven‖ * ‖t‖ :=
    Ptan_sub_self_norm_le hZ optSeven_unit ht
  have h2 : ‖rot Z a‖ ≤ ‖a‖ := rot_norm_le hZ a
  have h3 : ‖a‖ ≤ (1 / cR ^ 2) * (42 * ‖Z - optSeven‖ * ‖t‖) := by
    have hb := gramEquiv_symm_bound Z hcR hlow (rhsVec Z (Ptan Z t))
    have hr := rhsVec_diff_bound hZ optSeven_unit ht
    calc ‖a‖ ≤ (1 / cR ^ 2) * ‖rhsVec Z (Ptan Z t)‖ := hb
      _ ≤ (1 / cR ^ 2) * (42 * ‖Z - optSeven‖ * ‖t‖) := by gcongr
  have h4 : (1 / cR ^ 2) * (42 * ‖Z - optSeven‖ * ‖t‖) =
      (42 / cR ^ 2) * ‖Z - optSeven‖ * ‖t‖ := by ring
  calc ‖(Ptan Z t - rot Z a) - t‖
      ≤ ‖Ptan Z t - t‖ + ‖rot Z a‖ := htri
    _ ≤ ‖Z - optSeven‖ * ‖t‖ + (42 / cR ^ 2) * ‖Z - optSeven‖ * ‖t‖ := by
        rw [← h4]; linarith
    _ = (1 + 42 / cR ^ 2) * ‖Z - optSeven‖ * ‖t‖ := by ring

lemma injective_of_close {L0 L : Vec 11 →ₗ[ℝ] Points 7} {cL0 c : ℝ}
    (hcL0 : 0 < cL0) (hsmall : c < cL0)
    (hL0 : ∀ x : Vec 11, cL0 * ‖x‖ ≤ ‖L0 x‖)
    (hclose : ∀ x : Vec 11, ‖L x - L0 x‖ ≤ c * ‖x‖) :
    Function.Injective L := by
  intro x y hxy
  have h := hclose (x - y)
  have hLsub : L (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  rw [hLsub, zero_sub, norm_neg] at h
  have hl := hL0 (x - y)
  have h1 : cL0 * ‖x - y‖ ≤ c * ‖x - y‖ := by linarith
  have hnn : 0 ≤ ‖x - y‖ := norm_nonneg _
  have hnonzero : ‖x - y‖ = 0 := by nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp hnonzero)

/-- Existence of a controlled linear parametrization of the normal slice for a
family of configurations tending to `optSeven`. -/
theorem exists_good_chart_linear {Zf : ℝ → Points 7}
    (hcont : Tendsto Zf (𝓝[>] (0 : ℝ)) (𝓝 optSeven))
    (hgood : ∀ᶠ δ in 𝓝[>] (0 : ℝ), Configuration (Zf δ) ∧ FullRank (Zf δ)) :
    ∃ δ0 > 0, ∃ cL > 0, ∃ CL > 0, ∀ δ, 0 < δ → δ < δ0 →
      ∃ L : Vec 11 →ₗ[ℝ] Points 7, Function.Injective L ∧
        Set.range L = {v | normalSlice (Zf δ) v} ∧
        (∀ x : Vec 11, cL * ‖x‖ ≤ ‖L x‖) ∧
        (∀ x : Vec 11, ‖L x‖ ≤ CL * ‖x‖) := by
  obtain ⟨δr, hδr, cR, hcR, hrot⟩ := exists_uniform_rotC_lower hcont hgood
  obtain ⟨δg, hδg, hgoodδ⟩ := eventually_nhdsGT_iff_exists.mp hgood
  obtain ⟨L0, hL0inj, hL0range⟩ := M3P.shape_coordinates (n := 7)
    optSeven_config optSeven_fullRank
  obtain ⟨K0, hK0pos, hK0⟩ := L0.exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr hL0inj)
  let cL0 : ℝ := 1 / (K0 : ℝ)
  have hcL0pos : 0 < cL0 := by dsimp [cL0]; exact one_div_pos.mpr (by exact_mod_cast hK0pos)
  have hL0_low : ∀ x : Vec 11, cL0 * ‖x‖ ≤ ‖L0 x‖ := by
    intro x
    have h := hK0.le_mul_norm (map_zero L0) x
    have hK : 0 < (K0 : ℝ) := by exact_mod_cast hK0pos
    dsimp [cL0]
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hK]
    simpa [mul_comm] using h
  let CL0 : ℝ := ‖L0.toContinuousLinearMap‖ + 1
  have hCL0pos : 0 < CL0 := by dsimp [CL0]; have := norm_nonneg L0.toContinuousLinearMap; linarith
  have hL0_up : ∀ x : Vec 11, ‖L0 x‖ ≤ CL0 * ‖x‖ := by
    intro x
    have h := ContinuousLinearMap.le_opNorm L0.toContinuousLinearMap x
    have hnn := norm_nonneg x
    have h2 : ‖L0.toContinuousLinearMap‖ * ‖x‖ ≤ CL0 * ‖x‖ := by
      dsimp [CL0]; nlinarith
    exact h.trans h2
  let Cdiff : ℝ := 1 + 42 / cR ^ 2
  have hCdiffpos : 0 < Cdiff := by dsimp [Cdiff]; positivity
  let eps : ℝ := cL0 / (2 * (Cdiff + 1) * (CL0 + 1))
  have hepspos : 0 < eps := by dsimp [eps]; positivity
  have hconv : ∃ δc > 0, ∀ δ, 0 < δ → δ < δc → ‖Zf δ - optSeven‖ < eps := by
    have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖Zf δ - optSeven‖ < eps := by
      have hb := Metric.ball_mem_nhds optSeven hepspos
      have h := hcont.eventually hb
      simpa [Metric.mem_ball, dist_eq_norm] using h
    exact eventually_nhdsGT_iff_exists.mp hev
  obtain ⟨δc, hδcpos, hconvδ⟩ := hconv
  let δ0 : ℝ := min (min δr δg) δc
  have hδ0pos : 0 < δ0 := by dsimp [δ0]; exact lt_min (lt_min hδr hδg) hδcpos
  refine ⟨δ0, hδ0pos, cL0 / 2, by positivity, CL0 + cL0 / 2, by positivity, ?_⟩
  intro δ hδpos hδlt
  have hδr' : δ < δr := lt_of_lt_of_le hδlt ((min_le_left _ _).trans (min_le_left _ _))
  have hδg' : δ < δg := lt_of_lt_of_le hδlt ((min_le_left _ _).trans (min_le_right _ _))
  have hδc' : δ < δc := lt_of_lt_of_le hδlt (min_le_right _ _)
  have hgoodδ' := hgoodδ δ hδpos hδg'
  have hZunit : UnitPoints (Zf δ) := hgoodδ'.1.2
  have hZfull : FullRank (Zf δ) := hgoodδ'.2
  have hlow : ∀ a : E, cR * ‖a‖ ≤ ‖rot (Zf δ) a‖ := hrot δ hδpos hδr'
  let L : Vec 11 →ₗ[ℝ] Points 7 :=
    (PVLin (Zf δ) hcR hlow) ∘ₗ L0
  have hL_apply : ∀ x : Vec 11, L x = PVLin (Zf δ) hcR hlow (L0 x) := fun x => rfl
  have hclose : ∀ x : Vec 11, ‖L x - L0 x‖ ≤ (cL0 / 2) * ‖x‖ := by
    intro x
    have hmem : normalSlice optSeven (L0 x) := by
      have h : L0 x ∈ Set.range L0 := ⟨x, rfl⟩
      rw [hL0range] at h
      exact h
    have hc := PVLin_close hZunit hcR hlow hmem
    have hd := hconvδ δ hδpos hδc'
    have hle1 : ‖L x - L0 x‖ ≤ Cdiff * ‖Zf δ - optSeven‖ * ‖L0 x‖ := by
      rw [hL_apply]; exact hc
    have hxup := hL0_up x
    have hnonneg : 0 ≤ Cdiff := hCdiffpos.le
    have h1 : Cdiff * ‖Zf δ - optSeven‖ * ‖L0 x‖ ≤
        Cdiff * eps * (CL0 * ‖x‖) := by
      have hd_le : ‖Zf δ - optSeven‖ ≤ eps := le_of_lt hd
      have := mul_le_mul hd_le hxup (norm_nonneg (L0 x)) hepspos.le
      nlinarith [mul_nonneg hnonneg (norm_nonneg x)]
    have h2 : Cdiff * eps * (CL0 * ‖x‖) ≤ (cL0 / 2) * ‖x‖ := by
      have hcoef : Cdiff * eps * CL0 ≤ cL0 / 2 := by
        have hden : 0 < 2 * (Cdiff + 1) * (CL0 + 1) := by positivity
        have hle : Cdiff * CL0 / (2 * (Cdiff + 1) * (CL0 + 1)) ≤ 1 / 2 := by
          rw [div_le_iff₀ hden]
          nlinarith [hCdiffpos, hCL0pos]
        have heq : Cdiff * eps * CL0 =
            cL0 * (Cdiff * CL0 / (2 * (Cdiff + 1) * (CL0 + 1))) := by
          dsimp [eps]
          field_simp [hCdiffpos.ne', hCL0pos.ne', hcL0pos.ne']
        rw [heq]
        calc cL0 * (Cdiff * CL0 / (2 * (Cdiff + 1) * (CL0 + 1)))
            ≤ cL0 * (1 / 2) := by gcongr
          _ = cL0 / 2 := by ring
      have := mul_le_mul_of_nonneg_right hcoef (norm_nonneg x)
      linarith
    linarith
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  · exact injective_of_close (c := cL0 / 2) hcL0pos (by linarith) hL0_low
      (fun x => hclose x)
  · ext v
    constructor
    · rintro ⟨x, rfl⟩
      exact PVLin_normalSlice hZunit hcR hlow (L0 x)
    · intro hv
      have hle : LinearMap.range L ≤ M3P.normal (Zf δ) := by
        rintro v ⟨x, rfl⟩
        rw [M3P.normal_iff]
        exact PVLin_normalSlice hZunit hcR hlow (L0 x)
      have hdim : Module.finrank ℝ (LinearMap.range L) = 11 := by
        rw [LinearMap.finrank_range_of_inj]
        · simp [Vec]
        · exact injective_of_close (c := cL0 / 2) hcL0pos (by linarith) hL0_low
            (fun x => hclose x)
      have hnormal_dim : Module.finrank ℝ (M3P.normal (Zf δ)) = 11 := by
        have h := M3P.normal_dim (n := 7) hgoodδ'.1 hZfull
        omega
      have heq : LinearMap.range L = M3P.normal (Zf δ) :=
        Submodule.eq_of_le_of_finrank_eq hle (by rw [hdim, hnormal_dim])
      have hvnorm : v ∈ M3P.normal (Zf δ) := M3P.normal_iff.mpr hv
      rw [← heq] at hvnorm
      exact hvnorm
  · intro x
    have hl := hL0_low x
    have hc := hclose x
    have hrev : ‖L0 x‖ - ‖L x‖ ≤ ‖L0 x - L x‖ := norm_sub_norm_le (L0 x) (L x)
    have hsym : ‖L0 x - L x‖ = ‖L x - L0 x‖ := norm_sub_rev _ _
    linarith
  · intro x
    have hu := hL0_up x
    have hc := hclose x
    have htri : ‖L x‖ ≤ ‖L x - L0 x‖ + ‖L0 x‖ := by
      calc ‖L x‖ = ‖(L x - L0 x) + L0 x‖ := by rw [sub_add_cancel]
        _ ≤ ‖L x - L0 x‖ + ‖L0 x‖ := norm_add_le _ _
    have := mul_le_mul_of_nonneg_right (show (0:ℝ) ≤ cL0 / 2 by positivity) (norm_nonneg x)
    linarith

end Sphere.Proofs.M528Work.KKT
