-- Adapted by inertia42 from rofmulc18k, #875, CC BY-NC 4.0.
-- Source at c252f461427af084ff1fab56f4d4961810c2d68f
-- formal/SphereWork/M342/Canon/PhaseGeomPhase.lean
-- Far-domain version with independent modules and declarations. See LICENSE and NOTICE.md.
import SphereTasks.Part3
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# M341 phase geometry: adapted horizontal coordinates

For a nonzero centre `c` and flat vectors `w0,w1,w2 ∈ c⊥` with `x = ‖w0‖² > 0`
and `R11 - R01²/R00 > 0`, we construct an orthonormal pair `e1,e2` of `c⊥`
such that the coordinate formulas of `Basis.init` in `cover.cpp` hold.
-/

noncomputable section
open scoped RealInnerProductSpace BigOperators

namespace Sphere.Work.M341.Far.PhaseGeom
open Sphere Sphere.Tasks

/-- Cross product on `E = EuclideanSpace ℝ (Fin 3)`. -/
def crossE (u v : E) : E :=
  WithLp.toLp 2 (crossProduct (WithLp.ofLp u) (WithLp.ofLp v))

lemma inner_crossE_left (u v : E) : ⟪u, crossE u v⟫ = 0 := by
  rw [PiLp.inner_apply]
  simp [crossE, crossProduct, Fin.sum_univ_three]
  ring

lemma inner_crossE_right (u v : E) : ⟪v, crossE u v⟫ = 0 := by
  rw [PiLp.inner_apply]
  simp [crossE, crossProduct, Fin.sum_univ_three]
  ring

lemma norm_crossE_sq (u v : E) :
    ‖crossE u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply]
  simp [crossE, crossProduct, Fin.sum_univ_three]
  ring

/-- Expansion of any vector in an orthonormal triple spanning `E`. -/
lemma eq_sum_of_orthonormal_span {v : Fin 3 → E} (hv : Orthonormal ℝ v)
    (hspan : Submodule.span ℝ (Set.range v) = ⊤) (w : E) :
    w = ∑ i : Fin 3, ⟪v i, w⟫ • v i := by
  have hw : w ∈ Submodule.span ℝ (Set.range v) := by rw [hspan]; trivial
  rw [Submodule.mem_span_range_iff_exists_fun] at hw
  obtain ⟨a, ha⟩ := hw
  have hinner : ∀ i : Fin 3, ⟪v i, ∑ j : Fin 3, a j • v j⟫ = a i := by
    intro i
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [inner_smul_right, real_inner_self_eq_norm_sq, hv.1 i]
      norm_num
    · intro j _ hji
      rw [inner_smul_right, hv.2 hji.symm]
      simp
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [← ha]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  exact (hinner i).symm

/-- Inner product of two vectors expanded in an orthonormal pair. -/
lemma inner_eq_coords (e1 e2 u v : E)
    (hu : u = ⟪u, e1⟫ • e1 + ⟪u, e2⟫ • e2)
    (hv : v = ⟪v, e1⟫ • e1 + ⟪v, e2⟫ • e2)
    (he1 : ‖e1‖ = 1) (he2 : ‖e2‖ = 1) (h12 : ⟪e1, e2⟫ = 0) :
    ⟪u, v⟫ = ⟪u, e1⟫ * ⟪v, e1⟫ + ⟪u, e2⟫ * ⟪v, e2⟫ := by
  have h21 : ⟪e2, e1⟫ = 0 := by rw [real_inner_comm, h12]
  rw [hv, hu]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    conj_trivial, real_inner_self_eq_norm_sq, he1, he2, h12, h21]
  ring

/-- Adapted orthonormal coordinates for three flat vectors in `c⊥`. -/
theorem adapted_coords_exists (c w0 w1 w2 : E)
    (hc : ‖c‖ ^ 2 ≠ 0)
    (hw0 : ⟪c, w0⟫ = 0) (hw1 : ⟪c, w1⟫ = 0) (hw2 : ⟪c, w2⟫ = 0)
    (hx : 0 < ‖w0‖ ^ 2)
    (hy : 0 < ‖w1‖ ^ 2 - ⟪w0, w1⟫ ^ 2 / ‖w0‖ ^ 2) :
    ∃ (e1 e2 : E), ‖e1‖ = 1 ∧ ‖e2‖ = 1 ∧ ⟪e1, e2⟫ = 0 ∧
      ⟪c, e1⟫ = 0 ∧ ⟪c, e2⟫ = 0 ∧
      (∀ w : E, ⟪c, w⟫ = 0 → w = ⟪w, e1⟫ • e1 + ⟪w, e2⟫ • e2) ∧
      ⟪w0, e1⟫ = Real.sqrt (‖w0‖ ^ 2) ∧
      ⟪w0, e2⟫ = 0 ∧
      ⟪w1, e1⟫ = ⟪w0, w1⟫ / Real.sqrt (‖w0‖ ^ 2) ∧
      ⟪w1, e2⟫ = Real.sqrt (‖w1‖ ^ 2 - ⟪w0, w1⟫ ^ 2 / ‖w0‖ ^ 2) ∧
      ⟪w2, e1⟫ = ⟪w0, w2⟫ / Real.sqrt (‖w0‖ ^ 2) ∧
      ⟪w1, e2⟫ ≠ 0 ∧
      ⟪w2, e2⟫ = (⟪w1, w2⟫ - ⟪w1, e1⟫ * ⟪w2, e1⟫) / ⟪w1, e2⟫ := by
  have hcne : c ≠ 0 := by intro h; rw [h] at hc; simp at hc
  have hw0ne : w0 ≠ 0 := by intro h; rw [h] at hx; simp at hx
  have hw0pos : 0 < ‖w0‖ := norm_pos_iff.mpr hw0ne
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hcne
  -- raw cross product vector
  let v : E := crossE c w0
  have hv_inner_c : ⟪c, v⟫ = 0 := inner_crossE_left c w0
  have hv_inner_w0 : ⟪w0, v⟫ = 0 := inner_crossE_right c w0
  have hvnorm_sq : ‖v‖ ^ 2 = ‖c‖ ^ 2 * ‖w0‖ ^ 2 := by
    dsimp only [v]
    rw [norm_crossE_sq, hw0]
    norm_num
  have hvpos : 0 < ‖v‖ ^ 2 := by
    rw [hvnorm_sq]
    positivity
  have hvne : v ≠ 0 := by intro h; rw [h] at hvpos; simp at hvpos
  have hvnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hvne
  -- candidate orthonormal pair
  let e1₀ : E := (‖w0‖⁻¹) • w0
  let e2₀ : E := (‖v‖⁻¹) • v
  have he1₀_norm : ‖e1₀‖ = 1 := by
    dsimp only [e1₀]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw0pos)]
    field_simp [hw0pos.ne']
  have he2₀_norm : ‖e2₀‖ = 1 := by
    dsimp only [e2₀]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvnorm_pos)]
    field_simp [hvnorm_pos.ne']
  have he12₀ : ⟪e1₀, e2₀⟫ = 0 := by
    dsimp only [e1₀, e2₀]
    simp only [inner_smul_left, inner_smul_right, conj_trivial]
    rw [show ⟪w0, v⟫ = 0 from hv_inner_w0]
    ring
  have hc_e1₀ : ⟪c, e1₀⟫ = 0 := by
    dsimp only [e1₀]; simp only [inner_smul_right, hw0, mul_zero]
  have hc_e2₀ : ⟪c, e2₀⟫ = 0 := by
    dsimp only [e2₀]; simp only [inner_smul_right, hv_inner_c, mul_zero]
  have hw0_e1₀ : ⟪w0, e1₀⟫ = ‖w0‖ := by
    dsimp only [e1₀]; simp only [inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hw0pos.ne']
  have hw0_e2₀ : ⟪w0, e2₀⟫ = 0 := by
    dsimp only [e2₀]; simp only [inner_smul_right, hv_inner_w0, mul_zero]
  -- third unit vector along c
  let c₀ : E := (‖c‖⁻¹) • c
  have hc0_norm : ‖c₀‖ = 1 := by
    dsimp only [c₀]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hcpos)]
    field_simp [hcpos.ne']
  have hc0_e1 : ⟪c₀, e1₀⟫ = 0 := by
    dsimp only [c₀]; simp only [inner_smul_left, conj_trivial, hc_e1₀, mul_zero]
  have hc0_e2 : ⟪c₀, e2₀⟫ = 0 := by
    dsimp only [c₀]; simp only [inner_smul_left, conj_trivial, hc_e2₀, mul_zero]
  -- orthonormal triple
  let tri : Fin 3 → E := ![e1₀, e2₀, c₀]
  have htri : Orthonormal ℝ tri := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [tri, he1₀_norm, he2₀_norm, hc0_norm,
      he12₀, hc0_e1, hc0_e2, real_inner_comm]
  have hspan : Submodule.span ℝ (Set.range tri) = ⊤ := by
    apply htri.linearIndependent.span_eq_top_of_card_eq_finrank
    rw [finrank_euclideanSpace_fin]
    simp
  -- expansion in the triple, and drop the c-component for vectors in c⊥
  have hexpand (w : E) (hw : ⟪c, w⟫ = 0) :
      w = ⟪w, e1₀⟫ • e1₀ + ⟪w, e2₀⟫ • e2₀ := by
    have h := eq_sum_of_orthonormal_span htri hspan w
    have hsum : (∑ i : Fin 3, ⟪tri i, w⟫ • tri i)
        = ⟪e1₀, w⟫ • e1₀ + ⟪e2₀, w⟫ • e2₀ + ⟪c₀, w⟫ • c₀ := by
      simp [tri, Fin.sum_univ_three]
    rw [hsum] at h
    have hcw : ⟪c₀, w⟫ = 0 := by
      dsimp only [c₀]; simp only [inner_smul_left, conj_trivial, hw, mul_zero]
    rw [hcw, zero_smul, add_zero] at h
    simpa [real_inner_comm] using h
  -- squared norm expansion for w1
  have hw1_exp := hexpand w1 hw1
  have hw1_norm : ‖w1‖ ^ 2 = ⟪w1, e1₀⟫ ^ 2 + ⟪w1, e2₀⟫ ^ 2 := by
    have h := inner_eq_coords e1₀ e2₀ w1 w1 hw1_exp hw1_exp he1₀_norm he2₀_norm he12₀
    rw [real_inner_self_eq_norm_sq] at h
    rw [h]; ring
  -- sign choice for e2
  let s : ℝ := if 0 ≤ ⟪w1, e2₀⟫ then 1 else -1
  have hs_sq : s ^ 2 = 1 := by
    dsimp only [s]; split_ifs <;> norm_num
  have hs_mul : 0 ≤ s * ⟪w1, e2₀⟫ := by
    dsimp only [s]; split_ifs with h
    · simp [h]
    · simp only [one_mul, neg_one_mul]
      linarith
  have hs_w1 : s * ⟪w1, e2₀⟫ = |⟪w1, e2₀⟫| := by
    dsimp only [s]; split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · rw [abs_of_neg (not_le.mp h)]; ring
  let e2 : E := s • e2₀
  have hs_abs : |s| = 1 := by
    have h := hs_sq
    rw [← sq_abs] at h
    nlinarith [abs_nonneg s]
  have he2_norm : ‖e2‖ = 1 := by
    dsimp only [e2]
    rw [norm_smul, Real.norm_eq_abs, he2₀_norm, mul_one, hs_abs]
  have he12 : ⟪e1₀, e2⟫ = 0 := by
    dsimp only [e2]; rw [inner_smul_right, he12₀, mul_zero]
  have hc_e2 : ⟪c, e2⟫ = 0 := by
    dsimp only [e2]; rw [inner_smul_right, hc_e2₀, mul_zero]
  have hw0_e2 : ⟪w0, e2⟫ = 0 := by
    dsimp only [e2]; rw [inner_smul_right, hw0_e2₀, mul_zero]
  have hexpand2 (w : E) (hw : ⟪c, w⟫ = 0) :
      w = ⟪w, e1₀⟫ • e1₀ + ⟪w, e2⟫ • e2 := by
    have h := hexpand w hw
    have hc2 : ⟪w, e2⟫ = s * ⟪w, e2₀⟫ := by
      dsimp only [e2]; rw [inner_smul_right]
    have hss : (s * ⟪w, e2₀⟫) • (s • e2₀) = ⟪w, e2₀⟫ • e2₀ := by
      rw [smul_smul]
      have h2 : (s * ⟪w, e2₀⟫) * s = ⟪w, e2₀⟫ := by
        calc (s * ⟪w, e2₀⟫) * s = s ^ 2 * ⟪w, e2₀⟫ := by ring
          _ = ⟪w, e2₀⟫ := by rw [hs_sq, one_mul]
      rw [h2]
    rw [hc2]
    dsimp only [e2]
    rw [hss]
    exact h
  -- coordinate evaluations
  have hX1 : ⟪w1, e1₀⟫ = ⟪w0, w1⟫ / ‖w0‖ := by
    dsimp only [e1₀]
    rw [inner_smul_right, real_inner_comm w1 w0]
    field_simp [hw0pos.ne']
  have hX2 : ⟪w2, e1₀⟫ = ⟪w0, w2⟫ / ‖w0‖ := by
    dsimp only [e1₀]
    rw [inner_smul_right, real_inner_comm w2 w0]
    field_simp [hw0pos.ne']
  have hsqrt_w0 : Real.sqrt (‖w0‖ ^ 2) = ‖w0‖ := Real.sqrt_sq hw0pos.le
  have hw1_inner_e2 : ⟪w1, e2⟫ = s * ⟪w1, e2₀⟫ := by
    dsimp only [e2]; rw [inner_smul_right]
  have hY1_sq : ⟪w1, e2⟫ ^ 2 = ‖w1‖ ^ 2 - ⟪w0, w1⟫ ^ 2 / ‖w0‖ ^ 2 := by
    rw [hw1_inner_e2, mul_pow, hs_sq, one_mul, hw1_norm, hX1]
    field_simp [hw0pos.ne']
    ring
  have hY1_nonneg : 0 ≤ ⟪w1, e2⟫ := by
    rw [hw1_inner_e2]; exact hs_mul
  have hY1_eq : ⟪w1, e2⟫
      = Real.sqrt (‖w1‖ ^ 2 - ⟪w0, w1⟫ ^ 2 / ‖w0‖ ^ 2) := by
    rw [← hY1_sq, Real.sqrt_sq hY1_nonneg]
  have hY1_ne : ⟪w1, e2⟫ ≠ 0 := by
    intro h0
    have hsq : ⟪w1, e2⟫ ^ 2 = 0 := by rw [h0]; ring
    rw [hY1_sq] at hsq
    linarith
  refine ⟨e1₀, e2, he1₀_norm, he2_norm, he12, hc_e1₀, hc_e2, hexpand2, ?_, hw0_e2, ?_, hY1_eq, ?_, hY1_ne, ?_⟩
  · rw [hw0_e1₀, hsqrt_w0]
  · rw [hX1, hsqrt_w0]
  · rw [hX2, hsqrt_w0]
  · -- Y2 formula
    have h12 := inner_eq_coords e1₀ e2 w1 w2 (hexpand2 w1 hw1) (hexpand2 w2 hw2)
      he1₀_norm he2_norm he12
    rw [h12]
    field_simp [hY1_ne]
    ring




open Sphere Sphere.Tasks

/-- Any orthonormal pair in `c⊥` is an orthonormal basis of `c⊥`. -/
lemma expand_of_orthonormal_pair (c e1 e2 : E) (hc : ‖c‖ ^ 2 ≠ 0)
    (he1 : ‖e1‖ = 1) (he2 : ‖e2‖ = 1) (h12 : ⟪e1, e2⟫ = 0)
    (hc1 : ⟪c, e1⟫ = 0) (hc2 : ⟪c, e2⟫ = 0) :
    ∀ w : E, ⟪c, w⟫ = 0 → w = ⟪w, e1⟫ • e1 + ⟪w, e2⟫ • e2 := by
  have hcne : c ≠ 0 := by intro h; rw [h] at hc; simp at hc
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hcne
  let c₀ : E := (‖c‖⁻¹) • c
  have hc0_norm : ‖c₀‖ = 1 := by
    dsimp only [c₀]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hcpos)]
    field_simp [hcpos.ne']
  have hc0_e1 : ⟪c₀, e1⟫ = 0 := by
    dsimp only [c₀]; simp only [inner_smul_left, conj_trivial, hc1, mul_zero]
  have hc0_e2 : ⟪c₀, e2⟫ = 0 := by
    dsimp only [c₀]; simp only [inner_smul_left, conj_trivial, hc2, mul_zero]
  have h21 : ⟪e2, e1⟫ = 0 := by rw [real_inner_comm]; exact h12
  have hc0_e1' : ⟪e1, c₀⟫ = 0 := by rw [real_inner_comm]; exact hc0_e1
  have hc0_e2' : ⟪e2, c₀⟫ = 0 := by rw [real_inner_comm]; exact hc0_e2
  let tri : Fin 3 → E := ![e1, e2, c₀]
  have htri : Orthonormal ℝ tri := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [tri, he1, he2, hc0_norm, h12, h21, hc0_e1, hc0_e2,
      hc0_e1', hc0_e2']
  have hspan : Submodule.span ℝ (Set.range tri) = ⊤ := by
    apply htri.linearIndependent.span_eq_top_of_card_eq_finrank
    rw [finrank_euclideanSpace_fin]
    simp
  intro w hw
  have h := eq_sum_of_orthonormal_span htri hspan w
  have hsum : (∑ i : Fin 3, ⟪tri i, w⟫ • tri i)
      = ⟪e1, w⟫ • e1 + ⟪e2, w⟫ • e2 + ⟪c₀, w⟫ • c₀ := by
    simp [tri, Fin.sum_univ_three]
  rw [hsum] at h
  have hcw : ⟪c₀, w⟫ = 0 := by
    dsimp only [c₀]; simp only [inner_smul_left, conj_trivial, hw, mul_zero]
  rw [hcw, zero_smul, add_zero] at h
  simpa [real_inner_comm] using h

/-- Relative orthogonal transformation between two orthonormal pairs in `c⊥`:
there are `C = cosθ`, `S = sinθ`, `ε = ±1` such that the inner product of any
two vectors in `c⊥` is given by formula (9). -/
theorem relative_orthogonal (c e1 e2 f1 f2 : E) (hc : ‖c‖ ^ 2 ≠ 0)
    (he1 : ‖e1‖ = 1) (he2 : ‖e2‖ = 1) (he12 : ⟪e1, e2⟫ = 0)
    (hc1 : ⟪c, e1⟫ = 0) (hc2 : ⟪c, e2⟫ = 0)
    (hf1 : ‖f1‖ = 1) (hf2 : ‖f2‖ = 1) (hf12 : ⟪f1, f2⟫ = 0)
    (hcf1 : ⟪c, f1⟫ = 0) (hcf2 : ⟪c, f2⟫ = 0) :
    ∃ C S ε : ℝ, C = ⟪e1, f1⟫ ∧ S = ⟪e2, f1⟫ ∧ (ε = 1 ∨ ε = -1) ∧ C ^ 2 + S ^ 2 = 1 ∧
      ∀ u v : E, ⟪c, u⟫ = 0 → ⟪c, v⟫ = 0 →
        ⟪u, v⟫ = (⟪u, e1⟫ * ⟪v, f1⟫ + ε * (⟪u, e2⟫ * ⟪v, f2⟫)) * C
               + (⟪u, e2⟫ * ⟪v, f1⟫ - ε * (⟪u, e1⟫ * ⟪v, f2⟫)) * S := by
  have hexpE := expand_of_orthonormal_pair c e1 e2 hc he1 he2 he12 hc1 hc2
  have hexpF := expand_of_orthonormal_pair c f1 f2 hc hf1 hf2 hf12 hcf1 hcf2
  let C : ℝ := ⟪e1, f1⟫
  let S : ℝ := ⟪e2, f1⟫
  let a : ℝ := ⟪e1, f2⟫
  let b : ℝ := ⟪e2, f2⟫
  let ε : ℝ := C * b - S * a
  have hf1_exp : f1 = C • e1 + S • e2 := by
    have h := hexpE f1 hcf1
    have h1 : ⟪f1, e1⟫ = C := by rw [real_inner_comm]
    have h2 : ⟪f1, e2⟫ = S := by rw [real_inner_comm]
    rw [h1, h2] at h
    exact h
  have hf2_exp : f2 = a • e1 + b • e2 := by
    have h := hexpE f2 hcf2
    have h1 : ⟪f2, e1⟫ = a := by rw [real_inner_comm]
    have h2 : ⟪f2, e2⟫ = b := by rw [real_inner_comm]
    rw [h1, h2] at h
    exact h
  have inner_quad : ∀ x y : E, ∀ cx sx cy sy : ℝ,
      x = cx • e1 + sx • e2 → y = cy • e1 + sy • e2 →
      ⟪x, y⟫ = cx * cy + sx * sy := by
    intro x y cx sx cy sy hx hy
    rw [hx, hy]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      conj_trivial, real_inner_self_eq_norm_sq, he1, he2, he12]
    have h21 : ⟪e2, e1⟫ = 0 := by rw [real_inner_comm]; exact he12
    rw [h21]
    ring
  have hCS : C ^ 2 + S ^ 2 = 1 := by
    have h := inner_quad f1 f1 C S C S hf1_exp hf1_exp
    rw [real_inner_self_eq_norm_sq, hf1] at h
    have h' : C * C + S * S = 1 := by simpa using h.symm
    simpa [sq] using h'
  have hab : a ^ 2 + b ^ 2 = 1 := by
    have h := inner_quad f2 f2 a b a b hf2_exp hf2_exp
    rw [real_inner_self_eq_norm_sq, hf2] at h
    have h' : a * a + b * b = 1 := by simpa using h.symm
    simpa [sq] using h'
  have hCaSb : C * a + S * b = 0 := by
    have h := inner_quad f1 f2 C S a b hf1_exp hf2_exp
    rw [hf12] at h
    exact h.symm
  have hεsq : ε ^ 2 = 1 := by
    have h : (C * b - S * a) ^ 2 = (C ^ 2 + S ^ 2) * (a ^ 2 + b ^ 2) - (C * a + S * b) ^ 2 := by ring
    rw [hCS, hab, hCaSb] at h
    have h2 : (C * b - S * a) ^ 2 = 1 := by simpa using h
    simpa [ε, sq] using h2
  have hεpm : ε = 1 ∨ ε = -1 := by
    have : (ε - 1) * (ε + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  have ha_eq : a = -ε * S := by
    have h : a + ε * S = 0 := by
      dsimp only [ε]
      calc a + (C * b - S * a) * S = C * (C * a + S * b) + a * (1 - C ^ 2 - S ^ 2) := by ring
        _ = 0 := by
          have h0 : 1 - C ^ 2 - S ^ 2 = 0 := by linarith
          rw [hCaSb, h0]; ring
    linarith
  have hb_eq : b = ε * C := by
    have h : b - ε * C = 0 := by
      dsimp only [ε]
      calc b - (C * b - S * a) * C = S * (C * a + S * b) + b * (1 - C ^ 2 - S ^ 2) := by ring
        _ = 0 := by
          have h0 : 1 - C ^ 2 - S ^ 2 = 0 := by linarith
          rw [hCaSb, h0]; ring
    linarith
  refine ⟨C, S, ε, rfl, rfl, hεpm, hCS, ?_⟩
  intro u v hcu hcv
  have hv_exp : v = ⟪v, f1⟫ • f1 + ⟪v, f2⟫ • f2 := hexpF v hcv
  have hu_f1 : ⟪u, f1⟫ = C * ⟪u, e1⟫ + S * ⟪u, e2⟫ := by
    rw [hf1_exp]; simp [inner_add_right, inner_smul_right]
  have hu_f2 : ⟪u, f2⟫ = a * ⟪u, e1⟫ + b * ⟪u, e2⟫ := by
    rw [hf2_exp]; simp [inner_add_right, inner_smul_right]
  have hinner : ⟪u, v⟫ = ⟪v, f1⟫ * ⟪u, f1⟫ + ⟪v, f2⟫ * ⟪u, f2⟫ := by
    conv_lhs => rw [hv_exp]
    simp [inner_add_right, inner_smul_right]
  rw [hinner, hu_f1, hu_f2, ha_eq, hb_eq]
  ring


open Sphere Sphere.Tasks

lemma sum_sq_linear (f g : Fin 3 → ℝ) (C S ε : ℝ) (hε : ε ^ 2 = 1) :
    (∑ j, (C * f j - ε * S * g j) ^ 2)
      = C ^ 2 * (∑ j, f j ^ 2) - 2 * C * S * ε * (∑ j, f j * g j)
        + S ^ 2 * (∑ j, g j ^ 2) := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := hε
  ring_nf
  rw [hε]
  ring

lemma sum_sq_linear' (f g : Fin 3 → ℝ) (C S ε : ℝ) (hε : ε ^ 2 = 1) :
    (∑ j, (S * f j + ε * C * g j) ^ 2)
      = S ^ 2 * (∑ j, f j ^ 2) + 2 * C * S * ε * (∑ j, f j * g j)
        + C ^ 2 * (∑ j, g j ^ 2) := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := hε
  ring_nf
  rw [hε]
  ring

lemma sum_mul_linear (f g : Fin 3 → ℝ) (C S ε : ℝ) (hε : ε ^ 2 = 1) :
    (∑ j, (C * f j - ε * S * g j) * (S * f j + ε * C * g j))
      = C * S * (∑ j, f j ^ 2) + ε * (C ^ 2 - S ^ 2) * (∑ j, f j * g j)
        - C * S * (∑ j, g j ^ 2) := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := hε
  ring_nf
  rw [hε]
  ring

/-- The trace-free equations (8) for the relative orientation, written
directly in terms of the squared coordinate sums. -/
theorem tracefree_equations (c e1 e2 f1 f2 : E) (wY wZ : Fin 3 → E)
    (hc : ‖c‖ ^ 2 ≠ 0)
    (he1 : ‖e1‖ = 1) (he2 : ‖e2‖ = 1) (he12 : ⟪e1, e2⟫ = 0)
    (hc1 : ⟪c, e1⟫ = 0) (hc2 : ⟪c, e2⟫ = 0)
    (hf1 : ‖f1‖ = 1) (hf2 : ‖f2‖ = 1) (hf12 : ⟪f1, f2⟫ = 0)
    (hcf1 : ⟪c, f1⟫ = 0) (hcf2 : ⟪c, f2⟫ = 0)
    (hwY : ∀ i, ⟪c, wY i⟫ = 0) (hwZ : ∀ j, ⟪c, wZ j⟫ = 0)
    (hquad : ∀ u v : E, ⟪c, u⟫ = 0 → ⟪c, v⟫ = 0 →
      (∑ i, ⟪wY i, u⟫ * ⟪wY i, v⟫) + (∑ j, ⟪wZ j, u⟫ * ⟪wZ j, v⟫) = 2 * ⟪u, v⟫)
    (C S ε : ℝ) (hCdef : C = ⟪e1, f1⟫) (hSdef : S = ⟪e2, f1⟫)
    (hεpm : ε = 1 ∨ ε = -1) (hCS : C ^ 2 + S ^ 2 = 1)
    (hform : ∀ u v : E, ⟪c, u⟫ = 0 → ⟪c, v⟫ = 0 →
      ⟪u, v⟫ = (⟪u, e1⟫ * ⟪v, f1⟫ + ε * (⟪u, e2⟫ * ⟪v, f2⟫)) * C
             + (⟪u, e2⟫ * ⟪v, f1⟫ - ε * (⟪u, e1⟫ * ⟪v, f2⟫)) * S) :
    let A := ∑ i, ⟪wY i, e1⟫ ^ 2
    let B := ∑ i, ⟪wY i, e2⟫ ^ 2
    let D := ∑ i, ⟪wY i, e1⟫ * ⟪wY i, e2⟫
    let A' := ∑ j, ⟪wZ j, f1⟫ ^ 2
    let B' := ∑ j, ⟪wZ j, f2⟫ ^ 2
    let D' := ∑ j, ⟪wZ j, f1⟫ * ⟪wZ j, f2⟫
    (A - B + A' - B') * C + (2 * D - ε * (2 * D')) * S = 0 ∧
    (2 * D + ε * (2 * D')) * C + (A' - B' - A + B) * S = 0 := by
  intro A B D A' B' D'
  have hεsq : ε ^ 2 = 1 := by
    rcases hεpm with h | h <;> rw [h] <;> norm_num
  have hinner1 : ⟪e1, e1⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, he1]; norm_num
  have hinner2 : ⟪e2, e2⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, he2]; norm_num
  have he1Z (j : Fin 3) : ⟪wZ j, e1⟫ = C * ⟪wZ j, f1⟫ - ε * S * ⟪wZ j, f2⟫ := by
    have h := hform e1 (wZ j) hc1 (hwZ j)
    rw [real_inner_comm]
    rw [h, hinner1, he12, hCdef, hSdef]
    ring
  have h21 : ⟪e2, e1⟫ = 0 := by rw [real_inner_comm]; exact he12
  have he2Z (j : Fin 3) : ⟪wZ j, e2⟫ = S * ⟪wZ j, f1⟫ + ε * C * ⟪wZ j, f2⟫ := by
    have h := hform e2 (wZ j) hc2 (hwZ j)
    rw [real_inner_comm]
    rw [h, hinner2, h21]
    ring
  have hquad1 := hquad e1 e1 hc1 hc1
  rw [hinner1, mul_one] at hquad1
  have h1 : A + C ^ 2 * A' - 2 * C * S * ε * D' + S ^ 2 * B' = 2 := by
    have hA : (∑ i, ⟪wY i, e1⟫ * ⟪wY i, e1⟫) = A := by
      simp only [A, sq]
    have hZ : (∑ j, ⟪wZ j, e1⟫ * ⟪wZ j, e1⟫)
        = C ^ 2 * A' - 2 * C * S * ε * D' + S ^ 2 * B' := by
      calc (∑ j, ⟪wZ j, e1⟫ * ⟪wZ j, e1⟫)
          = ∑ j, (C * ⟪wZ j, f1⟫ - ε * S * ⟪wZ j, f2⟫) ^ 2 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [he1Z j]; ring
        _ = _ := by
            simpa [A', B', D'] using sum_sq_linear (fun j => ⟪wZ j, f1⟫)
              (fun j => ⟪wZ j, f2⟫) C S ε hεsq
    rw [hA, hZ] at hquad1
    linarith
  have hquad2 := hquad e2 e2 hc2 hc2
  rw [hinner2, mul_one] at hquad2
  have h2 : B + S ^ 2 * A' + 2 * C * S * ε * D' + C ^ 2 * B' = 2 := by
    have hB : (∑ i, ⟪wY i, e2⟫ * ⟪wY i, e2⟫) = B := by simp only [B, sq]
    have hZ : (∑ j, ⟪wZ j, e2⟫ * ⟪wZ j, e2⟫)
        = S ^ 2 * A' + 2 * C * S * ε * D' + C ^ 2 * B' := by
      calc (∑ j, ⟪wZ j, e2⟫ * ⟪wZ j, e2⟫)
          = ∑ j, (S * ⟪wZ j, f1⟫ + ε * C * ⟪wZ j, f2⟫) ^ 2 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [he2Z j]; ring
        _ = _ := by
            simpa [A', B', D'] using sum_sq_linear' (fun j => ⟪wZ j, f1⟫)
              (fun j => ⟪wZ j, f2⟫) C S ε hεsq
    rw [hB, hZ] at hquad2
    linarith
  have hquad3 := hquad e1 e2 hc1 hc2
  rw [he12] at hquad3
  have h3 : D + C * S * A' + ε * (C ^ 2 - S ^ 2) * D' - C * S * B' = 0 := by
    have hD : (∑ i, ⟪wY i, e1⟫ * ⟪wY i, e2⟫) = D := rfl
    have hZ : (∑ j, ⟪wZ j, e1⟫ * ⟪wZ j, e2⟫)
        = C * S * A' + ε * (C ^ 2 - S ^ 2) * D' - C * S * B' := by
      calc (∑ j, ⟪wZ j, e1⟫ * ⟪wZ j, e2⟫)
          = ∑ j, (C * ⟪wZ j, f1⟫ - ε * S * ⟪wZ j, f2⟫)
              * (S * ⟪wZ j, f1⟫ + ε * C * ⟪wZ j, f2⟫) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [he1Z j, he2Z j]
        _ = _ := by
            simpa [A', B', D'] using sum_mul_linear (fun j => ⟪wZ j, f1⟫)
              (fun j => ⟪wZ j, f2⟫) C S ε hεsq
    rw [hD, hZ] at hquad3
    linarith
  constructor
  · have key : (A - B + A' - B') * C + (2 * D - ε * (2 * D')) * S
        = C * (A + C ^ 2 * A' - 2 * C * S * ε * D' + S ^ 2 * B' - 2)
          - C * (B + S ^ 2 * A' + 2 * C * S * ε * D' + C ^ 2 * B' - 2)
          + 2 * S * (D + C * S * A' + ε * (C ^ 2 - S ^ 2) * D' - C * S * B')
          + (2 * D' * S * ε) * (C ^ 2 + S ^ 2 - 1)
          - (C * (A' - B')) * (C ^ 2 + S ^ 2 - 1) := by ring
    rw [h1, h2, h3, hCS] at key
    simpa using key
  · have h0 : 1 - C ^ 2 - S ^ 2 = 0 := by linarith
    have key : (2 * D + ε * (2 * D')) * C + (A' - B' - A + B) * S
        = 2 * C * (D + C * S * A' + ε * (C ^ 2 - S ^ 2) * D' - C * S * B')
          - S * (A + C ^ 2 * A' - 2 * C * S * ε * D' + S ^ 2 * B' - 2)
          + S * (B + S ^ 2 * A' + 2 * C * S * ε * D' + C ^ 2 * B' - 2)
          + (S * (A' - B')) * (1 - C ^ 2 - S ^ 2)
          - (2 * C * D' * ε) * (C ^ 2 + S ^ 2 - 1) := by ring
    rw [h1, h2, h3, h0, hCS] at key
    simpa using key


open Sphere Sphere.Tasks

/-- Coordinates of a vector `ρ ∈ c⊥` in the two bases are related by the
orthogonal matrix `[[C,-εS],[S,εC]]` (the `px,py` checks in `phase`). -/
lemma mixed_coords_relation (c e1 e2 f1 f2 : E)
    (he1 : ‖e1‖ = 1) (he2 : ‖e2‖ = 1) (he12 : ⟪e1, e2⟫ = 0)
    (hc1 : ⟪c, e1⟫ = 0) (hc2 : ⟪c, e2⟫ = 0)
    (C S ε : ℝ) (hCS : C ^ 2 + S ^ 2 = 1)
    (hform : ∀ u v : E, ⟪c, u⟫ = 0 → ⟪c, v⟫ = 0 →
      ⟪u, v⟫ = (⟪u, e1⟫ * ⟪v, f1⟫ + ε * (⟪u, e2⟫ * ⟪v, f2⟫)) * C
             + (⟪u, e2⟫ * ⟪v, f1⟫ - ε * (⟪u, e1⟫ * ⟪v, f2⟫)) * S)
    (ρ : E) (hρ : ⟪c, ρ⟫ = 0) :
    ⟪ρ, e1⟫ = C * ⟪ρ, f1⟫ - ε * S * ⟪ρ, f2⟫ ∧
    ⟪ρ, e2⟫ = S * ⟪ρ, f1⟫ + ε * C * ⟪ρ, f2⟫ := by
  have h1 : ⟪e1, e1⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he1]; norm_num
  have h2 : ⟪e2, e2⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he2]; norm_num
  have h21 : ⟪e2, e1⟫ = 0 := by rw [real_inner_comm]; exact he12
  constructor
  · rw [real_inner_comm]
    rw [hform e1 ρ hc1 hρ, h1, he12]
    ring
  · rw [real_inner_comm]
    rw [hform e2 ρ hc2 hρ, h2, h21]
    ring


open Sphere Sphere.Tasks

lemma m1_expansion_eq4 (Y : Points 4) (i : Fin 4) :
    Y i = center4 Y + ∑ a : Fin 3, signs4 i a • axis4 Y a := by
  unfold center4 axis4
  simp only [Fin.sum_univ_three, Fin.sum_univ_four, signs4, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
  fin_cases i <;> ext d <;> simp <;> ring

/-- The inner product of the centre with a point is `h + ∑ signs * β`. -/
lemma inner_center_point (Y : Points 4) (i : Fin 4) {h : ℝ}
    (hh : ‖center4 Y‖ ^ 2 = h) :
    ⟪center4 Y, Y i⟫ = h + ∑ a : Fin 3, signs4 i a * beta4 Y a := by
  rw [m1_expansion_eq4 Y i]
  simp only [inner_add_right, inner_sum, inner_smul_right, beta4,
    real_inner_self_eq_norm_sq, hh]

/-- The flat part of a point is the signed sum of the flat axes. -/
lemma flatPt_eq_sum (Y : Points 4) (i : Fin 4) {h : ℝ}
    (hh : ‖center4 Y‖ ^ 2 = h) (hh0 : h ≠ 0) :
    Y i - (⟪center4 Y, Y i⟫ / h) • center4 Y
      = ∑ a : Fin 3, signs4 i a • flat4 Y a := by
  have hz := inner_center_point Y i hh
  have hexp := m1_expansion_eq4 Y i
  have hsum : (∑ a : Fin 3, signs4 i a • ((beta4 Y a / h) • center4 Y))
      = (∑ a : Fin 3, signs4 i a * beta4 Y a / h) • center4 Y := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_smul, mul_div_assoc]
  have hSdiv : (∑ a : Fin 3, signs4 i a * beta4 Y a / h)
      = (∑ a : Fin 3, signs4 i a * beta4 Y a) / h := by
    rw [Finset.sum_div]
  have hAdd : (h + ∑ a : Fin 3, signs4 i a * beta4 Y a) / h
      = 1 + (∑ a : Fin 3, signs4 i a * beta4 Y a) / h := by
    rw [add_div, div_self hh0]
  have hcoef : (1 : ℝ) - (h + ∑ a : Fin 3, signs4 i a * beta4 Y a) / h
      = -(∑ a : Fin 3, signs4 i a * beta4 Y a / h) := by
    rw [hAdd, hSdiv]
    ring
  rw [hz, hexp]
  simp only [flat4]
  rw [hh]
  have hsplit : (∑ a : Fin 3, signs4 i a • (axis4 Y a - (beta4 Y a / h) • center4 Y))
      = (∑ a : Fin 3, signs4 i a • axis4 Y a)
        - (∑ a : Fin 3, signs4 i a • ((beta4 Y a / h) • center4 Y)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [smul_sub]
  rw [hsplit, hsum]
  rw [hAdd]
  have hcd : center4 Y + (∑ a : Fin 3, signs4 i a • axis4 Y a)
        - (1 + (∑ a : Fin 3, signs4 i a * beta4 Y a) / h) • center4 Y
      = (∑ a : Fin 3, signs4 i a • axis4 Y a)
        - (∑ a : Fin 3, signs4 i a * beta4 Y a / h) • center4 Y := by
    rw [hSdiv, add_smul, one_smul]
    abel
  exact hcd



open Sphere Sphere.Tasks

lemma m1_flat4_perp_center (Y : Points 4) (a : Fin 3) {h : ℝ}
    (hh : ‖center4 Y‖ ^ 2 = h) (hh0 : h ≠ 0) :
    ⟪center4 Y, flat4 Y a⟫ = 0 := by
  unfold flat4 beta4
  rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hh]
  field_simp [hh0]
  ring

/-- The flat point coordinates in the adapted basis, and the pointwise
inequality (9a) written in the exact form used by the `phase` checker. -/
theorem point_bounds_coords {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hl : bestLayers X Y Z h) (hpos : 0 < h)
    (e1 e2 f1 f2 : E)
    (he1 : ‖e1‖ = 1) (he2 : ‖e2‖ = 1) (he12 : ⟪e1, e2⟫ = 0)
    (hc1 : ⟪center4 Y, e1⟫ = 0) (hc2 : ⟪center4 Y, e2⟫ = 0)
    (hf1 : ‖f1‖ = 1) (hf2 : ‖f2‖ = 1) (hf12 : ⟪f1, f2⟫ = 0)
    (hcf1 : ⟪center4 Y, f1⟫ = 0) (hcf2 : ⟪center4 Y, f2⟫ = 0)
    (C0 S0 ε : ℝ)
    (hform : ∀ u v : E, ⟪center4 Y, u⟫ = 0 → ⟪center4 Y, v⟫ = 0 →
      ⟪u, v⟫ = (⟪u, e1⟫ * ⟪v, f1⟫ + ε * (⟪u, e2⟫ * ⟪v, f2⟫)) * C0
             + (⟪u, e2⟫ * ⟪v, f1⟫ - ε * (⟪u, e1⟫ * ⟪v, f2⟫)) * S0)
    (i j : Fin 4)
    (hpb : 3 - 4 * (⟪center4 Y, Y i⟫ + ⟪center4 Z, Z j⟫)
             + ⟪center4 Y, Y i⟫ * ⟪center4 Z, Z j⟫ / h
           ≤ ⟪Y i - (⟪center4 Y, Y i⟫ / h) • center4 Y,
               Z j - (⟪center4 Z, Z j⟫ / h) • center4 Z⟫ ∧
           ⟪Y i - (⟪center4 Y, Y i⟫ / h) • center4 Y,
               Z j - (⟪center4 Z, Z j⟫ / h) • center4 Z⟫
           ≤ 1 + ⟪center4 Y, Y i⟫ * ⟪center4 Z, Z j⟫ / h) :
    let xx := ∑ a : Fin 3, signs4 i a * ⟪flat4 Y a, e1⟫
    let yy := ∑ a : Fin 3, signs4 i a * ⟪flat4 Y a, e2⟫
    let XX := ∑ a : Fin 3, signs4 j a * ⟪flat4 Z a, f1⟫
    let YY := ∑ a : Fin 3, signs4 j a * ⟪flat4 Z a, f2⟫
    let A := xx * XX + ε * (yy * YY)
    let B := yy * XX - ε * (xx * YY)
    let z := ⟪center4 Y, Y i⟫
    let z' := ⟪center4 Z, Z j⟫
    3 - 4 * (z + z') + z * z' / h ≤ A * C0 + B * S0 ∧ A * C0 + B * S0 ≤ 1 + z * z' / h := by
  intro xx yy XX YY A B z z'
  obtain ⟨hc, hb, hn, hsy, hsz⟩ := hl
  obtain ⟨hh, hneg⟩ := hn.2
  have hhZ : ‖center4 Z‖ ^ 2 = h := by rw [hneg, norm_neg, hh]
  have hh0 : h ≠ 0 := hpos.ne'
  have hYsum := flatPt_eq_sum Y i hh hh0
  have hZsum := flatPt_eq_sum Z j hhZ hh0
  have hYperp : ⟪center4 Y, Y i - (⟪center4 Y, Y i⟫ / h) • center4 Y⟫ = 0 := by
    rw [hYsum, inner_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [inner_smul_right, m1_flat4_perp_center Y a hh hh0, mul_zero]
  have hZperp : ⟪center4 Y, Z j - (⟪center4 Z, Z j⟫ / h) • center4 Z⟫ = 0 := by
    rw [hZsum, inner_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [inner_smul_right]
    have hper : ⟪center4 Y, flat4 Z a⟫ = 0 := by
      have h := m1_flat4_perp_center Z a hhZ hh0
      rw [hneg, inner_neg_left] at h
      exact neg_eq_zero.mp h
    rw [hper, mul_zero]
  have hcoord := hform _ _ hYperp hZperp
  have hxe1 : ⟪Y i - (⟪center4 Y, Y i⟫ / h) • center4 Y, e1⟫ = xx := by
    rw [hYsum, sum_inner]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [real_inner_smul_left]
  have hxe2 : ⟪Y i - (⟪center4 Y, Y i⟫ / h) • center4 Y, e2⟫ = yy := by
    rw [hYsum, sum_inner]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [real_inner_smul_left]
  have hzf1 : ⟪Z j - (⟪center4 Z, Z j⟫ / h) • center4 Z, f1⟫ = XX := by
    rw [hZsum, sum_inner]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [real_inner_smul_left]
  have hzf2 : ⟪Z j - (⟪center4 Z, Z j⟫ / h) • center4 Z, f2⟫ = YY := by
    rw [hZsum, sum_inner]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [real_inner_smul_left]
  rw [hxe1, hxe2, hzf1, hzf2] at hcoord
  rw [hcoord] at hpb
  exact hpb


open Sphere Sphere.Tasks

/-- Branch selection: any unit vector `(C0,S0)` is represented as
`(sign*k*C, k*S)` with `C = |C0| ≥ 0`, `S = |S0| ≥ 0`, `sign, k ∈ {±1}`. -/
lemma sign_branch (C0 S0 : ℝ) :
    ∃ (sign k : ℝ), (sign = 1 ∨ sign = -1) ∧ (k = 1 ∨ k = -1) ∧
      sign * k * |C0| = C0 ∧ k * |S0| = S0 := by
  by_cases hC : 0 ≤ C0
  · by_cases hS : 0 ≤ S0
    · refine ⟨1, 1, Or.inl rfl, Or.inl rfl, ?_, ?_⟩
      · rw [abs_of_nonneg hC]; ring
      · rw [abs_of_nonneg hS]; ring
    · refine ⟨-1, -1, Or.inr rfl, Or.inr rfl, ?_, ?_⟩
      · rw [abs_of_nonneg hC]; ring
      · rw [abs_of_neg (lt_of_not_ge hS)]; ring
  · by_cases hS : 0 ≤ S0
    · refine ⟨-1, 1, Or.inr rfl, Or.inl rfl, ?_, ?_⟩
      · rw [abs_of_neg (lt_of_not_ge hC)]; ring
      · rw [abs_of_nonneg hS]; ring
    · refine ⟨1, -1, Or.inl rfl, Or.inr rfl, ?_, ?_⟩
      · rw [abs_of_neg (lt_of_not_ge hC)]; ring
      · rw [abs_of_neg (lt_of_not_ge hS)]; ring

/-- The cross-Gram entry `K_ij` in the adapted coordinates, and its M338
bound. -/
theorem cross_bound_coords (hM338 : M338) {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hl : bestLayers X Y Z h) (hpos : 0 < h)
    (e1 e2 f1 f2 : E)
    (he1 : ‖e1‖ = 1) (he2 : ‖e2‖ = 1) (he12 : ⟪e1, e2⟫ = 0)
    (hc1 : ⟪center4 Y, e1⟫ = 0) (hc2 : ⟪center4 Y, e2⟫ = 0)
    (hf1 : ‖f1‖ = 1) (hf2 : ‖f2‖ = 1) (hf12 : ⟪f1, f2⟫ = 0)
    (hcf1 : ⟪center4 Y, f1⟫ = 0) (hcf2 : ⟪center4 Y, f2⟫ = 0)
    (C0 S0 ε : ℝ)
    (hform : ∀ u v : E, ⟪center4 Y, u⟫ = 0 → ⟪center4 Y, v⟫ = 0 →
      ⟪u, v⟫ = (⟪u, e1⟫ * ⟪v, f1⟫ + ε * (⟪u, e2⟫ * ⟪v, f2⟫)) * C0
             + (⟪u, e2⟫ * ⟪v, f1⟫ - ε * (⟪u, e1⟫ * ⟪v, f2⟫)) * S0)
    (i j : Fin 3) :
    let Xa := ⟪flat4 Y i, e1⟫
    let Ya := ⟪flat4 Y i, e2⟫
    let Xb := ⟪flat4 Z j, f1⟫
    let Yb := ⟪flat4 Z j, f2⟫
    let A := Xa * Xb + ε * (Ya * Yb)
    let B := Ya * Xb - ε * (Xa * Yb)
    ⟪axis4 Y i, axis4 Z j⟫ = A * C0 + B * S0 - beta4 Y i * beta4 Z j / h ∧
    |A * C0 + B * S0 - beta4 Y i * beta4 Z j / h|
      ≤ 2 * h - (aLen Y i + aLen Z j) / 2 := by
  intro Xa Ya Xb Yb A B
  have hl' : bestLayers X Y Z h := hl
  obtain ⟨hc, hb, hn, hsy, hsz⟩ := hl
  obtain ⟨hh, hneg⟩ := hn.2
  have hhZ : ‖center4 Z‖ ^ 2 = h := by rw [hneg, norm_neg, hh]
  have hh0 : h ≠ 0 := hpos.ne'
  -- flat axes are perpendicular to the centre
  have hperpY : ∀ a : Fin 3, ⟪center4 Y, flat4 Y a⟫ = 0 := fun a => m1_flat4_perp_center Y a hh hh0
  have hperpZ : ∀ a : Fin 3, ⟪center4 Y, flat4 Z a⟫ = 0 := by
    intro a
    have h := m1_flat4_perp_center Z a hhZ hh0
    rw [hneg, inner_neg_left] at h
    exact neg_eq_zero.mp h
  -- axis decomposition
  have haxisY : axis4 Y i = flat4 Y i + (beta4 Y i / h) • center4 Y := by
    unfold flat4; rw [hh]; abel
  have haxisZ : axis4 Z j = flat4 Z j + (beta4 Z j / h) • center4 Z := by
    unfold flat4; rw [hhZ]; abel
  have hinner := hform (flat4 Y i) (flat4 Z j) (hperpY i) (hperpZ j)
  have hax : ⟪axis4 Y i, axis4 Z j⟫
      = ⟪flat4 Y i, flat4 Z j⟫ - beta4 Y i * beta4 Z j / h := by
    rw [haxisY, haxisZ]
    have hcZ1 : ⟪flat4 Y i, center4 Z⟫ = 0 := by
      rw [hneg, inner_neg_right, real_inner_comm, hperpY i, neg_zero]
    have hcZY : ⟪center4 Y, center4 Z⟫ = -h := by
      rw [hneg, inner_neg_right, real_inner_self_eq_norm_sq, hh]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      conj_trivial, hperpY i, hcZ1, hperpZ j, hcZY]
    field_simp [hh0]
    ring
  have hG : ⟪flat4 Y i, flat4 Z j⟫ = A * C0 + B * S0 := by
    simpa [A, B, Xa, Ya, Xb, Yb] using hinner
  refine ⟨?_, ?_⟩
  · rw [hax, hG]
  · have hK : A * C0 + B * S0 - beta4 Y i * beta4 Z j / h
        = ⟪axis4 Y i, axis4 Z j⟫ := by rw [hax, hG]
    rw [hK]
    exact (hM338 X Y Z h hl').2.2.1 i j


open Sphere Sphere.Tasks

/-- For adapted coordinates with `Y0 = Y'0 = 0`, the `(0,0)` flat inner
product is `X0 X'0 C0`. -/
lemma G00_eq {c e1 e2 f1 f2 : E} (C0 S0 ε : ℝ)
    (hform : ∀ u v : E, ⟪c, u⟫ = 0 → ⟪c, v⟫ = 0 →
      ⟪u, v⟫ = (⟪u, e1⟫ * ⟪v, f1⟫ + ε * (⟪u, e2⟫ * ⟪v, f2⟫)) * C0
             + (⟪u, e2⟫ * ⟪v, f1⟫ - ε * (⟪u, e1⟫ * ⟪v, f2⟫)) * S0)
    (wY0 wZ0 : E) (hcu : ⟪c, wY0⟫ = 0) (hcv : ⟪c, wZ0⟫ = 0)
    (hY0 : ⟪wY0, e2⟫ = 0) (hZ0 : ⟪wZ0, f2⟫ = 0) :
    ⟪wY0, wZ0⟫ = ⟪wY0, e1⟫ * ⟪wZ0, f1⟫ * C0 := by
  rw [hform wY0 wZ0 hcu hcv, hY0, hZ0]
  ring

/-- The `cm` upper bound `|C0| ≤ (cr + |β0 β'0|/h) / (X0 X'0)`. -/
lemma cm_bound (cr β0 β'0 h C0 X0 X'0 : ℝ)
    (hX : 0 < X0 * X'0) (hh : 0 < h)
    (hK : |X0 * X'0 * C0 - β0 * β'0 / h| ≤ cr) :
    |C0| ≤ (cr + |β0 * β'0 / h|) / (X0 * X'0) := by
  have hpos : 0 < X0 * X'0 := hX
  rw [le_div_iff₀ hpos]
  have h1 : |X0 * X'0 * C0| ≤ cr + |β0 * β'0 / h| := by
    have heq : X0 * X'0 * C0 = (X0 * X'0 * C0 - β0 * β'0 / h) + β0 * β'0 / h := by ring
    rw [heq]
    calc |(X0 * X'0 * C0 - β0 * β'0 / h) + β0 * β'0 / h|
        ≤ |X0 * X'0 * C0 - β0 * β'0 / h| + |β0 * β'0 / h| := abs_add_le _ _
      _ ≤ cr + |β0 * β'0 / h| := by linarith [abs_nonneg (β0 * β'0 / h)]
  have h2 : |X0 * X'0 * C0| = (X0 * X'0) * |C0| := by
    rw [abs_mul, abs_of_pos hpos]
  rw [h2] at h1
  linarith

/-- Homogeneous `proj` call survives the chosen sign branch. -/
lemma proj_zero_sign (A B C0 S0 sign k : ℝ)
    (hk : k = 1 ∨ k = -1)
    (hC : sign * k * |C0| = C0) (hS : k * |S0| = S0)
    (hzero : A * C0 + B * S0 = 0) :
    sign * A * |C0| + B * |S0| = 0 := by
  have hk2 : k * k = 1 := by rcases hk with h | h <;> rw [h] <;> norm_num
  have h2 : (A * C0 + B * S0) * k = 0 := by rw [hzero]; ring
  rw [add_mul] at h2
  have hA : A * C0 * k = sign * A * |C0| := by
    nth_rewrite 1 [← hC]
    calc A * (sign * k * |C0|) * k = sign * A * |C0| * (k * k) := by ring
      _ = sign * A * |C0| := by rw [hk2]; ring
  have hB : B * S0 * k = B * |S0| := by
    nth_rewrite 1 [← hS]
    calc B * (k * |S0|) * k = B * |S0| * (k * k) := by ring
      _ = B * |S0| := by rw [hk2]; ring
  rw [hA, hB] at h2
  exact h2


open Sphere Sphere.Tasks

/-- Both homogeneous `proj(...,0)` equations (8) survive the same sign/k branch. -/
lemma proj_equations_branch (A1 B1 A2 B2 C0 S0 : ℝ)
    (h1 : A1 * C0 + B1 * S0 = 0) (h2 : A2 * C0 + B2 * S0 = 0) :
    ∃ sign k : ℝ, (sign = 1 ∨ sign = -1) ∧ (k = 1 ∨ k = -1) ∧
      sign * k * |C0| = C0 ∧ k * |S0| = S0 ∧
      sign * A1 * |C0| + B1 * |S0| = 0 ∧
      sign * A2 * |C0| + B2 * |S0| = 0 := by
  obtain ⟨sign, k, hs, hk, hC, hS⟩ := sign_branch C0 S0
  exact ⟨sign, k, hs, hk, hC, hS,
    proj_zero_sign A1 B1 C0 S0 sign k hk hC hS h1,
    proj_zero_sign A2 B2 C0 S0 sign k hk hC hS h2⟩


end Sphere.Work.M341.Far.PhaseGeom
