-- Adapted by inertia42 from rofmulc18k, #875, CC BY-NC 4.0.
-- Source at c252f461427af084ff1fab56f4d4961810c2d68f
-- formal/SphereWork/M342/Canon/GeomInv.lean
-- Far-domain version with independent modules and declarations. See LICENSE and NOTICE.md.
import SphereWork.M341.Core.InterfaceD1
import SphereWork.M341.Core.LayCheckSound

set_option maxHeartbeats 8000000

noncomputable section
open scoped RealInnerProductSpace BigOperators

namespace Sphere.Work.M341.Far.ChkSound
open Sphere.Tasks
open Sphere.Proofs.M341FarInterface

/-! ## An orthonormal basis of the horizontal plane `c⊥` -/

lemma ip3 (x y : E) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_succ, add_assoc, mul_comm]

lemma xyz_apply0' (a b c : ℝ) : xyz a b c 0 = a := rfl
lemma xyz_apply1' (a b c : ℝ) : xyz a b c 1 = b := rfl
lemma xyz_apply2' (a b c : ℝ) : xyz a b c 2 = c := rfl

/-- Cross product in coordinates. -/
def cross3 (u f : E) : E :=
  xyz (u 1 * f 2 - u 2 * f 1) (u 2 * f 0 - u 0 * f 2) (u 0 * f 1 - u 1 * f 0)

lemma cross3_left (u f : E) : ⟪cross3 u f, u⟫ = 0 := by
  rw [ip3]; simp only [cross3, xyz_apply0', xyz_apply1', xyz_apply2']; ring

lemma cross3_right (u f : E) : ⟪cross3 u f, f⟫ = 0 := by
  rw [ip3]; simp only [cross3, xyz_apply0', xyz_apply1', xyz_apply2']; ring

lemma cross3_self (u f : E) (hu : ⟪u, u⟫ = 1) (hf : ⟪f, f⟫ = 1) (huf : ⟪u, f⟫ = 0) :
    ⟪cross3 u f, cross3 u f⟫ = 1 := by
  rw [ip3] at hu hf huf ⊢
  simp only [cross3, xyz_apply0', xyz_apply1', xyz_apply2']
  linear_combination (f 0 * f 0 + f 1 * f 1 + f 2 * f 2) * hu + hf -
    (u 0 * f 0 + u 1 * f 1 + u 2 * f 2) * huf

/-- Parseval expansion in an orthonormal frame. -/
lemma parseval3 (f w u : E) (hff : ⟪f, f⟫ = 1) (hww : ⟪w, w⟫ = 1) (huu : ⟪u, u⟫ = 1)
    (hfw : ⟪f, w⟫ = 0) (hfu : ⟪f, u⟫ = 0) (hwu : ⟪w, u⟫ = 0) (a b : E) :
    ⟪a, b⟫ = ⟪a, f⟫ * ⟪b, f⟫ + ⟪a, w⟫ * ⟪b, w⟫ + ⟪a, u⟫ * ⟪b, u⟫ := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun r c => ![f c, w c, u c] r
  let Mt : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun c r => ![f c, w c, u c] r
  have hwf : ⟪w, f⟫ = 0 := by rw [real_inner_comm]; exact hfw
  have huf : ⟪u, f⟫ = 0 := by rw [real_inner_comm]; exact hfu
  have huw : ⟪u, w⟫ = 0 := by rw [real_inner_comm]; exact hwu
  have hMM : M * Mt = 1 := by
    ext r s
    rw [ip3] at hff hww huu hfw hfu hwu hwf huf huw
    fin_cases r <;> fin_cases s <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, M, Mt] <;> linarith
  have hMM' : Mt * M = 1 := mul_eq_one_comm.mp hMM
  have key (c d : Fin 3) : f c * f d + w c * w d + u c * u d = if c = d then 1 else 0 := by
    have e := congrFun (congrFun hMM' c) d
    simp only [Matrix.mul_apply, Fin.sum_univ_three, M, Mt, Matrix.of_apply,
      Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at e
    linarith
  have k00 := key 0 0
  have k01 := key 0 1
  have k02 := key 0 2
  have k10 := key 1 0
  have k11 := key 1 1
  have k12 := key 1 2
  have k20 := key 2 0
  have k21 := key 2 1
  have k22 := key 2 2
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false] at k00 k01 k02 k10 k11 k12 k20 k21 k22
  rw [ip3 a b, ip3 a f, ip3 b f, ip3 a w, ip3 b w, ip3 a u, ip3 b u]
  linear_combination (-(a 0 * b 0)) * k00 + (-(a 0 * b 1)) * k01 + (-(a 0 * b 2)) * k02 +
    (-(a 1 * b 0)) * k10 + (-(a 1 * b 1)) * k11 + (-(a 1 * b 2)) * k12 +
    (-(a 2 * b 0)) * k20 + (-(a 2 * b 1)) * k21 + (-(a 2 * b 2)) * k22

/-- Expansion of horizontal vectors in an orthonormal basis of the horizontal plane. -/
lemma expand_plane (c e0 e1 : E) (hc : ‖c‖ ≠ 0)
    (he0 : ⟪e0, e0⟫ = 1) (he1 : ⟪e1, e1⟫ = 1) (h01 : ⟪e0, e1⟫ = 0)
    (hc0 : ⟪c, e0⟫ = 0) (hc1 : ⟪c, e1⟫ = 0) (v : E) (hv : ⟪c, v⟫ = 0) :
    v = ⟪v, e0⟫ • e0 + ⟪v, e1⟫ • e1 := by
  let n : E := (‖c‖)⁻¹ • c
  have hn : ⟪n, n⟫ = 1 := by
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have hv0 : ⟪n, v⟫ = 0 := by
    rw [real_inner_smul_left, hv, mul_zero]
  have he0n : ⟪e0, n⟫ = 0 := by
    rw [real_inner_smul_right, real_inner_comm, hc0, mul_zero]
  have he1n : ⟪e1, n⟫ = 0 := by
    rw [real_inner_smul_right, real_inner_comm, hc1, mul_zero]
  let a := ⟪v, e0⟫
  let b := ⟪v, e1⟫
  let diff := v - a • e0 - b • e1
  have h10 : ⟪e1, e0⟫ = 0 := by rw [real_inner_comm, h01]
  have hd0 : ⟪diff, e0⟫ = 0 := by
    simp only [diff, a, b, inner_sub_left, real_inner_smul_left, he0, h10]
    ring
  have hd1 : ⟪diff, e1⟫ = 0 := by
    simp only [diff, a, b, inner_sub_left, real_inner_smul_left, h10, he1, h01]
    ring
  have hdn : ⟪diff, n⟫ = 0 := by
    have hvn : ⟪v, n⟫ = 0 := by rw [real_inner_comm]; exact hv0
    simp only [diff, a, b, inner_sub_left, real_inner_smul_left, hvn, he0n, he1n]
    ring
  have hself := parseval3 e0 e1 n he0 he1 hn h01 he0n he1n diff diff
  rw [hd0, hd1, hdn] at hself
  have hzero : diff = 0 := by
    have hnorm : ‖diff‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]; simpa using hself
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  have h1 : v - a • e0 = b • e1 := sub_eq_zero.mp hzero
  have h2 : v = b • e1 + a • e0 := sub_eq_iff_eq_add.mp h1
  have hL : ⟪b • e1 + a • e0, e0⟫ = a := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, h10, he0]
    ring
  have hR : ⟪b • e1 + a • e0, e1⟫ = b := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, he1, h01]
    ring
  rw [h2, hL, hR, add_comm]

lemma norm_sq_xyz (a b c : ℝ) : ‖xyz a b c‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ip3]
  simp only [xyz_apply0', xyz_apply1', xyz_apply2']
  ring

/-- There exists an orthonormal pair spanning `c⊥`. -/
theorem exists_orthonormal_plane (c : E) (h : ℝ) (hc : ‖c‖ ^ 2 = h) (hhpos : 0 < h) :
    ∃ e0 e1 : E, ⟪e0, e0⟫ = 1 ∧ ⟪e1, e1⟫ = 1 ∧ ⟪e0, e1⟫ = 0 ∧
      ⟪c, e0⟫ = 0 ∧ ⟪c, e1⟫ = 0 ∧
      ∀ v : E, ⟪c, v⟫ = 0 → v = ⟪v, e0⟫ • e0 + ⟪v, e1⟫ • e1 := by
  have hcnorm : 0 < ‖c‖ := by
    by_contra hle
    push Not at hle
    have h0 : ‖c‖ = 0 := le_antisymm hle (norm_nonneg c)
    rw [h0] at hc
    simp at hc
    linarith
  have hcne : ‖c‖ ≠ 0 := ne_of_gt hcnorm
  -- pick a nonzero vector `v` orthogonal to `c`
  let v : E :=
    if h0 : c 0 ≠ 0 then xyz (-(c 1)) (c 0) 0
    else if h1 : c 1 ≠ 0 then xyz (c 1) 0 0
    else xyz (c 2) 0 0
  have hvperp : ⟪c, v⟫ = 0 := by
    rw [ip3]
    simp only [v]
    split_ifs with h0 h1
    · simp only [xyz_apply0', xyz_apply1', xyz_apply2']; ring
    · simp only [xyz_apply0', xyz_apply1', xyz_apply2']
      have hc0 : c 0 = 0 := by
        by_contra h; exact h0 h
      rw [hc0]; ring
    · simp only [xyz_apply0', xyz_apply1', xyz_apply2']
      have hc0 : c 0 = 0 := by by_contra h; exact h0 h
      have hc1 : c 1 = 0 := by by_contra h; exact h1 h
      rw [hc0, hc1]; ring
  have hvnorm : 0 < ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ip3]
    simp only [v]
    split_ifs with h0 h1
    · simp only [xyz_apply0', xyz_apply1', xyz_apply2']
      nlinarith [sq_pos_of_ne_zero h0]
    · simp only [xyz_apply0', xyz_apply1', xyz_apply2']
      nlinarith [sq_pos_of_ne_zero h1]
    · simp only [xyz_apply0', xyz_apply1', xyz_apply2']
      have hc0 : c 0 = 0 := by by_contra h; exact h0 h
      have hc1 : c 1 = 0 := by by_contra h; exact h1 h
      have hc2 : c 2 ≠ 0 := by
        intro hc2
        have hzero : c = 0 := by ext i; fin_cases i <;> simp [hc0, hc1, hc2]
        rw [hzero] at hc
        simp at hc
        linarith
      nlinarith [sq_pos_of_ne_zero hc2]
  have hvne : ‖v‖ ≠ 0 := by
    intro h0; rw [h0] at hvnorm; simp at hvnorm
  let e0 : E := (‖v‖)⁻¹ • v
  have he0 : ⟪e0, e0⟫ = 1 := by
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hvne]
  have hc_e0 : ⟪c, e0⟫ = 0 := by
    rw [real_inner_smul_right, hvperp, mul_zero]
  let n : E := (‖c‖)⁻¹ • c
  have hn : ⟪n, n⟫ = 1 := by
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hcne]
  have hn_e0 : ⟪n, e0⟫ = 0 := by
    rw [real_inner_smul_left, hc_e0, mul_zero]
  have he0_n : ⟪e0, n⟫ = 0 := by rw [real_inner_comm]; exact hn_e0
  let e1 : E := cross3 n e0
  have he1 : ⟪e1, e1⟫ = 1 := cross3_self n e0 hn he0 hn_e0
  have he0e1 : ⟪e0, e1⟫ = 0 := by
    rw [real_inner_comm]; exact cross3_right n e0
  have hc_e1 : ⟪c, e1⟫ = 0 := by
    have h1 : ⟪n, e1⟫ = 0 := by
      rw [real_inner_comm]; exact cross3_left n e0
    have hc_eq : c = ‖c‖ • n := by
      simp only [n, smul_smul]
      rw [mul_inv_cancel₀ hcne, one_smul]
    rw [hc_eq, real_inner_smul_left, h1, mul_zero]
  refine ⟨e0, e1, he0, he1, he0e1, hc_e0, hc_e1, ?_⟩
  intro v' hv'
  exact expand_plane c e0 e1 hcne he0 he1 he0e1 hc_e0 hc_e1 v' hv'

/-! ## Horizontal flat vectors and the `Dval` coordinate identity -/

lemma flat4_perp_center (Y : Points 4) (i : Fin 3) : ⟪flat4 Y i, center4 Y⟫ = 0 := by
  unfold flat4
  rw [inner_sub_left, inner_smul_left]
  have hb : ⟪axis4 Y i, center4 Y⟫ = beta4 Y i := by
    rw [real_inner_comm]; rfl
  rw [hb, real_inner_self_eq_norm_sq]
  by_cases h0 : ‖center4 Y‖ ^ 2 = 0
  · have hc : center4 Y = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
    have hb0 : beta4 Y i = 0 := by rw [beta4, hc]; simp
    simp [h0, hb0]
  · have hne : ‖center4 Y‖ ≠ 0 := by
      intro hn; apply h0; rw [hn]; ring
    simp only [conj_trivial]
    field_simp [hne]
    ring

lemma flat4_inner_expand (Y : Points 4) (e0 e1 : E)
    (he0 : ⟪e0, e0⟫ = 1) (he1 : ⟪e1, e1⟫ = 1) (h01 : ⟪e0, e1⟫ = 0)
    (hexp : ∀ v : E, ⟪center4 Y, v⟫ = 0 →
      v = ⟪v, e0⟫ • e0 + ⟪v, e1⟫ • e1)
    (i j : Fin 3) :
    ⟪flat4 Y i, flat4 Y j⟫ =
      ⟪flat4 Y i, e0⟫ * ⟪flat4 Y j, e0⟫ + ⟪flat4 Y i, e1⟫ * ⟪flat4 Y j, e1⟫ := by
  have hi := hexp (flat4 Y i) (by rw [real_inner_comm]; exact flat4_perp_center Y i)
  have hj := hexp (flat4 Y j) (by rw [real_inner_comm]; exact flat4_perp_center Y j)
  have h10 : ⟪e1, e0⟫ = 0 := by rw [real_inner_comm, h01]
  conv_lhs => rw [hi, hj]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    he0, he1, h01, h10]
  ring

lemma lb_lc_la_sq (Y : Points 4) : lb Y ^ 2 + lc Y ^ 2 + la Y ^ 2 = lL Y := by
  simp only [lb, lc, la, lL, betaSum, beta4, Fin.sum_univ_three]

lemma lfg_eq (Y : Points 4) (h : ℝ) :
    lF (1 - h) Y - lG (1 - h) Y = lU Y - lV Y := by
  simp only [lF, lG, lU, lV]
  ring

/-- In an orthonormal horizontal basis, `Dval` is the squared trace-free part. -/
lemma Dval_coords_eq (Y : Points 4) (h : ℝ) (hh : ‖center4 Y‖ ^ 2 = h) (hhpos : 0 < h)
    (hn : ∀ i : Fin 4, ‖Y i‖ ^ 2 = 3)
    (hsum : lU Y + lV Y + lW Y = 2 + (1 - h))
    (e0 e1 : E)
    (he0 : ⟪e0, e0⟫ = 1) (he1 : ⟪e1, e1⟫ = 1) (h01 : ⟪e0, e1⟫ = 0)
    (hexp : ∀ v : E, ⟪center4 Y, v⟫ = 0 →
      v = ⟪v, e0⟫ • e0 + ⟪v, e1⟫ • e1) :
    Dval h Y =
      ((∑ i : Fin 3, ⟪flat4 Y i, e0⟫ ^ 2) - (∑ i : Fin 3, ⟪flat4 Y i, e1⟫ ^ 2)) ^ 2 +
        4 * (∑ i : Fin 3, ⟪flat4 Y i, e0⟫ * ⟪flat4 Y i, e1⟫) ^ 2 := by
  have hR00 := flat4_inner_diag0 Y h hh hhpos
  have hR11 := flat4_inner_diag1 Y h hh hhpos
  have hR22 := flat4_inner_diag2 Y h hh hhpos
  have hR01 := flat4_inner_01 Y h hh hhpos hn
  have hR02 := flat4_inner_02 Y h hh hhpos hn
  have hR12 := flat4_inner_12 Y h hh hhpos hn
  have hR10 := flat4_inner_10 Y h hh hhpos hn
  have hR20 := flat4_inner_20 Y h hh hhpos hn
  have hR21 := flat4_inner_21 Y h hh hhpos hn
  have hT := Tval_eq_trace Y h hhpos hsum (lb_lc_la_sq Y)
  have hsum2 : 2 * (∑ i : Fin 3, ∑ j : Fin 3, ⟪flat4 Y i, flat4 Y j⟫ ^ 2) -
      (∑ i : Fin 3, ⟪flat4 Y i, flat4 Y i⟫) ^ 2
    = 2 * (R00 h Y ^ 2 + R11 h Y ^ 2 + R22 h Y ^ 2
        + 2 * R01 h Y ^ 2 + 2 * R02 h Y ^ 2 + 2 * R12 h Y ^ 2) - Tval h Y ^ 2 := by
    rw [hT]
    simp only [Fin.sum_univ_three, hR00, hR11, hR22, hR01, hR02, hR12, hR10, hR20, hR21]
    ring
  rw [Dval_eq_2trR2 Y h hhpos hsum (lb_lc_la_sq Y) (lfg_eq Y h), ← hsum2]
  simp only [flat4_inner_expand Y e0 e1 he0 he1 h01 hexp]
  simp only [Fin.sum_univ_three]
  ring

/-- Cauchy--Schwarz for `Fin 3`. -/
lemma cs3 (X Y : Fin 3 → ℝ) :
    (∑ i, X i * Y i) ^ 2 ≤ (∑ i, X i ^ 2) * (∑ i, Y i ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3)) X Y
  simpa using h

/-- `Dval` bounds from M340.2 (`C_Y + C_Z = 2 I` on the horizontal plane). -/
theorem Dval_bounds_of_M340 (hM337 : M337) (hM340 : M340)
    {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hbest : bestLayers X Y Z h) (hd1 : 1 / 20 ≤ 1 - h) (hd2 : 1 - h ≤ 1 / 4) :
    0 ≤ Dval h Y ∧ Dval h Y ≤ 4 ∧ 0 ≤ Dval h Z ∧ Dval h Z ≤ 4 := by
  have hbest0 := hbest
  obtain ⟨hcap, hbh, hnorm, hsY, hsZ⟩ := hbest
  have hpos : 0 < h := by linarith
  have hhY : ‖center4 Y‖ ^ 2 = h := hnorm.2.1
  have hhZ : ‖center4 Z‖ ^ 2 = h := centerZ_norm_sq hnorm
  have hnY := Y_norm_sq_eq_three hcap hnorm
  have hnZ := Z_norm_sq_eq_three hcap hnorm
  obtain ⟨e0, e1, he0, he1, h01, hc0, hc1, hexpY⟩ :=
    exists_orthonormal_plane (center4 Y) h hhY hpos
  have hcZne : ‖center4 Z‖ ≠ 0 := by
    have h1 : 0 < ‖center4 Z‖ ^ 2 := by rw [hhZ]; exact hpos
    intro h0
    rw [h0] at h1
    simp at h1
  have hcZ0 : ⟪center4 Z, e0⟫ = 0 := by
    rw [hnorm.2.2, inner_neg_left, hc0, neg_zero]
  have hcZ1 : ⟪center4 Z, e1⟫ = 0 := by
    rw [hnorm.2.2, inner_neg_left, hc1, neg_zero]
  have hexpZ : ∀ v : E, ⟪center4 Z, v⟫ = 0 →
      v = ⟪v, e0⟫ • e0 + ⟪v, e1⟫ • e1 :=
    fun v hv => expand_plane (center4 Z) e0 e1 hcZne he0 he1 h01 hcZ0 hcZ1 v hv
  have hsumY := sum_lU_of_M337 hM337 hbest0
  have hsumZ := sum_lU_of_M337_Z hM337 hbest0
  have hDY := Dval_coords_eq Y h hhY hpos hnY hsumY e0 e1 he0 he1 h01 hexpY
  have hDZ := Dval_coords_eq Z h hhZ hpos hnZ hsumZ e0 e1 he0 he1 h01 hexpZ
  set A : ℝ := ∑ i : Fin 3, ⟪flat4 Y i, e0⟫ ^ 2 with hA
  set B : ℝ := ∑ i : Fin 3, ⟪flat4 Y i, e1⟫ ^ 2 with hB
  set D : ℝ := ∑ i : Fin 3, ⟪flat4 Y i, e0⟫ * ⟪flat4 Y i, e1⟫ with hD
  set A' : ℝ := ∑ i : Fin 3, ⟪flat4 Z i, e0⟫ ^ 2 with hA'
  set B' : ℝ := ∑ i : Fin 3, ⟪flat4 Z i, e1⟫ ^ 2 with hB'
  set D' : ℝ := ∑ i : Fin 3, ⟪flat4 Z i, e0⟫ * ⟪flat4 Z i, e1⟫ with hD'
  have hquad := (hM340 X Y Z h hbest0).2.1
  -- quadratic identities from M340.2
  have hAeq : A + A' = 2 := by
    have h := hquad e0 (by rw [real_inner_comm]; exact hc0)
    rw [Finset.sum_add_distrib] at h
    have hnorm1 : ‖e0‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq]; exact he0
    rw [hnorm1] at h
    simpa [A, A'] using h
  have hBeq : B + B' = 2 := by
    have h := hquad e1 (by rw [real_inner_comm]; exact hc1)
    rw [Finset.sum_add_distrib] at h
    have hnorm1 : ‖e1‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq]; exact he1
    rw [hnorm1] at h
    simpa [B, B'] using h
  have h10 : ⟪e1, e0⟫ = 0 := by rw [real_inner_comm, h01]
  have hce0 : ⟪e0, center4 Y⟫ = 0 := by rw [real_inner_comm]; exact hc0
  have hce1 : ⟪e1, center4 Y⟫ = 0 := by rw [real_inner_comm]; exact hc1
  have hv1 : ⟪e0 + e1, center4 Y⟫ = 0 := by
    rw [inner_add_left, hce0, hce1, add_zero]
  have hv2 : ⟪e0 - e1, center4 Y⟫ = 0 := by
    rw [inner_sub_left, hce0, hce1, sub_zero]
  have hplus := hquad (e0 + e1) hv1
  rw [Finset.sum_add_distrib] at hplus
  have hplus_norm : ‖e0 + e1‖ ^ 2 = 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      he0, he1, h01, h10]
    norm_num
  rw [hplus_norm] at hplus
  have hminus := hquad (e0 - e1) hv2
  rw [Finset.sum_add_distrib] at hminus
  have hminus_norm : ‖e0 - e1‖ ^ 2 = 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      he0, he1, h01, h10]
    norm_num
  rw [hminus_norm] at hminus
  have hexpand (v : E) (i : Fin 3) :
      ⟪flat4 Y i, v⟫ ^ 2 + ⟪flat4 Z i, v⟫ ^ 2 = ⟪flat4 Y i, v⟫ ^ 2 + ⟪flat4 Z i, v⟫ ^ 2 := rfl
  have hDsum : (∑ i : Fin 3, ⟪flat4 Y i, e0 + e1⟫ ^ 2) = A + 2 * D + B := by
    have h : ∀ i : Fin 3, ⟪flat4 Y i, e0 + e1⟫ ^ 2
        = ⟪flat4 Y i, e0⟫ ^ 2 + 2 * (⟪flat4 Y i, e0⟫ * ⟪flat4 Y i, e1⟫)
          + ⟪flat4 Y i, e1⟫ ^ 2 := by
      intro i
      rw [inner_add_right]
      ring
    simp only [h, Finset.sum_add_distrib, Finset.mul_sum, hA, hB, hD]
  have hDsum' : (∑ i : Fin 3, ⟪flat4 Z i, e0 + e1⟫ ^ 2) = A' + 2 * D' + B' := by
    have h : ∀ i : Fin 3, ⟪flat4 Z i, e0 + e1⟫ ^ 2
        = ⟪flat4 Z i, e0⟫ ^ 2 + 2 * (⟪flat4 Z i, e0⟫ * ⟪flat4 Z i, e1⟫)
          + ⟪flat4 Z i, e1⟫ ^ 2 := by
      intro i
      rw [inner_add_right]
      ring
    simp only [h, Finset.sum_add_distrib, Finset.mul_sum, hA', hB', hD']
  have hMsum : (∑ i : Fin 3, ⟪flat4 Y i, e0 - e1⟫ ^ 2) = A - 2 * D + B := by
    have h : ∀ i : Fin 3, ⟪flat4 Y i, e0 - e1⟫ ^ 2
        = ⟪flat4 Y i, e0⟫ ^ 2 - 2 * (⟪flat4 Y i, e0⟫ * ⟪flat4 Y i, e1⟫)
          + ⟪flat4 Y i, e1⟫ ^ 2 := by
      intro i
      rw [inner_sub_right]
      ring
    simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, hA, hB, hD]
  have hMsum' : (∑ i : Fin 3, ⟪flat4 Z i, e0 - e1⟫ ^ 2) = A' - 2 * D' + B' := by
    have h : ∀ i : Fin 3, ⟪flat4 Z i, e0 - e1⟫ ^ 2
        = ⟪flat4 Z i, e0⟫ ^ 2 - 2 * (⟪flat4 Z i, e0⟫ * ⟪flat4 Z i, e1⟫)
          + ⟪flat4 Z i, e1⟫ ^ 2 := by
      intro i
      rw [inner_sub_right]
      ring
    simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, hA', hB', hD']
  rw [hDsum, hDsum'] at hplus
  rw [hMsum, hMsum'] at hminus
  have hDrel : D + D' = 0 := by linarith
  have hAn : 0 ≤ A := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hBn : 0 ≤ B := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hA'n : 0 ≤ A' := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hB'n : 0 ≤ B' := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hcsY : D ^ 2 ≤ A * B := by
    have := cs3 (fun i : Fin 3 => ⟪flat4 Y i, e0⟫) (fun i : Fin 3 => ⟪flat4 Y i, e1⟫)
    simpa [A, B, D] using this
  have hcsZ : D' ^ 2 ≤ A' * B' := by
    have := cs3 (fun i : Fin 3 => ⟪flat4 Z i, e0⟫) (fun i : Fin 3 => ⟪flat4 Z i, e1⟫)
    simpa [A', B', D'] using this
  have htb := traceless_bound A B D A' B' D' hAeq hBeq hDrel hAn hBn hA'n hB'n hcsY hcsZ
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hDY]; linarith [htb.1]
  · rw [hDY]; linarith [htb.2]
  · rw [hDZ]
    exact (traceless_bound A' B' D' A B D (by linarith) (by linarith) (by linarith)
      hA'n hB'n hAn hBn hcsZ hcsY).1
  · rw [hDZ]
    exact (traceless_bound A' B' D' A B D (by linarith) (by linarith) (by linarith)
      hA'n hB'n hAn hBn hcsZ hcsY).2

/-! ## `mkLayR` projection lemmas -/

lemma mkLayR_L_eq (Y : Points 4) (h : ℝ) :
    (mkLayR (1 - h) h (lU Y) (lV Y) (lW Y) (lb Y) (lc Y) (la Y)).L = lL Y := by
  simp only [mkLayR, lL, betaSum, lb, lc, la, beta4, Fin.sum_univ_three]
  ring

lemma mkLayR_P_eq (Y : Points 4) (h : ℝ) :
    (mkLayR (1 - h) h (lU Y) (lV Y) (lW Y) (lb Y) (lc Y) (la Y)).P = Pval h Y := by
  simp only [mkLayR, Pval, lU, lV, lW, lb, lc, la, lL, betaSum, beta4, aLen,
    Fin.sum_univ_three]
  ring

lemma mkLayR_T_eq (Y : Points 4) (h : ℝ) :
    (mkLayR (1 - h) h (lU Y) (lV Y) (lW Y) (lb Y) (lc Y) (la Y)).T = Tval h Y := by
  simp only [mkLayR, Tval, lU, lV, lW, lb, lc, la, lL, betaSum, beta4, aLen,
    Fin.sum_univ_three]
  ring

lemma mkLayR_D_eq (Y : Points 4) (h : ℝ) :
    (mkLayR (1 - h) h (lU Y) (lV Y) (lW Y) (lb Y) (lc Y) (la Y)).D = Dval h Y := by
  simp only [mkLayR, Dval, deltaval, Tval, R00, R11, R22, R01, R02, R12, Pval,
    lU, lV, lW, lF, lG, lb, lc, la, lL, betaSum, beta4, aLen, Fin.sum_univ_three]
  ring

lemma mkLayR_R2_eq (Y : Points 4) (h : ℝ) :
    (mkLayR (1 - h) h (lU Y) (lV Y) (lW Y) (lb Y) (lc Y) (la Y)).R2
      = pval0 h Y ^ 2 + pval1 h Y ^ 2 + pval2 h Y ^ 2 := by
  simp only [mkLayR, pval0, pval1, pval2, lU, lV, lW, lb, lc, la, lL, betaSum, beta4, aLen,
    Fin.sum_univ_three]
  ring

lemma mkLayR_D_eq_chkZR (Y : Points 4) (h : ℝ) (hpos : 0 < h)
    (hsum : lU Y + lV Y + lW Y = 2 + (1 - h)) :
    (mkLayR (1 - h) h (lU Y) (lV Y) (lW Y) (lb Y) (lc Y) (la Y)).D
      = chkZR (1 - h) h (lU Y) (lV Y) (lW Y) (lb Y) (lc Y) (la Y)
        - 4 * Pval h Y / h := by
  rw [mkLayR_D_eq, Dval_eq_chkZ_sub Y h hpos.ne' hsum]
  have hlen := EcostR_eq_lengthDeviation Y h hsum
  have hL : lL Y = lb Y ^ 2 + lc Y ^ 2 + la Y ^ 2 := (lb_lc_la_sq Y).symm
  unfold chkZR ecostR
  have heq : EcostR (1 - h) Y =
      (3 * ((2 + (1 - h)) / 3 - lW Y) ^ 2 + (lU Y - lV Y) ^ 2) / 2 := by
    simp only [EcostR, lF, lG, lU, lV, lW]
    ring
  rw [← heq, hlen]
  have hLL : la Y ^ 2 + lb Y ^ 2 + lc Y ^ 2 = lL Y := by
    rw [show la Y ^ 2 + lb Y ^ 2 + lc Y ^ 2 = lb Y ^ 2 + lc Y ^ 2 + la Y ^ 2 by ring,
      lb_lc_la_sq]
  rw [hLL]
  ring

/-! ## The `R2` test inequality from adapted coordinates -/

lemma R2_test_of_M340 (hM337 : M337) (hM340 : M340) {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hbest : bestLayers X Y Z h)
    (hd1 : 1 / 20 ≤ 1 - h) (hd2 : 1 - h ≤ 1 / 4) :
    |2 * (mkLayR (1 - h) h (lU Y) (lV Y) (lW Y) (lb Y) (lc Y) (la Y)).R2
        - (mkLayR (1 - h) h (lU Y) (lV Y) (lW Y) (lb Y) (lc Y) (la Y)).T
          * (mkLayR (1 - h) h (lU Y) (lV Y) (lW Y) (lb Y) (lc Y) (la Y)).P|
      ≤ (mkLayR (1 - h) h (lU Y) (lV Y) (lW Y) (lb Y) (lc Y) (la Y)).P
        * Real.sqrt (mkLayR (1 - h) h (lU Y) (lV Y) (lW Y) (lb Y) (lc Y) (la Y)).D := by
  have hbest0 := hbest
  obtain ⟨hcap, hbh, hnorm, hsY, hsZ⟩ := hbest
  have hpos : 0 < h := by linarith
  have hhY : ‖center4 Y‖ ^ 2 = h := hnorm.2.1
  have hnY := Y_norm_sq_eq_three hcap hnorm
  have hsum := sum_lU_of_M337 hM337 hbest0
  obtain ⟨e0, e1, he0, he1, h01, hc0, hc1, hexpY⟩ :=
    exists_orthonormal_plane (center4 Y) h hhY hpos
  have hce0 : ⟪e0, center4 Y⟫ = 0 := by rw [real_inner_comm]; exact hc0
  have hce1 : ⟪e1, center4 Y⟫ = 0 := by rw [real_inner_comm]; exact hc1
  have h10 : ⟪e1, e0⟫ = 0 := by rw [real_inner_comm, h01]
  -- coordinates
  set u : ℝ := ⟪mixed4 Y, e0⟫ with hu
  set v : ℝ := ⟪mixed4 Y, e1⟫ with hv
  have hmix : mixed4 Y = u • e0 + v • e1 :=
    hexpY (mixed4 Y) (by
      rw [real_inner_comm]
      exact mixed4_inner_center Y (by rw [hhY]; exact hpos))
  have h0e := pval_eq_inner0 Y h hhY hpos hnY
  have h1e := pval_eq_inner1 Y h hhY hpos hnY
  have h2e := pval_eq_inner2 Y h hhY hpos hnY
  have hp0 : pval0 h Y = ⟪flat4 Y 0, e0⟫ * u + ⟪flat4 Y 0, e1⟫ * v := by
    rw [← h0e, hmix, inner_add_right, inner_smul_right, inner_smul_right]
    ring
  have hp1 : pval1 h Y = ⟪flat4 Y 1, e0⟫ * u + ⟪flat4 Y 1, e1⟫ * v := by
    rw [← h1e, hmix, inner_add_right, inner_smul_right, inner_smul_right]
    ring
  have hp2 : pval2 h Y = ⟪flat4 Y 2, e0⟫ * u + ⟪flat4 Y 2, e1⟫ * v := by
    rw [← h2e, hmix, inner_add_right, inner_smul_right, inner_smul_right]
    ring
  -- R2
  have hR2 : (mkLayR (1 - h) h (lU Y) (lV Y) (lW Y) (lb Y) (lc Y) (la Y)).R2
      = (∑ i : Fin 3, ⟪flat4 Y i, e0⟫ ^ 2) * u ^ 2
        + 2 * (∑ i : Fin 3, ⟪flat4 Y i, e0⟫ * ⟪flat4 Y i, e1⟫) * u * v
        + (∑ i : Fin 3, ⟪flat4 Y i, e1⟫ ^ 2) * v ^ 2 := by
    rw [mkLayR_R2_eq, hp0, hp1, hp2]
    simp only [Fin.sum_univ_three]
    ring
  -- P
  have hP : (mkLayR (1 - h) h (lU Y) (lV Y) (lW Y) (lb Y) (lc Y) (la Y)).P = u ^ 2 + v ^ 2 := by
    rw [mkLayR_P_eq]
    rw [← mixed4_norm_sq Y h hhY hpos hnY, ← real_inner_self_eq_norm_sq, hmix]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      he0, he1, h01, h10]
    ring
  -- T
  have hT : (mkLayR (1 - h) h (lU Y) (lV Y) (lW Y) (lb Y) (lc Y) (la Y)).T
      = (∑ i : Fin 3, ⟪flat4 Y i, e0⟫ ^ 2) + (∑ i : Fin 3, ⟪flat4 Y i, e1⟫ ^ 2) := by
    rw [mkLayR_T_eq, Tval_eq_trace Y h hpos hsum (lb_lc_la_sq Y)]
    have h00 := flat4_inner_diag0 Y h hhY hpos
    have h11 := flat4_inner_diag1 Y h hhY hpos
    have h22 := flat4_inner_diag2 Y h hhY hpos
    rw [← h00, ← h11, ← h22]
    simp only [flat4_inner_expand Y e0 e1 he0 he1 h01 hexpY, Fin.sum_univ_three]
    ring
  -- D
  have hD : (mkLayR (1 - h) h (lU Y) (lV Y) (lW Y) (lb Y) (lc Y) (la Y)).D
      = ((∑ i : Fin 3, ⟪flat4 Y i, e0⟫ ^ 2) - (∑ i : Fin 3, ⟪flat4 Y i, e1⟫ ^ 2)) ^ 2
        + 4 * (∑ i : Fin 3, ⟪flat4 Y i, e0⟫ * ⟪flat4 Y i, e1⟫) ^ 2 := by
    rw [mkLayR_D_eq]
    exact Dval_coords_eq Y h hhY hpos hnY hsum e0 e1 he0 he1 h01 hexpY
  -- algebra
  rw [hR2, hP, hT, hD]
  set A : ℝ := ∑ i : Fin 3, ⟪flat4 Y i, e0⟫ ^ 2 with hA
  set B : ℝ := ∑ i : Fin 3, ⟪flat4 Y i, e1⟫ ^ 2 with hB
  set D : ℝ := ∑ i : Fin 3, ⟪flat4 Y i, e0⟫ * ⟪flat4 Y i, e1⟫ with hDdef
  have htb := R2_test_bound A B D u v
  have hAnn : 0 ≤ A := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hBnn : 0 ≤ B := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hDnn : 0 ≤ (A - B) ^ 2 + 4 * D ^ 2 := by positivity
  have hPnn : 0 ≤ u ^ 2 + v ^ 2 := by positivity
  have hsq : (2 * (A * u ^ 2 + 2 * D * u * v + B * v ^ 2) - (A + B) * (u ^ 2 + v ^ 2)) ^ 2
      ≤ ((u ^ 2 + v ^ 2) * Real.sqrt ((A - B) ^ 2 + 4 * D ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hDnn]
    calc (2 * (A * u ^ 2 + 2 * D * u * v + B * v ^ 2)
          - (A + B) * (u ^ 2 + v ^ 2)) ^ 2
        ≤ ((A - B) ^ 2 + 4 * D ^ 2) * (u ^ 2 + v ^ 2) ^ 2 := htb
      _ = (u ^ 2 + v ^ 2) ^ 2 * ((A - B) ^ 2 + 4 * D ^ 2) := by ring
  have h := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (mul_nonneg hPnn (Real.sqrt_nonneg _))] at h

/-! ## From M336--M340 to `LayerGeomInv` and `PairGeomInv` -/

/-- Convert the interface `BasicInv` (same fields) into the checker one. -/
lemma toBasicInv {d H U V W b c a : ℝ}
    (h : Sphere.Proofs.M341FarInterface.BasicInv d H U V W b c a) :
    BasicInv d H U V W b c a :=
  ⟨h.hH, h.hHpos, h.hd0, h.hdhi, h.sum, h.hVU, h.hWV, h.hW0, h.hW34,
    h.hb0, h.hb14, h.ha0, h.ha58, h.hc38, h.h2b, h.h2c, h.h2a, h.ha2, h.hdet⟩

lemma deltaR_Y_eq (Y : Points 4) (h : ℝ) :
    deltaR (1 - h) h (lU Y) (lV Y) (lW Y) (lb Y) (lc Y) (la Y) = mdevDelta Y h := by
  simp only [deltaR, mdevDelta, ecostR, mdevE, mdevZ, mdevR, lU, lV, lW, lb, lc, la,
    lL, betaSum, beta4, aLen, Fin.sum_univ_three]
  ring

lemma ecostR_eq_EcostR (Y : Points 4) (h : ℝ) :
    ecostR (1 - h) (lU Y) (lV Y) (lW Y) = EcostR (1 - h) Y := by
  simp only [ecostR, EcostR, lF, lG, lU, lV, lW]
  ring

/-- One layer satisfies all real invariants consumed by `layCheck`/`oneStep`/
`chkSecondOne`, as a consequence of M336--M340. -/
theorem layerGeomInv_Y (hM337 : M337) (hM340 : M340)
    {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hbest : bestLayers X Y Z h) (hd1 : 1 / 20 ≤ 1 - h) (hd2 : 1 - h ≤ 1 / 4) :
    LayerGeomInv (1 - h) h (lU Y) (lV Y) (lW Y) (lb Y) (lc Y) (la Y) := by
  have hbest0 := hbest
  obtain ⟨hcap, hbh, hnorm, hsY, hsZ⟩ := hbest
  have hpos : 0 < h := by linarith
  have hhY : ‖center4 Y‖ ^ 2 = h := hnorm.2.1
  have hnY := Y_norm_sq_eq_three hcap hnorm
  have hsum := sum_lU_of_M337 hM337 hbest0
  have hLL : la Y ^ 2 + lb Y ^ 2 + lc Y ^ 2 = lL Y := by
    rw [show la Y ^ 2 + lb Y ^ 2 + lc Y ^ 2 = lb Y ^ 2 + lc Y ^ 2 + la Y ^ 2 by ring,
      lb_lc_la_sq]
  have hD := Dval_bounds_of_M340 hM337 hM340 hbest0 hd1 hd2
  have hb := layer_bounds hM337 hbest0 hd1 hd2
  obtain ⟨hsum', hVU, hWV, hW0, hb0, ha0, hg0, hgle, hgf, hf32, hW34,
    hpb, hpc, hpa, hident, hVident, hLs', hb14, hc38, ha58, ha2⟩ := hb
  have hZb := layer_Z_bounds hM337 hbest0 hd1 hd2
  refine ⟨toBasicInv (basicInv_Y hM337 hbest0 hd1 hd2), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- hR00
    have hfl := flat4_inner_diag0 Y h hhY hpos
    have hnn : 0 ≤ ⟪flat4 Y 0, flat4 Y 0⟫ := by
      rw [real_inner_self_eq_norm_sq]; exact sq_nonneg _
    have heq : R00 h Y = lU Y - lb Y ^ 2 / h := rfl
    linarith [hfl, hnn, heq]
  · -- hR11
    have hfl := flat4_inner_diag1 Y h hhY hpos
    have hnn : 0 ≤ ⟪flat4 Y 1, flat4 Y 1⟫ := by
      rw [real_inner_self_eq_norm_sq]; exact sq_nonneg _
    have heq : R11 h Y = lV Y - lc Y ^ 2 / h := rfl
    linarith [hfl, hnn, heq]
  · -- hR22
    have hfl := flat4_inner_diag2 Y h hhY hpos
    have hnn : 0 ≤ ⟪flat4 Y 2, flat4 Y 2⟫ := by
      rw [real_inner_self_eq_norm_sq]; exact sq_nonneg _
    have heq : R22 h Y = lW Y - la Y ^ 2 / h := rfl
    linarith [hfl, hnn, heq]
  · -- hq0
    have hq := qval0_nonneg hcap hnorm
    have heq : 1 - (1 - lU Y) ^ 2 - (la Y ^ 2 + lb Y ^ 2 + lc Y ^ 2) - lb Y ^ 2
        = qval0 Y := by
      simp only [qval0, lL, betaSum, beta4, lb, lc, la, Fin.sum_univ_three]; ring
    rw [heq]; exact hq
  · -- hq1
    have hq := qval1_nonneg hcap hnorm
    have heq : 1 - (1 - lV Y) ^ 2 - (la Y ^ 2 + lb Y ^ 2 + lc Y ^ 2) - lc Y ^ 2
        = qval1 Y := by
      simp only [qval1, lL, betaSum, beta4, lb, lc, la, Fin.sum_univ_three]; ring
    rw [heq]; exact hq
  · -- hq2
    have hq := qval2_nonneg hcap hnorm
    have heq : 1 - (1 - lW Y) ^ 2 - (la Y ^ 2 + lb Y ^ 2 + lc Y ^ 2) - la Y ^ 2
        = qval2 Y := by
      simp only [qval2, lL, betaSum, beta4, lb, lc, la, Fin.sum_univ_three]; ring
    rw [heq]; exact hq
  · -- hP0
    rw [mkLayR_P_eq]
    exact Pval_nonneg Y h hhY hpos hnY
  · -- hPle
    rw [mkLayR_P_eq, mkLayR_L_eq]
    exact Pval_le_two_L hM340 hbest0 hpos
  · -- hD0
    rw [mkLayR_D_eq]; exact hD.1
  · -- hDle
    rw [mkLayR_D_eq]; exact hD.2.1
  · -- hr0
    show 0 ≤ lU Y - lV Y
    exact sub_nonneg.mpr (by simpa [lU, lV] using hVU)
  · -- hr1
    show lU Y - lV Y ≤ 1
    have hlfg := lfg_eq Y h
    have h1 : lU Y - lV Y = lF (1 - h) Y - lG (1 - h) Y := hlfg.symm
    rw [h1]
    linarith
  · -- hZ0
    linarith [hZb.1]
  · -- hdelta0
    rw [deltaR_Y_eq, ← delta_eq_sum Y hsum]
    exact Finset.sum_nonneg fun i _ => delta_term_nonneg_of_M337 hM337 hbest0 i
  · -- hdelta_b
    rw [deltaR_Y_eq]
    simpa only [lU, lb] using delta_term_le_of_M337 hM337 hbest0 0
  · -- hdelta_c
    rw [deltaR_Y_eq]
    simpa only [lV, lc] using delta_term_le_of_M337 hM337 hbest0 1
  · -- hdelta_a
    rw [deltaR_Y_eq]
    simpa only [lW, la] using delta_term_le_of_M337 hM337 hbest0 2
  · -- hDchk
    rw [mkLayR_P_eq]
    exact mkLayR_D_eq_chkZR Y h hpos hsum
  · -- hR2test
    exact R2_test_of_M340 hM337 hM340 hbest0 hd1 hd2

theorem layerGeomInv_Z (hM337 : M337) (hM340 : M340)
    {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hbest : bestLayers X Y Z h) (hd1 : 1 / 20 ≤ 1 - h) (hd2 : 1 - h ≤ 1 / 4) :
    LayerGeomInv (1 - h) h (lU Z) (lV Z) (lW Z) (lb Z) (lc Z) (la Z) :=
  layerGeomInv_Y hM337 hM340 (bestLayers_exchange hbest) hd1 hd2

/-- Cross-layer real invariants consumed by `chkRound`, from M336--M340. -/
theorem pairGeomInv_of_bestLayers (hM337 : M337) (hM338 : M338)
    (hM340 : M340) {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hbest : bestLayers X Y Z h) (hle : betaSum Y ≤ betaSum Z)
    (hd1 : 1 / 20 ≤ 1 - h) (hd2 : 1 - h ≤ 1 / 4) :
    PairGeomInv (1 - h) h (lU Y) (lV Y) (lW Y) (lb Y) (lc Y) (la Y)
      (lU Z) (lV Z) (lW Z) (lb Z) (lc Z) (la Z) := by
  have hbest0 := hbest
  have hpos : 0 < h := by linarith
  have hsumY := sum_lU_of_M337 hM337 hbest0
  have hsumZ := sum_lU_of_M337_Z hM337 hbest0
  have hLLY : la Y ^ 2 + lb Y ^ 2 + lc Y ^ 2 = lL Y := by
    rw [show la Y ^ 2 + lb Y ^ 2 + lc Y ^ 2 = lb Y ^ 2 + lc Y ^ 2 + la Y ^ 2 by ring,
      lb_lc_la_sq]
  have hLLZ : la Z ^ 2 + lb Z ^ 2 + lc Z ^ 2 = lL Z := by
    rw [show la Z ^ 2 + lb Z ^ 2 + lc Z ^ 2 = lb Z ^ 2 + lc Z ^ 2 + la Z ^ 2 by ring,
      lb_lc_la_sq]
  have h2L := two_layer_bounds hM337 hM338 hbest0 hle hd1 hd2
  obtain ⟨hLsum, hLY, hLZ, hLY0, hLZ0⟩ := h2L
  have hbal := EcostR_balance hM337 hM338 hbest0 hd1 hd2
  refine ⟨layerGeomInv_Y hM337 hM340 hbest0 hd1 hd2,
    layerGeomInv_Y hM337 hM340 (bestLayers_exchange hbest0) hd1 hd2, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · -- hLsum
    rw [hLLY, hLLZ]
    exact hLsum
  · -- hLorder
    rw [hLLY, hLLZ]
    exact hle
  · -- hD_eq
    rw [mkLayR_D_eq, mkLayR_D_eq]
    exact Dval_eq_Z hM337 hM338 hM340 hbest0 hle hd1 hd2
  · -- hP_eq
    rw [mkLayR_P_eq, mkLayR_P_eq]
    exact Pval_eq_Pval_Z hM340 hbest0 hpos
  · -- hR2sum
    rw [mkLayR_R2_eq, mkLayR_R2_eq, mkLayR_P_eq]
    exact R2_sum_eq hM340 hbest0 hpos
  · -- hEge
    rw [ecostR_eq_EcostR Y h, ecostR_eq_EcostR Z h]
    have hb := EcostR_balance hM337 hM338 hbest0 hd1 hd2
    linarith
  · -- hEbal
    rw [ecostR_eq_EcostR Y h, ecostR_eq_EcostR Z h]
    have hb := EcostR_balance hM337 hM338 hbest0 hd1 hd2
    have hLY' : lL Y = betaSum Y := rfl
    linarith [hb, hLsum, hLY']

end Sphere.Work.M341.Far.ChkSound
