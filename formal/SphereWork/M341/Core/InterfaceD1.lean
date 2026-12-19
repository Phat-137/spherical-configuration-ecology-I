-- Adapted by inertia42 from rofmulc18k, #875, CC BY-NC 4.0.
-- Source at c252f461427af084ff1fab56f4d4961810c2d68f
-- formal/SphereWork/M342/Canon/InterfaceD1.lean
-- Far-domain version with independent modules and declarations. See LICENSE and NOTICE.md.
import SphereTasks.Part3
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

noncomputable section
open scoped RealInnerProductSpace BigOperators

namespace Sphere.Proofs
open Sphere
open Sphere.Tasks

namespace M341FarInterface

/-! ## Finite-sum inner product helpers -/

lemma inner_eq_sum_fin3 (x y : E) : ⟪x, y⟫ = ∑ a : Fin 3, x a * y a := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

lemma norm_sq_eq_sum_fin3 (x : E) : ‖x‖ ^ 2 = ∑ a : Fin 3, x a * x a := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum_fin3]

lemma expansion_eq4 (Y : Points 4) (i : Fin 4) :
    Y i = center4 Y + ∑ a : Fin 3, signs4 i a • axis4 Y a := by
  unfold center4 axis4
  simp only [Fin.sum_univ_three, Fin.sum_univ_four, signs4, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
  fin_cases i <;> ext d <;> simp <;> ring

@[simp] lemma s00 : signs4 0 0 = (1:ℝ) := rfl
@[simp] lemma s01 : signs4 0 1 = (1:ℝ) := rfl
@[simp] lemma s02 : signs4 0 2 = (1:ℝ) := rfl
@[simp] lemma s10 : signs4 1 0 = (1:ℝ) := rfl
@[simp] lemma s11 : signs4 1 1 = (-1:ℝ) := rfl
@[simp] lemma s12 : signs4 1 2 = (-1:ℝ) := rfl
@[simp] lemma s20 : signs4 2 0 = (-1:ℝ) := rfl
@[simp] lemma s21 : signs4 2 1 = (1:ℝ) := rfl
@[simp] lemma s22 : signs4 2 2 = (-1:ℝ) := rfl
@[simp] lemma s30 : signs4 3 0 = (-1:ℝ) := rfl
@[simp] lemma s31 : signs4 3 1 = (-1:ℝ) := rfl
@[simp] lemma s32 : signs4 3 2 = (1:ℝ) := rfl

lemma signs4_dot (i j : Fin 4) :
    ∑ a : Fin 3, signs4 i a * signs4 j a = if i = j then 3 else -1 := by
  fin_cases i <;> fin_cases j <;> norm_num [signs4, Fin.sum_univ_three]

lemma signs4_sum_col (a b : Fin 3) :
    ∑ i : Fin 4, signs4 i a * signs4 i b = if a = b then 4 else 0 := by
  fin_cases a <;> fin_cases b <;> norm_num [signs4, Fin.sum_univ_four]

lemma norm_expand (Y : Points 4) (i : Fin 4) :
    ‖Y i‖ ^ 2 = ‖center4 Y‖ ^ 2 + 2 * ∑ a : Fin 3, signs4 i a * beta4 Y a +
      ∑ a : Fin 3, ∑ b : Fin 3, signs4 i a * signs4 i b * ⟪axis4 Y a, axis4 Y b⟫ := by
  rw [← real_inner_self_eq_norm_sq, expansion_eq4 Y i]
  simp only [inner_add_left, inner_add_right, inner_sum, sum_inner, inner_smul_left,
    inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq]
  have h1 : (∑ x : Fin 3, signs4 i x * ⟪axis4 Y x, center4 Y⟫) =
      ∑ x : Fin 3, signs4 i x * beta4 Y x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [real_inner_comm]; rfl
  rw [h1]
  have expand_sum : ∀ x : Fin 3, signs4 i x * (⟪center4 Y, axis4 Y x⟫ +
      ∑ x_1 : Fin 3, signs4 i x_1 * ⟪axis4 Y x_1, axis4 Y x⟫) =
      signs4 i x * beta4 Y x +
      ∑ x_1 : Fin 3, signs4 i x * signs4 i x_1 * ⟪axis4 Y x, axis4 Y x_1⟫ := by
    intro x
    rw [mul_add]
    have hb : signs4 i x * ⟪center4 Y, axis4 Y x⟫ = signs4 i x * beta4 Y x := rfl
    rw [hb, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [real_inner_comm (axis4 Y x) (axis4 Y y)]
    ring
  simp_rw [expand_sum]
  rw [Finset.sum_add_distrib]
  ring

lemma ax_h0 {Y : Points 4} (hn : ∀ i : Fin 4, ‖Y i‖ ^ 2 = 3) :
    ‖center4 Y‖ ^ 2 + 2 * ∑ a : Fin 3, signs4 0 a * beta4 Y a +
        ∑ a : Fin 3, ∑ b : Fin 3, signs4 0 a * signs4 0 b * ⟪axis4 Y a, axis4 Y b⟫ = 3 := by
  rw [← norm_expand Y 0, hn 0]
lemma ax_h1 {Y : Points 4} (hn : ∀ i : Fin 4, ‖Y i‖ ^ 2 = 3) :
    ‖center4 Y‖ ^ 2 + 2 * ∑ a : Fin 3, signs4 1 a * beta4 Y a +
        ∑ a : Fin 3, ∑ b : Fin 3, signs4 1 a * signs4 1 b * ⟪axis4 Y a, axis4 Y b⟫ = 3 := by
  rw [← norm_expand Y 1, hn 1]
lemma ax_h2 {Y : Points 4} (hn : ∀ i : Fin 4, ‖Y i‖ ^ 2 = 3) :
    ‖center4 Y‖ ^ 2 + 2 * ∑ a : Fin 3, signs4 2 a * beta4 Y a +
        ∑ a : Fin 3, ∑ b : Fin 3, signs4 2 a * signs4 2 b * ⟪axis4 Y a, axis4 Y b⟫ = 3 := by
  rw [← norm_expand Y 2, hn 2]
lemma ax_h3 {Y : Points 4} (hn : ∀ i : Fin 4, ‖Y i‖ ^ 2 = 3) :
    ‖center4 Y‖ ^ 2 + 2 * ∑ a : Fin 3, signs4 3 a * beta4 Y a +
        ∑ a : Fin 3, ∑ b : Fin 3, signs4 3 a * signs4 3 b * ⟪axis4 Y a, axis4 Y b⟫ = 3 := by
  rw [← norm_expand Y 3, hn 3]

lemma axis_inner_01 {Y : Points 4} (hn : ∀ i : Fin 4, ‖Y i‖ ^ 2 = 3) :
    ⟪axis4 Y 1, axis4 Y 2⟫ = -beta4 Y 0 := by
  have h0 := ax_h0 hn; have h1 := ax_h1 hn; have h2 := ax_h2 hn; have h3 := ax_h3 hn
  simp only [Fin.sum_univ_three, beta4, s00, s01, s02, s10, s11, s12, s20, s21, s22,
    s30, s31, s32] at h0 h1 h2 h3 ⊢
  ring_nf at h0 h1 h2 h3 ⊢
  rw [real_inner_comm (axis4 Y 0) (axis4 Y 1), real_inner_comm (axis4 Y 0) (axis4 Y 2),
      real_inner_comm (axis4 Y 1) (axis4 Y 2)] at h0 h1 h2 h3
  linarith [h0, h1, h2, h3]

lemma axis_inner_02 {Y : Points 4} (hn : ∀ i : Fin 4, ‖Y i‖ ^ 2 = 3) :
    ⟪axis4 Y 0, axis4 Y 2⟫ = -beta4 Y 1 := by
  have h0 := ax_h0 hn; have h1 := ax_h1 hn; have h2 := ax_h2 hn; have h3 := ax_h3 hn
  simp only [Fin.sum_univ_three, beta4, s00, s01, s02, s10, s11, s12, s20, s21, s22,
    s30, s31, s32] at h0 h1 h2 h3 ⊢
  ring_nf at h0 h1 h2 h3 ⊢
  rw [real_inner_comm (axis4 Y 0) (axis4 Y 1), real_inner_comm (axis4 Y 0) (axis4 Y 2),
      real_inner_comm (axis4 Y 1) (axis4 Y 2)] at h0 h1 h2 h3
  linarith [h0, h1, h2, h3]

lemma axis_inner_12 {Y : Points 4} (hn : ∀ i : Fin 4, ‖Y i‖ ^ 2 = 3) :
    ⟪axis4 Y 0, axis4 Y 1⟫ = -beta4 Y 2 := by
  have h0 := ax_h0 hn; have h1 := ax_h1 hn; have h2 := ax_h2 hn; have h3 := ax_h3 hn
  simp only [Fin.sum_univ_three, beta4, s00, s01, s02, s10, s11, s12, s20, s21, s22,
    s30, s31, s32] at h0 h1 h2 h3 ⊢
  ring_nf at h0 h1 h2 h3 ⊢
  rw [real_inner_comm (axis4 Y 0) (axis4 Y 1), real_inner_comm (axis4 Y 0) (axis4 Y 2),
      real_inner_comm (axis4 Y 1) (axis4 Y 2)] at h0 h1 h2 h3
  linarith [h0, h1, h2, h3]

lemma axis_inner_eq {Y : Points 4} (hn : ∀ i : Fin 4, ‖Y i‖ ^ 2 = 3)
    (i j k : Fin 3) (hij : j ≠ k) (hik : i ≠ k) (hji : i ≠ j) :
    ⟪axis4 Y j, axis4 Y k⟫ = -beta4 Y i := by
  have h1 := axis_inner_01 hn
  have h2 := axis_inner_02 hn
  have h3 := axis_inner_12 hn
  fin_cases i <;> fin_cases j <;> fin_cases k
  all_goals try (exact absurd rfl hij)
  all_goals try (exact absurd rfl hik)
  all_goals try (exact absurd rfl hji)
  · exact h1
  · rw [real_inner_comm]; exact h1
  · exact h2
  · rw [real_inner_comm]; exact h2
  · exact h3
  · rw [real_inner_comm]; exact h3

lemma Y_norm_sq_eq_three {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hcap : capped8 X) (hnorm : normalizedFour X Y Z h) :
    ∀ i : Fin 4, ‖Y i‖ ^ 2 = 3 := by
  obtain ⟨⟨σ, hy, hz⟩, _, _⟩ := hnorm
  intro i
  rw [hy i, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 3),
    mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), hcap.1.1.2 _, one_pow, mul_one]

lemma Z_norm_sq_eq_three {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hcap : capped8 X) (hnorm : normalizedFour X Y Z h) :
    ∀ i : Fin 4, ‖Z i‖ ^ 2 = 3 := by
  obtain ⟨⟨σ, hy, hz⟩, _, _⟩ := hnorm
  intro i
  rw [hz i, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 3),
    mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), hcap.1.1.2 _, one_pow, mul_one]

/-! ## Frame identity and total beta sum (without importing M307) -/

lemma design2_inner_sq (X : Points 8) (hD : Design2 X) (w : E) :
    ∑ i : Fin 8, ⟪w, X i⟫ ^ 2 = (8 / 3 : ℝ) * ‖w‖ ^ 2 := by
  have hframe := hD.2
  have hw : ∀ i : Fin 8, ⟪w, X i⟫ = ∑ a : Fin 3, w a * X i a := by
    intro i; exact inner_eq_sum_fin3 w (X i)
  simp_rw [hw]
  calc
    ∑ i : Fin 8, (∑ a : Fin 3, w a * X i a) ^ 2
        = ∑ i : Fin 8, ∑ a : Fin 3, ∑ b : Fin 3,
            (w a * X i a) * (w b * X i b) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
    _ = ∑ a : Fin 3, ∑ b : Fin 3,
            w a * w b * (∑ i : Fin 8, X i a * X i b) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
    _ = ∑ a : Fin 3, ∑ b : Fin 3,
            w a * w b * (if a = b then (8 / 3 : ℝ) else 0) := by
          simp_rw [hframe]
    _ = (8 / 3 : ℝ) * ∑ a : Fin 3, (w a * w a) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single a]
          · simp only [↓reduceIte]; ring
          · intro b _ hba; simp [hba.symm]
          · intro ha; exact absurd (Finset.mem_univ a) ha
    _ = (8 / 3 : ℝ) * ‖w‖ ^ 2 := by
          rw [norm_sq_eq_sum_fin3]

lemma layer_inner_sq (Y : Points 4) (w : E) :
    ∑ i : Fin 4, ⟪w, Y i⟫ ^ 2
      = 4 * ⟪w, center4 Y⟫ ^ 2 + 4 * ∑ a : Fin 3, ⟪w, axis4 Y a⟫ ^ 2 := by
  have hinner : ∀ i : Fin 4, ⟪w, Y i⟫ =
      ⟪w, center4 Y⟫ + ∑ a : Fin 3, signs4 i a * ⟪w, axis4 Y a⟫ := by
    intro i
    rw [expansion_eq4 Y i]
    simp [inner_add_right, inner_sum, inner_smul_right]
  simp_rw [hinner]
  simp only [Fin.sum_univ_four, Fin.sum_univ_three]
  norm_num [signs4]
  ring

lemma sum_fin8_split (f : Fin 8 → ℝ) :
    ∑ i : Fin 8, f i =
      (∑ i : Fin 4, f (Fin.castAdd 4 i)) + (∑ i : Fin 4, f (Fin.natAdd 4 i)) := by
  simp [Fin.sum_univ_eight, Fin.sum_univ_four]
  ring

lemma scaled_layer_inner_sq (X : Points 8) (Y : Points 4)
    (σ : Equiv.Perm (Fin 8))
    (hσ : ∀ i : Fin 4, Y i = Real.sqrt 3 • X (σ (Fin.castAdd 4 i))) (w : E) :
    ∑ i : Fin 4, ⟪w, Y i⟫ ^ 2 =
      3 * ∑ i : Fin 4, ⟪w, X (σ (Fin.castAdd 4 i))⟫ ^ 2 := by
  have hterm : ∀ i : Fin 4, ⟪w, Y i⟫ ^ 2 =
      3 * ⟪w, X (σ (Fin.castAdd 4 i))⟫ ^ 2 := by
    intro i
    rw [hσ i, inner_smul_right, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  simp_rw [hterm]
  rw [Finset.mul_sum]

lemma scaled_layer_inner_sq_nat (X : Points 8) (Z : Points 4)
    (σ : Equiv.Perm (Fin 8))
    (hσ : ∀ i : Fin 4, Z i = Real.sqrt 3 • X (σ (Fin.natAdd 4 i))) (w : E) :
    ∑ i : Fin 4, ⟪w, Z i⟫ ^ 2 =
      3 * ∑ i : Fin 4, ⟪w, X (σ (Fin.natAdd 4 i))⟫ ^ 2 := by
  have hterm : ∀ i : Fin 4, ⟪w, Z i⟫ ^ 2 =
      3 * ⟪w, X (σ (Fin.natAdd 4 i))⟫ ^ 2 := by
    intro i
    rw [hσ i, inner_smul_right, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  simp_rw [hterm]
  rw [Finset.mul_sum]

lemma frame_identity (X : Points 8) (Y Z : Points 4) (h : ℝ)
    (hcap : capped8 X) (hnorm4 : normalizedFour X Y Z h) (w : E) :
    2 * ⟪w, center4 Y⟫ ^ 2 + (∑ a : Fin 3, ⟪w, axis4 Y a⟫ ^ 2) +
      (∑ b : Fin 3, ⟪w, axis4 Z b⟫ ^ 2) = 2 * ‖w‖ ^ 2 := by
  rcases hnorm4 with ⟨⟨σ, hσY, hσZ⟩, hcY, hcZ⟩
  have hD : Design2 X := hcap.1.2
  have hdesign := design2_inner_sq X hD w
  have hY := scaled_layer_inner_sq X Y σ hσY w
  have hZ := scaled_layer_inner_sq_nat X Z σ hσZ w
  have htot : ∑ i : Fin 8, ⟪w, X i⟫ ^ 2 =
      (∑ i : Fin 4, ⟪w, X (σ (Fin.castAdd 4 i))⟫ ^ 2) +
        (∑ i : Fin 4, ⟪w, X (σ (Fin.natAdd 4 i))⟫ ^ 2) := by
    calc
      ∑ i : Fin 8, ⟪w, X i⟫ ^ 2
          = ∑ i : Fin 8, ⟪w, X (σ i)⟫ ^ 2 := by
            simpa using (Equiv.sum_comp σ (fun i : Fin 8 => ⟪w, X i⟫ ^ 2)).symm
      _ = _ := sum_fin8_split (fun i : Fin 8 => ⟪w, X (σ i)⟫ ^ 2)
  have hYl := layer_inner_sq Y w
  have hZl := layer_inner_sq Z w
  have hZc : ⟪w, center4 Z⟫ = -⟪w, center4 Y⟫ := by
    rw [hcZ, inner_neg_right]
  have hsum : (∑ i : Fin 4, ⟪w, Y i⟫ ^ 2) + (∑ i : Fin 4, ⟪w, Z i⟫ ^ 2)
      = 8 * ‖w‖ ^ 2 := by
    calc
      (∑ i : Fin 4, ⟪w, Y i⟫ ^ 2) + (∑ i : Fin 4, ⟪w, Z i⟫ ^ 2)
          = 3 * (∑ i : Fin 4, ⟪w, X (σ (Fin.castAdd 4 i))⟫ ^ 2)
              + 3 * (∑ i : Fin 4, ⟪w, X (σ (Fin.natAdd 4 i))⟫ ^ 2) := by
            rw [hY, hZ]
      _ = 3 * ((∑ i : Fin 4, ⟪w, X (σ (Fin.castAdd 4 i))⟫ ^ 2)
              + (∑ i : Fin 4, ⟪w, X (σ (Fin.natAdd 4 i))⟫ ^ 2)) := by ring
      _ = 3 * (∑ i : Fin 8, ⟪w, X i⟫ ^ 2) := by rw [← htot]
      _ = 8 * ‖w‖ ^ 2 := by
            rw [hdesign]; ring
  have hZl' : ∑ i : Fin 4, ⟪w, Z i⟫ ^ 2 =
      4 * ⟪w, center4 Y⟫ ^ 2 + 4 * ∑ b : Fin 3, ⟪w, axis4 Z b⟫ ^ 2 := by
    rw [hZl, hZc]
    ring
  nlinarith [hsum, hYl, hZl']

lemma betaSum_total (X : Points 8) (Y Z : Points 4) (h : ℝ)
    (hcap : capped8 X) (hnorm4 : normalizedFour X Y Z h) :
    betaSum Y + betaSum Z = 2 * (1 - h) * h := by
  rcases hnorm4 with ⟨⟨σ, hσY, hσZ⟩, hcY, hcZ⟩
  have hf := frame_identity X Y Z h hcap ⟨⟨σ, hσY, hσZ⟩, hcY, hcZ⟩ (center4 Y)
  have hbY : (∑ a : Fin 3, ⟪center4 Y, axis4 Y a⟫ ^ 2) = betaSum Y := rfl
  have hbZ : (∑ b : Fin 3, ⟪center4 Y, axis4 Z b⟫ ^ 2) = betaSum Z := by
    unfold betaSum beta4
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hcZ, inner_neg_left]
    ring
  have hcc : ⟪center4 Y, center4 Y⟫ = h := by
    rw [real_inner_self_eq_norm_sq, hcY]
  rw [hbY, hbZ, hcc] at hf
  nlinarith [hf]


/-! ## Layer exchange and local normal coordinates -/

def lU (Y : Points 4) : ℝ := aLen Y 0
def lV (Y : Points 4) : ℝ := aLen Y 1
def lW (Y : Points 4) : ℝ := aLen Y 2
def lb (Y : Points 4) : ℝ := beta4 Y 0
def lc (Y : Points 4) : ℝ := beta4 Y 1
def la (Y : Points 4) : ℝ := beta4 Y 2
def lL (Y : Points 4) : ℝ := betaSum Y
def lG (d : ℝ) (Y : Points 4) : ℝ := 1 + d - lU Y
def lF (d : ℝ) (Y : Points 4) : ℝ := 1 + d - lV Y

lemma normalizedFour_exchange {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hl : normalizedFour X Y Z h) : normalizedFour X Z Y h := by
  obtain ⟨⟨σ, hy, hz⟩, hh, hc⟩ := hl
  let ρ : Equiv.Perm (Fin 8) :=
    (finSumFinEquiv (m := 4) (n := 4)).symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv)
  refine ⟨⟨ρ.trans σ, ?_, ?_⟩, by rwa [hc, norm_neg], by rw [hc, neg_neg]⟩
  · intro i
    dsimp only [ρ, Equiv.trans_apply]
    rw [finSumFinEquiv_symm_apply_castAdd]
    exact hz i
  · intro i
    dsimp only [ρ, Equiv.trans_apply]
    rw [finSumFinEquiv_symm_apply_natAdd]
    exact hy i

lemma bestLayers_exchange {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hb : bestLayers X Y Z h) : bestLayers X Z Y h := by
  obtain ⟨hcap, hbh, hnorm, hy, hz⟩ := hb
  exact ⟨hcap, hbh, normalizedFour_exchange hnorm, hz, hy⟩

lemma flat4_norm_sq (Y : Points 4) (i : Fin 3) (hh : ‖center4 Y‖ ^ 2 ≠ 0) :
    ‖flat4 Y i‖ ^ 2 = aLen Y i - beta4 Y i ^ 2 / ‖center4 Y‖ ^ 2 := by
  unfold flat4
  rw [norm_sub_sq_real]
  have h1 : ⟪axis4 Y i, (beta4 Y i / ‖center4 Y‖ ^ 2) • center4 Y⟫ =
      beta4 Y i ^ 2 / ‖center4 Y‖ ^ 2 := by
    rw [inner_smul_right, beta4, real_inner_comm (center4 Y) (axis4 Y i)]
    have hpos : 0 < ‖center4 Y‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hh)
    field_simp [hpos.ne']
  have hpos : 0 < ‖center4 Y‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hh)
  have h2 : ‖(beta4 Y i / ‖center4 Y‖ ^ 2) • center4 Y‖ ^ 2 =
      beta4 Y i ^ 2 / ‖center4 Y‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow]
    field_simp [hpos.ne']
  rw [h1, h2]
  simp only [aLen]
  ring


lemma layer_bounds (hM337 : M337) {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hbest : bestLayers X Y Z h) (hd1 : 1/20 ≤ 1 - h) (hd2 : 1 - h ≤ 1/4) :
    lU Y + lV Y + lW Y = 2 + (1 - h) ∧
    lV Y ≤ lU Y ∧ lW Y ≤ lV Y ∧ 0 ≤ lW Y ∧
    0 ≤ lb Y ∧ 0 ≤ la Y ∧
    0 ≤ lG (1 - h) Y ∧ lG (1 - h) Y ≤ 1/2 ∧ lG (1 - h) Y ≤ lF (1 - h) Y ∧
    lF (1 - h) Y ≤ 3/4 ∧
    lW Y ≤ 3/4 ∧
    2 * lb Y ≤ lG (1 - h) Y ∧ 2 * |lc Y| ≤ lF (1 - h) Y ∧
    2 * la Y ≤ 1 + (1 - h) - lW Y ∧
    lF (1 - h) Y + lG (1 - h) Y - lW Y = 1 - h ∧
    lV Y = 1 + lG (1 - h) Y - lW Y ∧
    lb Y ^ 2 + lc Y ^ 2 + la Y ^ 2 = lL Y ∧
    lb Y ≤ 1/4 ∧ |lc Y| ≤ 3/8 ∧ la Y ≤ 5/8 ∧
    la Y ^ 2 ≤ lW Y * h := by
  simp only [lG, lF, lU, lV, lW, lb, lc, la]
  have h337 := hM337 X Y Z h hbest
  dsimp only at h337
  obtain ⟨hsum, hpairs, hdet⟩ := h337
  obtain ⟨hcap, hbh, hnorm, hsY, hsZ⟩ := hbest
  have hUV : aLen Y 1 ≤ aLen Y 0 := hsY.1 (by decide : (0 : Fin 3) ≤ 1)
  have hVW : aLen Y 2 ≤ aLen Y 1 := hsY.1 (by decide : (1 : Fin 3) ≤ 2)
  have hW0 : 0 ≤ aLen Y 2 := by unfold aLen; exact sq_nonneg _
  have hb0 : 0 ≤ beta4 Y 0 := hsY.2.1
  have ha0 : 0 ≤ beta4 Y 2 := hsY.2.2
  have hpb : 2 * beta4 Y 0 ≤ 1 + (1 - h) - aLen Y 0 := by
    have h := hpairs 0
    rw [abs_of_nonneg hb0] at h
    linarith
  have hpc : 2 * |beta4 Y 1| ≤ 1 + (1 - h) - aLen Y 1 := by
    have h := hpairs 1
    linarith
  have hpa : 2 * beta4 Y 2 ≤ 1 + (1 - h) - aLen Y 2 := by
    have h := hpairs 2
    rw [abs_of_nonneg ha0] at h
    linarith
  have hsum' : aLen Y 0 + aLen Y 1 + aLen Y 2 = 2 + (1 - h) := by
    linarith
  have hUge : (2 + (1 - h)) / 3 ≤ aLen Y 0 := by linarith
  have hW34 : aLen Y 2 ≤ 3 / 4 := by linarith
  have hg0 : 0 ≤ 1 + (1 - h) - aLen Y 0 := by linarith
  have hgle : 1 + (1 - h) - aLen Y 0 ≤ 1 / 2 := by linarith
  have hgf : 1 + (1 - h) - aLen Y 0 ≤ 1 + (1 - h) - aLen Y 1 := by linarith
  have hf32 : 1 + (1 - h) - aLen Y 1 ≤ 3 / 4 := by linarith
  have hident : (1 + (1 - h) - aLen Y 1) + (1 + (1 - h) - aLen Y 0) - aLen Y 2
      = 1 - h := by linarith
  have hVident : aLen Y 1 = 1 + (1 + (1 - h) - aLen Y 0) - aLen Y 2 := by linarith
  have hLs : beta4 Y 0 ^ 2 + beta4 Y 1 ^ 2 + beta4 Y 2 ^ 2 = betaSum Y := by
    unfold betaSum
    simp only [Fin.sum_univ_three]
  have hb14 : beta4 Y 0 ≤ 1 / 4 := by linarith
  have hc38 : |beta4 Y 1| ≤ 3 / 8 := by linarith
  have ha58 : beta4 Y 2 ≤ 5 / 8 := by linarith
  have ha2 : beta4 Y 2 ^ 2 ≤ aLen Y 2 * h := by
    have hhpos : 0 < h := by linarith
    have hhc : ‖center4 Y‖ ^ 2 = h := hnorm.2.1
    have hflat := flat4_norm_sq Y 2 (by rw [hhc]; exact hhpos.ne')
    have hnn : 0 ≤ ‖flat4 Y 2‖ ^ 2 := sq_nonneg _
    rw [hflat, hhc] at hnn
    have hmul := mul_nonneg hhpos.le hnn
    field_simp [hhpos.ne'] at hmul
    linarith
  exact ⟨hsum', hUV, hVW, hW0, hb0, ha0, hg0, hgle, hgf, hf32, hW34,
    hpb, hpc, hpa, hident, hVident, hLs, hb14, hc38, ha58, ha2⟩


/-! ## Two-layer coupling and the four closed root boxes -/

lemma betaSum_nonneg (Y : Points 4) : 0 ≤ betaSum Y := by
  unfold betaSum
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

lemma betaSum_eq (Y : Points 4) :
    betaSum Y = beta4 Y 0 ^ 2 + beta4 Y 1 ^ 2 + beta4 Y 2 ^ 2 := by
  unfold betaSum
  simp only [Fin.sum_univ_three]

lemma two_layer_bounds (hM337 : M337) (hM338 : M338)
    {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hbest : bestLayers X Y Z h) (hle : betaSum Y ≤ betaSum Z)
    (hd1 : 1/20 ≤ 1 - h) (hd2 : 1 - h ≤ 1/4) :
    betaSum Y + betaSum Z = 2 * (1 - h) * h ∧
    betaSum Y ≤ (1 - h) * h ∧ (1 - h) * h ≤ betaSum Z ∧
    0 ≤ betaSum Y ∧ 0 ≤ betaSum Z := by
  obtain ⟨hcap, hbh, hnorm, hsY, hsZ⟩ := hbest
  have htot := betaSum_total X Y Z h hcap hnorm
  have hY0 := betaSum_nonneg Y
  have hZ0 := betaSum_nonneg Z
  refine ⟨htot, by linarith, by linarith, hY0, hZ0⟩

/-- All initial single-layer normal-coordinate bounds as a conjunction over one layer. -/
def LayerInit (h : ℝ) (Y : Points 4) : Prop :=
  lU Y + lV Y + lW Y = 2 + (1 - h) ∧
  lV Y ≤ lU Y ∧ lW Y ≤ lV Y ∧ 0 ≤ lW Y ∧
  0 ≤ lb Y ∧ 0 ≤ la Y ∧
  0 ≤ lG (1 - h) Y ∧ lG (1 - h) Y ≤ 1/2 ∧ lG (1 - h) Y ≤ lF (1 - h) Y ∧
  lF (1 - h) Y ≤ 3/4 ∧ lW Y ≤ 3/4 ∧
  2 * lb Y ≤ lG (1 - h) Y ∧ 2 * |lc Y| ≤ lF (1 - h) Y ∧
  2 * la Y ≤ 1 + (1 - h) - lW Y ∧
  lF (1 - h) Y + lG (1 - h) Y - lW Y = 1 - h ∧
  lV Y = 1 + lG (1 - h) Y - lW Y ∧
  lb Y ^ 2 + lc Y ^ 2 + la Y ^ 2 = lL Y ∧
  lb Y ≤ 1/4 ∧ |lc Y| ≤ 3/8 ∧ la Y ≤ 5/8 ∧
  la Y ^ 2 ≤ lW Y * h

lemma layer_init_Y (hM337 : M337) {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hbest : bestLayers X Y Z h) (hd1 : 1/20 ≤ 1 - h) (hd2 : 1 - h ≤ 1/4) :
    LayerInit h Y :=
  layer_bounds hM337 hbest hd1 hd2

lemma layer_init_Z (hM337 : M337) {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hbest : bestLayers X Y Z h) (hd1 : 1/20 ≤ 1 - h) (hd2 : 1 - h ≤ 1/4) :
    LayerInit h Z :=
  layer_bounds hM337 (bestLayers_exchange hbest) hd1 hd2

def D0 : ℤ := 2 ^ 26
def rootLo (n : ℤ) : ℤ := (D0 * n) / 100
def rootHi (n : ℤ) : ℤ := (D0 * (n + 1) + 99) / 100

lemma rootLo_values :
    rootLo 1 = 671088 ∧ rootLo 2 = 1342177 ∧ rootLo 3 = 2013265 ∧ rootLo 4 = 2684354 := by
  norm_num [rootLo, D0]

lemma rootHi_values :
    rootHi 1 = 1342178 ∧ rootHi 2 = 2013266 ∧ rootHi 3 = 2684355 ∧ rootHi 4 = 3355444 := by
  norm_num [rootHi, D0]

lemma root_cover (d : ℝ) (h1 : 1/20 ≤ d) (h2 : d ≤ 1/4) :
    ∃ n : ℤ, 5 ≤ n ∧ n ≤ 24 ∧
      (rootLo n : ℝ) ≤ (D0 : ℝ) * d ∧ (D0 : ℝ) * d ≤ (rootHi n : ℝ) := by
  have hD : (D0 : ℝ) = 67108864 := by norm_num [D0]
  rw [hD]
  by_cases h6 : d ≤ 6 / 100
  · refine ⟨5, by norm_num, by norm_num, ?_, ?_⟩
    · norm_num [rootLo, D0]; nlinarith
    · norm_num [rootHi, D0]; nlinarith
  · push Not at h6
    by_cases h7 : d ≤ 7 / 100
    · refine ⟨6, by norm_num, by norm_num, ?_, ?_⟩
      · norm_num [rootLo, D0]; nlinarith
      · norm_num [rootHi, D0]; nlinarith
    · push Not at h7
      by_cases h8 : d ≤ 8 / 100
      · refine ⟨7, by norm_num, by norm_num, ?_, ?_⟩
        · norm_num [rootLo, D0]; nlinarith
        · norm_num [rootHi, D0]; nlinarith
      · push Not at h8
        by_cases h9 : d ≤ 9 / 100
        · refine ⟨8, by norm_num, by norm_num, ?_, ?_⟩
          · norm_num [rootLo, D0]; nlinarith
          · norm_num [rootHi, D0]; nlinarith
        · push Not at h9
          by_cases h10 : d ≤ 10 / 100
          · refine ⟨9, by norm_num, by norm_num, ?_, ?_⟩
            · norm_num [rootLo, D0]; nlinarith
            · norm_num [rootHi, D0]; nlinarith
          · push Not at h10
            by_cases h11 : d ≤ 11 / 100
            · refine ⟨10, by norm_num, by norm_num, ?_, ?_⟩
              · norm_num [rootLo, D0]; nlinarith
              · norm_num [rootHi, D0]; nlinarith
            · push Not at h11
              by_cases h12 : d ≤ 12 / 100
              · refine ⟨11, by norm_num, by norm_num, ?_, ?_⟩
                · norm_num [rootLo, D0]; nlinarith
                · norm_num [rootHi, D0]; nlinarith
              · push Not at h12
                by_cases h13 : d ≤ 13 / 100
                · refine ⟨12, by norm_num, by norm_num, ?_, ?_⟩
                  · norm_num [rootLo, D0]; nlinarith
                  · norm_num [rootHi, D0]; nlinarith
                · push Not at h13
                  by_cases h14 : d ≤ 14 / 100
                  · refine ⟨13, by norm_num, by norm_num, ?_, ?_⟩
                    · norm_num [rootLo, D0]; nlinarith
                    · norm_num [rootHi, D0]; nlinarith
                  · push Not at h14
                    by_cases h15 : d ≤ 15 / 100
                    · refine ⟨14, by norm_num, by norm_num, ?_, ?_⟩
                      · norm_num [rootLo, D0]; nlinarith
                      · norm_num [rootHi, D0]; nlinarith
                    · push Not at h15
                      by_cases h16 : d ≤ 16 / 100
                      · refine ⟨15, by norm_num, by norm_num, ?_, ?_⟩
                        · norm_num [rootLo, D0]; nlinarith
                        · norm_num [rootHi, D0]; nlinarith
                      · push Not at h16
                        by_cases h17 : d ≤ 17 / 100
                        · refine ⟨16, by norm_num, by norm_num, ?_, ?_⟩
                          · norm_num [rootLo, D0]; nlinarith
                          · norm_num [rootHi, D0]; nlinarith
                        · push Not at h17
                          by_cases h18 : d ≤ 18 / 100
                          · refine ⟨17, by norm_num, by norm_num, ?_, ?_⟩
                            · norm_num [rootLo, D0]; nlinarith
                            · norm_num [rootHi, D0]; nlinarith
                          · push Not at h18
                            by_cases h19 : d ≤ 19 / 100
                            · refine ⟨18, by norm_num, by norm_num, ?_, ?_⟩
                              · norm_num [rootLo, D0]; nlinarith
                              · norm_num [rootHi, D0]; nlinarith
                            · push Not at h19
                              by_cases h20 : d ≤ 20 / 100
                              · refine ⟨19, by norm_num, by norm_num, ?_, ?_⟩
                                · norm_num [rootLo, D0]; nlinarith
                                · norm_num [rootHi, D0]; nlinarith
                              · push Not at h20
                                by_cases h21 : d ≤ 21 / 100
                                · refine ⟨20, by norm_num, by norm_num, ?_, ?_⟩
                                  · norm_num [rootLo, D0]; nlinarith
                                  · norm_num [rootHi, D0]; nlinarith
                                · push Not at h21
                                  by_cases h22 : d ≤ 22 / 100
                                  · refine ⟨21, by norm_num, by norm_num, ?_, ?_⟩
                                    · norm_num [rootLo, D0]; nlinarith
                                    · norm_num [rootHi, D0]; nlinarith
                                  · push Not at h22
                                    by_cases h23 : d ≤ 23 / 100
                                    · refine ⟨22, by norm_num, by norm_num, ?_, ?_⟩
                                      · norm_num [rootLo, D0]; nlinarith
                                      · norm_num [rootHi, D0]; nlinarith
                                    · push Not at h23
                                      by_cases h24 : d ≤ 24 / 100
                                      · refine ⟨23, by norm_num, by norm_num, ?_, ?_⟩
                                        · norm_num [rootLo, D0]; nlinarith
                                        · norm_num [rootHi, D0]; nlinarith
                                      · push Not at h24
                                        by_cases h25 : d ≤ 25 / 100
                                        · refine ⟨24, by norm_num, by norm_num, ?_, ?_⟩
                                          · norm_num [rootLo, D0]; nlinarith
                                          · norm_num [rootHi, D0]; nlinarith
                                        · refine ⟨24, by norm_num, by norm_num, ?_, ?_⟩
                                          · norm_num [rootLo, D0]; nlinarith
                                          · norm_num [rootHi, D0]; nlinarith



/-! ## Projected Gram matrix `R`, moment vector `p` and row sums `q` -/

lemma flat4_inner_eq (Y : Points 4) (h : ℝ) (hh : ‖center4 Y‖ ^ 2 = h) (hhpos : 0 < h)
    (i j : Fin 3) :
    ⟪flat4 Y i, flat4 Y j⟫ = ⟪axis4 Y i, axis4 Y j⟫ - beta4 Y i * beta4 Y j / h := by
  unfold flat4
  rw [inner_sub_left, inner_sub_right, inner_sub_right]
  have hci : ∀ k : Fin 3, ⟪axis4 Y k, center4 Y⟫ = beta4 Y k := fun k => by
    rw [real_inner_comm]; rfl
  have h1 : ⟪axis4 Y i, (beta4 Y j / ‖center4 Y‖ ^ 2) • center4 Y⟫ =
      beta4 Y i * beta4 Y j / h := by
    rw [inner_smul_right, hci i, hh]; ring
  have h2 : ⟪(beta4 Y i / ‖center4 Y‖ ^ 2) • center4 Y, axis4 Y j⟫ =
      beta4 Y i * beta4 Y j / h := by
    rw [inner_smul_left, conj_trivial]
    simp only [beta4, hh]
    ring
  have h3 : ⟪(beta4 Y i / ‖center4 Y‖ ^ 2) • center4 Y,
      (beta4 Y j / ‖center4 Y‖ ^ 2) • center4 Y⟫ =
      beta4 Y i * beta4 Y j / h := by
    rw [inner_smul_left, inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq, hh]
    unfold beta4
    field_simp [hhpos.ne']
  rw [h1, h2, h3]
  ring

lemma axis_row_sum_sq_0 {Y : Points 4} (hn : ∀ i : Fin 4, ‖Y i‖ ^ 2 = 3) :
    ∑ a : Fin 3, ⟪axis4 Y 0, axis4 Y a⟫ ^ 2
      = aLen Y 0 ^ 2 + (betaSum Y - beta4 Y 0 ^ 2) := by
  have h01 := axis_inner_12 hn
  have h02 := axis_inner_02 hn
  simp only [Fin.sum_univ_three, betaSum]
  rw [real_inner_self_eq_norm_sq]
  simp only [aLen]
  rw [h01, h02]
  ring

lemma axis_row_sum_sq_1 {Y : Points 4} (hn : ∀ i : Fin 4, ‖Y i‖ ^ 2 = 3) :
    ∑ a : Fin 3, ⟪axis4 Y 1, axis4 Y a⟫ ^ 2
      = aLen Y 1 ^ 2 + (betaSum Y - beta4 Y 1 ^ 2) := by
  have h01 := axis_inner_12 hn
  have h12 := axis_inner_01 hn
  have h01' : ⟪axis4 Y 1, axis4 Y 0⟫ = -beta4 Y 2 := by
    rw [real_inner_comm]; exact h01
  simp only [Fin.sum_univ_three, betaSum]
  rw [real_inner_self_eq_norm_sq]
  simp only [aLen]
  rw [h01', h12]
  ring

lemma axis_row_sum_sq_2 {Y : Points 4} (hn : ∀ i : Fin 4, ‖Y i‖ ^ 2 = 3) :
    ∑ a : Fin 3, ⟪axis4 Y 2, axis4 Y a⟫ ^ 2
      = aLen Y 2 ^ 2 + (betaSum Y - beta4 Y 2 ^ 2) := by
  have h02 := axis_inner_02 hn
  have h12 := axis_inner_01 hn
  have h02' : ⟪axis4 Y 2, axis4 Y 0⟫ = -beta4 Y 1 := by
    rw [real_inner_comm]; exact h02
  have h12' : ⟪axis4 Y 2, axis4 Y 1⟫ = -beta4 Y 0 := by
    rw [real_inner_comm]; exact h12
  simp only [Fin.sum_univ_three, betaSum]
  rw [real_inner_self_eq_norm_sq]
  simp only [aLen]
  rw [h02', h12']
  ring

lemma axis_row_sum_sq {Y : Points 4} (hn : ∀ i : Fin 4, ‖Y i‖ ^ 2 = 3) (i : Fin 3) :
    ∑ a : Fin 3, ⟪axis4 Y i, axis4 Y a⟫ ^ 2
      = aLen Y i ^ 2 + (betaSum Y - beta4 Y i ^ 2) := by
  fin_cases i
  · simpa using axis_row_sum_sq_0 hn
  · simpa using axis_row_sum_sq_1 hn
  · simpa using axis_row_sum_sq_2 hn

lemma q_row_Y {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hcap : capped8 X) (hnorm : normalizedFour X Y Z h) (i : Fin 3) :
    ∑ j : Fin 3, ⟪axis4 Y i, axis4 Z j⟫ ^ 2
      = 2 * aLen Y i - aLen Y i ^ 2 - betaSum Y - beta4 Y i ^ 2 := by
  have hf := frame_identity X Y Z h hcap hnorm (axis4 Y i)
  have hβ : ⟪axis4 Y i, center4 Y⟫ = beta4 Y i := by
    rw [real_inner_comm]; rfl
  have hlen : ‖axis4 Y i‖ ^ 2 = aLen Y i := rfl
  rw [hβ, hlen] at hf
  have hrow := axis_row_sum_sq (Y_norm_sq_eq_three hcap hnorm) i
  linarith [hf, hrow]

lemma q_row_Z {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hcap : capped8 X) (hnorm : normalizedFour X Y Z h) (j : Fin 3) :
    ∑ i : Fin 3, ⟪axis4 Y i, axis4 Z j⟫ ^ 2
      = 2 * aLen Z j - aLen Z j ^ 2 - betaSum Z - beta4 Z j ^ 2 := by
  have hf := frame_identity X Y Z h hcap hnorm (axis4 Z j)
  have hβ : ⟪axis4 Z j, center4 Y⟫ = -beta4 Z j := by
    have hcZ : center4 Z = -center4 Y := hnorm.2.2
    unfold beta4
    rw [hcZ, inner_neg_left, real_inner_comm]
    ring
  have hlen : ‖axis4 Z j‖ ^ 2 = aLen Z j := rfl
  rw [hβ, hlen] at hf
  have hrow := axis_row_sum_sq (Z_norm_sq_eq_three hcap hnorm) j
  have hsq : (-beta4 Z j) ^ 2 = beta4 Z j ^ 2 := by ring
  rw [hsq] at hf
  have hcomm : (∑ i : Fin 3, ⟪axis4 Y i, axis4 Z j⟫ ^ 2)
      = ∑ i : Fin 3, ⟪axis4 Z j, axis4 Y i⟫ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm]
  rw [hcomm]
  linarith [hf, hrow]


/-! ## Explicit real checker coordinates for one layer -/

def R00 (h : ℝ) (Y : Points 4) : ℝ := lU Y - lb Y ^ 2 / h
def R11 (h : ℝ) (Y : Points 4) : ℝ := lV Y - lc Y ^ 2 / h
def R22 (h : ℝ) (Y : Points 4) : ℝ := lW Y - la Y ^ 2 / h
def R01 (h : ℝ) (Y : Points 4) : ℝ := -la Y - lb Y * lc Y / h
def R02 (h : ℝ) (Y : Points 4) : ℝ := -lc Y - lb Y * la Y / h
def R12 (h : ℝ) (Y : Points 4) : ℝ := -lb Y - lc Y * la Y / h

def pval0 (h : ℝ) (Y : Points 4) : ℝ := (lU Y - lL Y / h) * lb Y - 2 * lc Y * la Y
def pval1 (h : ℝ) (Y : Points 4) : ℝ := (lV Y - lL Y / h) * lc Y - 2 * la Y * lb Y
def pval2 (h : ℝ) (Y : Points 4) : ℝ := (lW Y - lL Y / h) * la Y - 2 * lb Y * lc Y

def Tval (h : ℝ) (Y : Points 4) : ℝ := 2 + (1 - h) - lL Y / h
def Pval (h : ℝ) (Y : Points 4) : ℝ :=
  (lU Y - lL Y / h) * lb Y ^ 2 + (lV Y - lL Y / h) * lc Y ^ 2 +
    (lW Y - lL Y / h) * la Y ^ 2 - 6 * la Y * lb Y * lc Y
def P0val (h : ℝ) (Y : Points 4) : ℝ :=
  (lW Y - lL Y / h) * lL Y + (lV Y - lW Y) * (lb Y ^ 2 + lc Y ^ 2) +
    (lF (1 - h) Y - lG (1 - h) Y) * lb Y ^ 2 - 6 * la Y * lb Y * lc Y

def qval0 (Y : Points 4) : ℝ := 2 * lU Y - lU Y ^ 2 - lL Y - lb Y ^ 2
def qval1 (Y : Points 4) : ℝ := 2 * lV Y - lV Y ^ 2 - lL Y - lc Y ^ 2
def qval2 (Y : Points 4) : ℝ := 2 * lW Y - lW Y ^ 2 - lL Y - la Y ^ 2

def deltaval (h : ℝ) (Y : Points 4) : ℝ :=
  lF (1 - h) Y - lG (1 - h) Y + (lc Y ^ 2 - lb Y ^ 2) / h

def Dval (h : ℝ) (Y : Points 4) : ℝ :=
  deltaval h Y ^ 2 + 4 * R01 h Y ^ 2 + R22 h Y ^ 2 +
    4 * (R12 h Y ^ 2 + R02 h Y ^ 2) - 2 * (Tval h Y - R22 h Y) * R22 h Y

def Aisoval (h : ℝ) (Y : Points 4) : ℝ :=
  R00 h Y * (deltaval h Y - R22 h Y) + 2 * (R01 h Y ^ 2 + R02 h Y ^ 2)

lemma flat4_inner_diag0 (Y : Points 4) (h : ℝ) (hh : ‖center4 Y‖ ^ 2 = h) (hhpos : 0 < h) :
    ⟪flat4 Y 0, flat4 Y 0⟫ = R00 h Y := by
  rw [flat4_inner_eq Y h hh hhpos, real_inner_self_eq_norm_sq]
  simp only [R00, lU, lb, aLen, beta4]
  ring

lemma flat4_inner_diag1 (Y : Points 4) (h : ℝ) (hh : ‖center4 Y‖ ^ 2 = h) (hhpos : 0 < h) :
    ⟪flat4 Y 1, flat4 Y 1⟫ = R11 h Y := by
  rw [flat4_inner_eq Y h hh hhpos, real_inner_self_eq_norm_sq]
  simp only [R11, lV, lc, aLen, beta4]
  ring

lemma flat4_inner_diag2 (Y : Points 4) (h : ℝ) (hh : ‖center4 Y‖ ^ 2 = h) (hhpos : 0 < h) :
    ⟪flat4 Y 2, flat4 Y 2⟫ = R22 h Y := by
  rw [flat4_inner_eq Y h hh hhpos, real_inner_self_eq_norm_sq]
  simp only [R22, lW, la, aLen, beta4]
  ring

lemma flat4_inner_01 (Y : Points 4) (h : ℝ) (hh : ‖center4 Y‖ ^ 2 = h) (hhpos : 0 < h)
    (hn : ∀ i : Fin 4, ‖Y i‖ ^ 2 = 3) :
    ⟪flat4 Y 0, flat4 Y 1⟫ = R01 h Y := by
  rw [flat4_inner_eq Y h hh hhpos]
  have hq : ⟪axis4 Y 0, axis4 Y 1⟫ = -beta4 Y 2 := axis_inner_12 hn
  rw [hq]
  simp [R01, lc, la, lb, beta4]

lemma flat4_inner_02 (Y : Points 4) (h : ℝ) (hh : ‖center4 Y‖ ^ 2 = h) (hhpos : 0 < h)
    (hn : ∀ i : Fin 4, ‖Y i‖ ^ 2 = 3) :
    ⟪flat4 Y 0, flat4 Y 2⟫ = R02 h Y := by
  rw [flat4_inner_eq Y h hh hhpos]
  have hq : ⟪axis4 Y 0, axis4 Y 2⟫ = -beta4 Y 1 := axis_inner_02 hn
  rw [hq]
  simp [R02, lc, la, lb, beta4]

lemma flat4_inner_12 (Y : Points 4) (h : ℝ) (hh : ‖center4 Y‖ ^ 2 = h) (hhpos : 0 < h)
    (hn : ∀ i : Fin 4, ‖Y i‖ ^ 2 = 3) :
    ⟪flat4 Y 1, flat4 Y 2⟫ = R12 h Y := by
  rw [flat4_inner_eq Y h hh hhpos]
  have hq : ⟪axis4 Y 1, axis4 Y 2⟫ = -beta4 Y 0 := axis_inner_01 hn
  rw [hq]
  simp [R12, lc, la, lb, beta4]

lemma flat4_inner_10 (Y : Points 4) (h : ℝ) (hh : ‖center4 Y‖ ^ 2 = h) (hhpos : 0 < h)
    (hn : ∀ i : Fin 4, ‖Y i‖ ^ 2 = 3) :
    ⟪flat4 Y 1, flat4 Y 0⟫ = R01 h Y := by
  rw [real_inner_comm]; exact flat4_inner_01 Y h hh hhpos hn

lemma flat4_inner_20 (Y : Points 4) (h : ℝ) (hh : ‖center4 Y‖ ^ 2 = h) (hhpos : 0 < h)
    (hn : ∀ i : Fin 4, ‖Y i‖ ^ 2 = 3) :
    ⟪flat4 Y 2, flat4 Y 0⟫ = R02 h Y := by
  rw [real_inner_comm]; exact flat4_inner_02 Y h hh hhpos hn

lemma flat4_inner_21 (Y : Points 4) (h : ℝ) (hh : ‖center4 Y‖ ^ 2 = h) (hhpos : 0 < h)
    (hn : ∀ i : Fin 4, ‖Y i‖ ^ 2 = 3) :
    ⟪flat4 Y 2, flat4 Y 1⟫ = R12 h Y := by
  rw [real_inner_comm]; exact flat4_inner_12 Y h hh hhpos hn

lemma norm_sum_three_sq (v : Fin 3 → E) (f : Fin 3 → ℝ) :
    ‖∑ i : Fin 3, f i • v i‖ ^ 2 = ∑ i : Fin 3, ∑ j : Fin 3, f i * f j * ⟪v i, v j⟫ := by
  rw [← real_inner_self_eq_norm_sq]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_left, conj_trivial, inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_smul_right]
  ring

lemma mixed4_norm_sq (Y : Points 4) (h : ℝ) (hh : ‖center4 Y‖ ^ 2 = h) (hhpos : 0 < h)
    (hn : ∀ i : Fin 4, ‖Y i‖ ^ 2 = 3) :
    ‖mixed4 Y‖ ^ 2 = Pval h Y := by
  unfold mixed4
  rw [norm_sum_three_sq]
  simp only [Fin.sum_univ_three]
  have h00 := flat4_inner_diag0 Y h hh hhpos
  have h11 := flat4_inner_diag1 Y h hh hhpos
  have h22 := flat4_inner_diag2 Y h hh hhpos
  have h01 := flat4_inner_01 Y h hh hhpos hn
  have h02 := flat4_inner_02 Y h hh hhpos hn
  have h12 := flat4_inner_12 Y h hh hhpos hn
  have h10 := flat4_inner_10 Y h hh hhpos hn
  have h20 := flat4_inner_20 Y h hh hhpos hn
  have h21 := flat4_inner_21 Y h hh hhpos hn
  simp only [h00, h11, h22, h01, h02, h12, h10, h20, h21]
  simp only [Pval, R00, R11, R22, R01, R02, R12, lU, lV, lW, lb, lc, la, lL, aLen, beta4,
    betaSum, Fin.sum_univ_three]
  ring


lemma pval_eq_inner0 (Y : Points 4) (h : ℝ) (hh : ‖center4 Y‖ ^ 2 = h) (hhpos : 0 < h)
    (hn : ∀ i : Fin 4, ‖Y i‖ ^ 2 = 3) :
    ⟪flat4 Y 0, mixed4 Y⟫ = pval0 h Y := by
  unfold mixed4
  rw [inner_sum]
  simp only [Fin.sum_univ_three, inner_smul_right]
  have h00 := flat4_inner_diag0 Y h hh hhpos
  have h01 := flat4_inner_01 Y h hh hhpos hn
  have h02 := flat4_inner_02 Y h hh hhpos hn
  rw [h00, h01, h02]
  simp only [pval0, R00, R01, R02, lU, lb, lc, la, lL, aLen, beta4, betaSum, Fin.sum_univ_three]
  ring

lemma pval_eq_inner1 (Y : Points 4) (h : ℝ) (hh : ‖center4 Y‖ ^ 2 = h) (hhpos : 0 < h)
    (hn : ∀ i : Fin 4, ‖Y i‖ ^ 2 = 3) :
    ⟪flat4 Y 1, mixed4 Y⟫ = pval1 h Y := by
  unfold mixed4
  rw [inner_sum]
  simp only [Fin.sum_univ_three, inner_smul_right]
  have h11 := flat4_inner_diag1 Y h hh hhpos
  have h10 := flat4_inner_10 Y h hh hhpos hn
  have h12 := flat4_inner_12 Y h hh hhpos hn
  rw [h11, h10, h12]
  simp only [pval1, R11, R01, R12, lV, lb, lc, la, lL, aLen, beta4, betaSum, Fin.sum_univ_three]
  ring

lemma pval_eq_inner2 (Y : Points 4) (h : ℝ) (hh : ‖center4 Y‖ ^ 2 = h) (hhpos : 0 < h)
    (hn : ∀ i : Fin 4, ‖Y i‖ ^ 2 = 3) :
    ⟪flat4 Y 2, mixed4 Y⟫ = pval2 h Y := by
  unfold mixed4
  rw [inner_sum]
  simp only [Fin.sum_univ_three, inner_smul_right]
  have h22 := flat4_inner_diag2 Y h hh hhpos
  have h20 := flat4_inner_20 Y h hh hhpos hn
  have h21 := flat4_inner_21 Y h hh hhpos hn
  rw [h22, h20, h21]
  simp only [pval2, R22, R02, R12, lW, lb, lc, la, lL, aLen, beta4, betaSum, Fin.sum_univ_three]
  ring

lemma qval0_eq_sum {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hcap : capped8 X) (hnorm : normalizedFour X Y Z h) :
    qval0 Y = ∑ j : Fin 3, ⟪axis4 Y 0, axis4 Z j⟫ ^ 2 := by
  rw [q_row_Y hcap hnorm 0]
  simp only [qval0, lU, lL, lb]

lemma qval1_eq_sum {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hcap : capped8 X) (hnorm : normalizedFour X Y Z h) :
    qval1 Y = ∑ j : Fin 3, ⟪axis4 Y 1, axis4 Z j⟫ ^ 2 := by
  rw [q_row_Y hcap hnorm 1]
  simp only [qval1, lV, lL, lc]

lemma qval2_eq_sum {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hcap : capped8 X) (hnorm : normalizedFour X Y Z h) :
    qval2 Y = ∑ j : Fin 3, ⟪axis4 Y 2, axis4 Z j⟫ ^ 2 := by
  rw [q_row_Y hcap hnorm 2]
  simp only [qval2, lW, lL, la]

lemma qval0_Z_eq_sum {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hcap : capped8 X) (hnorm : normalizedFour X Y Z h) :
    qval0 Z = ∑ i : Fin 3, ⟪axis4 Y i, axis4 Z 0⟫ ^ 2 := by
  rw [q_row_Z hcap hnorm 0]
  simp only [qval0, lU, lL, lb]

lemma qval1_Z_eq_sum {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hcap : capped8 X) (hnorm : normalizedFour X Y Z h) :
    qval1 Z = ∑ i : Fin 3, ⟪axis4 Y i, axis4 Z 1⟫ ^ 2 := by
  rw [q_row_Z hcap hnorm 1]
  simp only [qval1, lV, lL, lc]

lemma qval2_Z_eq_sum {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hcap : capped8 X) (hnorm : normalizedFour X Y Z h) :
    qval2 Z = ∑ i : Fin 3, ⟪axis4 Y i, axis4 Z 2⟫ ^ 2 := by
  rw [q_row_Z hcap hnorm 2]
  simp only [qval2, lW, lL, la]

lemma qval0_nonneg {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hcap : capped8 X) (hnorm : normalizedFour X Y Z h) : 0 ≤ qval0 Y := by
  rw [qval0_eq_sum hcap hnorm]
  exact Finset.sum_nonneg fun j _ => sq_nonneg _

lemma qval1_nonneg {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hcap : capped8 X) (hnorm : normalizedFour X Y Z h) : 0 ≤ qval1 Y := by
  rw [qval1_eq_sum hcap hnorm]
  exact Finset.sum_nonneg fun j _ => sq_nonneg _

lemma qval2_nonneg {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hcap : capped8 X) (hnorm : normalizedFour X Y Z h) : 0 ≤ qval2 Y := by
  rw [qval2_eq_sum hcap hnorm]
  exact Finset.sum_nonneg fun j _ => sq_nonneg _

lemma qval0_Z_nonneg {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hcap : capped8 X) (hnorm : normalizedFour X Y Z h) : 0 ≤ qval0 Z := by
  rw [qval0_Z_eq_sum hcap hnorm]
  exact Finset.sum_nonneg fun j _ => sq_nonneg _

lemma qval1_Z_nonneg {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hcap : capped8 X) (hnorm : normalizedFour X Y Z h) : 0 ≤ qval1 Z := by
  rw [qval1_Z_eq_sum hcap hnorm]
  exact Finset.sum_nonneg fun j _ => sq_nonneg _

lemma qval2_Z_nonneg {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hcap : capped8 X) (hnorm : normalizedFour X Y Z h) : 0 ≤ qval2 Z := by
  rw [qval2_Z_eq_sum hcap hnorm]
  exact Finset.sum_nonneg fun j _ => sq_nonneg _

lemma qsum12 (Y : Points 4) (h : ℝ)
    (hsum : lU Y + lV Y + lW Y = 2 + (1 - h))
    (hLs : lb Y ^ 2 + lc Y ^ 2 + la Y ^ 2 = lL Y) :
    qval0 Y + qval1 Y =
      2 - (((1 - h) - lW Y) ^ 2 + (lF (1 - h) Y - lG (1 - h) Y) ^ 2) / 2
        - 3 * lL Y + la Y ^ 2 := by
  unfold qval0 qval1 lF lG
  nlinarith [hsum, hLs]

lemma Pval_eq_P0val (Y : Points 4) (h : ℝ) (hhpos : 0 < h)
    (hsum : lU Y + lV Y + lW Y = 2 + (1 - h))
    (hLs : lb Y ^ 2 + lc Y ^ 2 + la Y ^ 2 = lL Y) :
    Pval h Y = P0val h Y := by
  unfold Pval P0val lF lG
  rw [show lL Y = lb Y ^ 2 + lc Y ^ 2 + la Y ^ 2 from hLs.symm]
  ring

lemma Tval_eq_trace (Y : Points 4) (h : ℝ) (hhpos : 0 < h)
    (hsum : lU Y + lV Y + lW Y = 2 + (1 - h))
    (hLs : lb Y ^ 2 + lc Y ^ 2 + la Y ^ 2 = lL Y) :
    Tval h Y = R00 h Y + R11 h Y + R22 h Y := by
  have hhne : h ≠ 0 := hhpos.ne'
  unfold Tval R00 R11 R22
  field_simp [hhne]
  nlinarith [hsum, hLs]

lemma deltaval_eq_R00_sub_R11 (Y : Points 4) (h : ℝ)
    (hfg : lF (1 - h) Y - lG (1 - h) Y = lU Y - lV Y) :
    deltaval h Y = R00 h Y - R11 h Y := by
  unfold deltaval R00 R11
  rw [hfg]
  ring

lemma Dval_eq_2trR2 (Y : Points 4) (h : ℝ) (hhpos : 0 < h)
    (hsum : lU Y + lV Y + lW Y = 2 + (1 - h))
    (hLs : lb Y ^ 2 + lc Y ^ 2 + la Y ^ 2 = lL Y)
    (hfg : lF (1 - h) Y - lG (1 - h) Y = lU Y - lV Y) :
    Dval h Y = 2 * (R00 h Y ^ 2 + R11 h Y ^ 2 + R22 h Y ^ 2
        + 2 * R01 h Y ^ 2 + 2 * R02 h Y ^ 2 + 2 * R12 h Y ^ 2) - Tval h Y ^ 2 := by
  have hd := deltaval_eq_R00_sub_R11 Y h hfg
  have hT := Tval_eq_trace Y h hhpos hsum hLs
  unfold Dval
  rw [hd, hT]
  ring

lemma Aisoval_eq (Y : Points 4) (h : ℝ)
    (hfg : lF (1 - h) Y - lG (1 - h) Y = lU Y - lV Y) :
    Aisoval h Y = R00 h Y * (R00 h Y - R11 h Y - R22 h Y) + 2 * (R01 h Y ^ 2 + R02 h Y ^ 2) := by
  have hd := deltaval_eq_R00_sub_R11 Y h hfg
  unfold Aisoval
  rw [hd]


/-! ## Single-point swap bound and the block inequality -/

def signedSum (Y : Points 4) (i : Fin 4) : ℝ :=
  ∑ a : Fin 3, signs4 i a * beta4 Y a

def ell (Y : Points 4) : ℝ :=
  Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ (fun i => -signedSum Y i)

lemma signedSum_eq_zero (Y : Points 4) :
    signedSum Y 0 = lb Y + lc Y + la Y := by
  simp [signedSum, lb, lc, la, Fin.sum_univ_three, s00, s01, s02]

lemma signedSum_eq_one (Y : Points 4) :
    signedSum Y 1 = lb Y - lc Y - la Y := by
  simp [signedSum, lb, lc, la, Fin.sum_univ_three, s10, s11, s12]
  ring

lemma signedSum_eq_two (Y : Points 4) :
    signedSum Y 2 = -lb Y + lc Y - la Y := by
  simp [signedSum, lb, lc, la, Fin.sum_univ_three, s20, s21, s22]
  ring

lemma signedSum_eq_three (Y : Points 4) :
    signedSum Y 3 = -lb Y - lc Y + la Y := by
  simp [signedSum, lb, lc, la, Fin.sum_univ_three, s30, s31, s32]
  ring

lemma neg_signedSum_le_ell (Y : Points 4) (i : Fin 4) : -signedSum Y i ≤ ell Y :=
  Finset.le_sup' (fun i => -signedSum Y i) (Finset.mem_univ i)

lemma exists_signedSum_eq_neg_ell (Y : Points 4) :
    ∃ i : Fin 4, signedSum Y i = -ell Y := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ⟨0, Finset.mem_univ 0⟩
    (fun i : Fin 4 => -signedSum Y i)
  exact ⟨i, by unfold ell; linarith⟩

lemma ell_ge_a (Y : Points 4) : la Y ≤ ell Y := by
  by_cases h : lb Y ≤ lc Y
  · have h1 : la Y ≤ -signedSum Y 1 := by
      rw [signedSum_eq_one]; linarith
    exact le_trans h1 (neg_signedSum_le_ell Y 1)
  · have h1 : la Y ≤ -signedSum Y 2 := by
      rw [signedSum_eq_two]; linarith
    exact le_trans h1 (neg_signedSum_le_ell Y 2)

lemma ell_ge_b (Y : Points 4) : lb Y ≤ ell Y := by
  by_cases h : la Y ≤ lc Y
  · have h1 : lb Y ≤ -signedSum Y 3 := by
      rw [signedSum_eq_three]; linarith
    exact le_trans h1 (neg_signedSum_le_ell Y 3)
  · have h1 : lb Y ≤ -signedSum Y 2 := by
      rw [signedSum_eq_two]; linarith
    exact le_trans h1 (neg_signedSum_le_ell Y 2)

lemma ell_ge_abs_c (Y : Points 4) (hb : 0 ≤ lb Y) (ha : 0 ≤ la Y) : |lc Y| ≤ ell Y := by
  by_cases hc : 0 ≤ lc Y
  · rw [abs_of_nonneg hc]
    by_cases h : la Y ≤ lb Y
    · have h1 : lc Y ≤ -signedSum Y 3 := by
        rw [signedSum_eq_three]; linarith
      exact le_trans h1 (neg_signedSum_le_ell Y 3)
    · have h1 : lc Y ≤ -signedSum Y 1 := by
        rw [signedSum_eq_one]; linarith
      exact le_trans h1 (neg_signedSum_le_ell Y 1)
  · rw [abs_of_neg (by linarith)]
    have h1 : -lc Y ≤ -signedSum Y 2 := by
      rw [signedSum_eq_two]; linarith
    exact le_trans h1 (neg_signedSum_le_ell Y 2)

lemma ell_ge_a_add_b_sub_c (Y : Points 4) : la Y + lb Y - lc Y ≤ ell Y := by
  have h1 : la Y + lb Y - lc Y = -signedSum Y 2 := by
    rw [signedSum_eq_two]; ring
  rw [h1]
  exact neg_signedSum_le_ell Y 2

lemma center_inner_eq (Y : Points 4) (h : ℝ) (hh : ‖center4 Y‖ ^ 2 = h) (i : Fin 4) :
    ⟪center4 Y, Y i⟫ = h + signedSum Y i := by
  rw [expansion_eq4 Y i]
  simp only [inner_add_right, inner_sum, inner_smul_right]
  have hcc : ⟪center4 Y, center4 Y⟫ = h := by
    rw [real_inner_self_eq_norm_sq, hh]
  rw [hcc]
  rfl

lemma center_inner_Z_eq {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hnorm : normalizedFour X Y Z h) (i : Fin 4) :
    ⟪center4 Z, Z i⟫ = h + signedSum Z i := by
  have hhc : ‖center4 Z‖ ^ 2 = h := by
    have h1 : ‖center4 Y‖ ^ 2 = h := hnorm.2.1
    rw [hnorm.2.2, norm_neg, h1]
  exact center_inner_eq Z h hhc i

lemma swap_bound (hM338 : M338) {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hbest : bestLayers X Y Z h) : ell Y + ell Z ≤ 2 * h - 1 / 2 := by
  have h338 := hM338 X Y Z h hbest
  obtain ⟨hcap, hbh, hnorm, hsY, hsZ⟩ := hbest
  obtain ⟨_, _, _, hswap⟩ := h338
  obtain ⟨i, hi⟩ := exists_signedSum_eq_neg_ell Y
  obtain ⟨j, hj⟩ := exists_signedSum_eq_neg_ell Z
  have hs := hswap i j
  have hY := center_inner_eq Y h hnorm.2.1 i
  have hZ := center_inner_Z_eq hnorm j
  rw [hi] at hY
  rw [hj] at hZ
  linarith

lemma sq_le_sq_of_abs_le {x y : ℝ} (h : |x| ≤ y) : x ^ 2 ≤ y ^ 2 := by
  have hy : 0 ≤ y := le_trans (abs_nonneg x) h
  have h' := abs_le.mp h
  nlinarith [h'.1, h'.2]


lemma block_bound (hM337 : M337) (hM338 : M338) {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hbest : bestLayers X Y Z h) :
    qval0 Y + qval1 Y - qval2 Z ≤
      4 * (2 * h - 1 - (2 * (1 - h) - lW Y - lW Z) / 4) ^ 2
        + ((lF (1 - h) Y - lG (1 - h) Y) ^ 2 +
            (lF (1 - h) Z - lG (1 - h) Z) ^ 2) / 4 := by
  have h338 := hM338 X Y Z h hbest
  have h337Y := hM337 X Y Z h hbest
  have h337Z := hM337 X Z Y h (bestLayers_exchange hbest)
  obtain ⟨hcap, hbh, hnorm, hsY, hsZ⟩ := hbest
  obtain ⟨_, _, hcross, _⟩ := h338
  set T0 : ℝ := 2 * h - 1 - (2 * (1 - h) - lW Y - lW Z) / 4 with hT0
  set rY : ℝ := lF (1 - h) Y - lG (1 - h) Y with hrYdef
  set rZ : ℝ := lF (1 - h) Z - lG (1 - h) Z with hrZdef
  have hsumY : lU Y + lV Y + lW Y = 2 + (1 - h) := by
    have := h337Y.1
    dsimp only [lU, lV, lW]
    linarith
  have hsumZ : lU Z + lV Z + lW Z = 2 + (1 - h) := by
    have := h337Z.1
    dsimp only [lU, lV, lW]
    linarith
  have hrY : rY = lU Y - lV Y := by
    rw [hrYdef]; unfold lF lG; ring
  have hrZ : rZ = lU Z - lV Z := by
    rw [hrZdef]; unfold lF lG; ring
  have hR00 : 2 * h - (lU Y + lU Z) / 2 = T0 - (rY + rZ) / 4 := by
    rw [hT0, hrY, hrZ]; linarith [hsumY, hsumZ]
  have hR01 : 2 * h - (lU Y + lV Z) / 2 = T0 - (rY - rZ) / 4 := by
    rw [hT0, hrY, hrZ]; linarith [hsumY, hsumZ]
  have hR10 : 2 * h - (lV Y + lU Z) / 2 = T0 - (-rY + rZ) / 4 := by
    rw [hT0, hrY, hrZ]; linarith [hsumY, hsumZ]
  have hR11 : 2 * h - (lV Y + lV Z) / 2 = T0 - (-rY - rZ) / 4 := by
    rw [hT0, hrY, hrZ]; linarith [hsumY, hsumZ]
  have hc00 : |⟪axis4 Y 0, axis4 Z 0⟫| ≤ 2 * h - (lU Y + lU Z) / 2 := hcross 0 0
  have hc01 : |⟪axis4 Y 0, axis4 Z 1⟫| ≤ 2 * h - (lU Y + lV Z) / 2 := hcross 0 1
  have hc10 : |⟪axis4 Y 1, axis4 Z 0⟫| ≤ 2 * h - (lV Y + lU Z) / 2 := hcross 1 0
  have hc11 : |⟪axis4 Y 1, axis4 Z 1⟫| ≤ 2 * h - (lV Y + lV Z) / 2 := hcross 1 1
  have hs00 : ⟪axis4 Y 0, axis4 Z 0⟫ ^ 2 ≤ (T0 - (rY + rZ) / 4) ^ 2 := by
    rw [← hR00]; exact sq_le_sq_of_abs_le hc00
  have hs01 : ⟪axis4 Y 0, axis4 Z 1⟫ ^ 2 ≤ (T0 - (rY - rZ) / 4) ^ 2 := by
    rw [← hR01]; exact sq_le_sq_of_abs_le hc01
  have hs10 : ⟪axis4 Y 1, axis4 Z 0⟫ ^ 2 ≤ (T0 - (-rY + rZ) / 4) ^ 2 := by
    rw [← hR10]; exact sq_le_sq_of_abs_le hc10
  have hs11 : ⟪axis4 Y 1, axis4 Z 1⟫ ^ 2 ≤ (T0 - (-rY - rZ) / 4) ^ 2 := by
    rw [← hR11]; exact sq_le_sq_of_abs_le hc11
  have hsum4 : 4 * T0 ^ 2 + (rY ^ 2 + rZ ^ 2) / 4 =
      (T0 - (rY + rZ) / 4) ^ 2 + (T0 - (rY - rZ) / 4) ^ 2 +
      (T0 - (-rY + rZ) / 4) ^ 2 + (T0 - (-rY - rZ) / 4) ^ 2 := by ring
  have hq := qval0_eq_sum hcap hnorm
  have hq1 := qval1_eq_sum hcap hnorm
  have hq2 := qval2_Z_eq_sum hcap hnorm
  simp only [Fin.sum_univ_three] at hq hq1 hq2
  have hqeq : qval0 Y + qval1 Y - qval2 Z =
      (⟪axis4 Y 0, axis4 Z 0⟫ ^ 2 + ⟪axis4 Y 0, axis4 Z 1⟫ ^ 2 +
        ⟪axis4 Y 1, axis4 Z 0⟫ ^ 2 + ⟪axis4 Y 1, axis4 Z 1⟫ ^ 2) -
        ⟪axis4 Y 2, axis4 Z 2⟫ ^ 2 := by
    rw [hq, hq1, hq2]
    ring
  have hK22nn : 0 ≤ ⟪axis4 Y 2, axis4 Z 2⟫ ^ 2 := sq_nonneg _
  rw [hsum4, hqeq]
  linarith [hs00, hs01, hs10, hs11, hK22nn]


/-! ## Consequences of M340: mixed moment, horizontal operator and point bounds -/

lemma centerZ_norm_sq {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hnorm : normalizedFour X Y Z h) : ‖center4 Z‖ ^ 2 = h := by
  rw [hnorm.2.2, norm_neg, hnorm.2.1]

lemma mixed4_inner_center (Y : Points 4) (hhpos : 0 < ‖center4 Y‖ ^ 2) :
    ⟪mixed4 Y, center4 Y⟫ = 0 := by
  unfold mixed4 flat4
  rw [sum_inner]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, beta4]
  have hn : ‖center4 Y‖ ≠ 0 := by
    intro hz; rw [hz] at hhpos; simp at hhpos
  rw [real_inner_comm (axis4 Y i) (center4 Y)]
  field_simp [hn]
  ring

lemma mixed4_Z_inner_centerY {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hnorm : normalizedFour X Y Z h) (hhpos : 0 < h) :
    ⟪mixed4 Z, center4 Y⟫ = 0 := by
  have hhZ : 0 < ‖center4 Z‖ ^ 2 := by rw [centerZ_norm_sq hnorm]; exact hhpos
  have h0 := mixed4_inner_center Z hhZ
  rw [hnorm.2.2, inner_neg_right, neg_eq_zero] at h0
  exact h0

lemma Pval_nonneg (Y : Points 4) (h : ℝ) (hh : ‖center4 Y‖ ^ 2 = h) (hhpos : 0 < h)
    (hn : ∀ i : Fin 4, ‖Y i‖ ^ 2 = 3) : 0 ≤ Pval h Y := by
  rw [← mixed4_norm_sq Y h hh hhpos hn]
  exact sq_nonneg _

lemma Pval_Z_nonneg {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hcap : capped8 X) (hnorm : normalizedFour X Y Z h) (hhpos : 0 < h) :
    0 ≤ Pval h Z :=
  Pval_nonneg Z h (centerZ_norm_sq hnorm) hhpos (Z_norm_sq_eq_three hcap hnorm)

lemma Pval_eq_Pval_Z {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hM340 : M340) (hbest : bestLayers X Y Z h) (hhpos : 0 < h) :
    Pval h Y = Pval h Z := by
  have hmix := (hM340 X Y Z h hbest).1
  obtain ⟨hcap, hbh, hnorm, hsY, hsZ⟩ := hbest
  rw [← mixed4_norm_sq Y h hnorm.2.1 hhpos (Y_norm_sq_eq_three hcap hnorm),
      ← mixed4_norm_sq Z h (centerZ_norm_sq hnorm) hhpos (Z_norm_sq_eq_three hcap hnorm),
      hmix]

lemma cauchy_three (x y : Fin 3 → ℝ) :
    (∑ i : Fin 3, x i * y i) ^ 2 ≤ (∑ i : Fin 3, x i ^ 2) * (∑ i : Fin 3, y i ^ 2) := by
  simp only [Fin.sum_univ_three]
  nlinarith [sq_nonneg (x 0 * y 1 - x 1 * y 0), sq_nonneg (x 0 * y 2 - x 2 * y 0),
    sq_nonneg (x 1 * y 2 - x 2 * y 1)]

lemma mixed4_norm_sq_le (hM340 : M340) {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hbest : bestLayers X Y Z h) (hhpos : 0 < h) :
    ‖mixed4 Y‖ ^ 2 ≤ 2 * betaSum Y := by
  have h340 := hM340 X Y Z h hbest
  obtain ⟨hcap, hbh, hnorm, hsY, hsZ⟩ := hbest
  obtain ⟨hmix, hquad, _⟩ := h340
  have hvc : ⟪mixed4 Y, center4 Y⟫ = 0 :=
    mixed4_inner_center Y (by rw [hnorm.2.1]; exact hhpos)
  have hq := hquad (mixed4 Y) hvc
  rw [Finset.sum_add_distrib] at hq
  have hsumZ : (∑ i : Fin 3, ⟪flat4 Z i, mixed4 Y⟫ ^ 2) ≥ 0 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hsumY : (∑ i : Fin 3, ⟪flat4 Y i, mixed4 Y⟫ ^ 2) ≤ 2 * ‖mixed4 Y‖ ^ 2 := by linarith
  have hvv : ‖mixed4 Y‖ ^ 2 = ∑ i : Fin 3, beta4 Y i * ⟪flat4 Y i, mixed4 Y⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    unfold mixed4
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left]
  have hcs := cauchy_three (fun i => beta4 Y i) (fun i => ⟪flat4 Y i, mixed4 Y⟫)
  have hB : (∑ i : Fin 3, beta4 Y i ^ 2) = betaSum Y := by
    unfold betaSum; simp only [Fin.sum_univ_three]
  rw [hB] at hcs
  have hX : ‖mixed4 Y‖ ^ 2 * ‖mixed4 Y‖ ^ 2 ≤ betaSum Y * (2 * ‖mixed4 Y‖ ^ 2) := by
    have hsq : ‖mixed4 Y‖ ^ 2 * ‖mixed4 Y‖ ^ 2 =
        (∑ i : Fin 3, beta4 Y i * ⟪flat4 Y i, mixed4 Y⟫) ^ 2 := by
      rw [← sq, hvv]
    calc ‖mixed4 Y‖ ^ 2 * ‖mixed4 Y‖ ^ 2
        = (∑ i, beta4 Y i * ⟪flat4 Y i, mixed4 Y⟫) ^ 2 := hsq
      _ ≤ betaSum Y * ∑ i, ⟪flat4 Y i, mixed4 Y⟫ ^ 2 := hcs
      _ ≤ betaSum Y * (2 * ‖mixed4 Y‖ ^ 2) := by
          apply mul_le_mul_of_nonneg_left hsumY (betaSum_nonneg Y)
  by_cases hzero : ‖mixed4 Y‖ ^ 2 = 0
  · rw [hzero]
    nlinarith [betaSum_nonneg Y]
  · have hpos : 0 < ‖mixed4 Y‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hzero)
    nlinarith [hX, hpos]

lemma Pval_le_two_L (hM340 : M340) {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hbest : bestLayers X Y Z h) (hhpos : 0 < h) :
    Pval h Y ≤ 2 * betaSum Y := by
  have hmle := mixed4_norm_sq_le hM340 hbest hhpos
  obtain ⟨hcap, hbh, hnorm, hsY, hsZ⟩ := hbest
  rw [← mixed4_norm_sq Y h hnorm.2.1 hhpos (Y_norm_sq_eq_three hcap hnorm)]
  exact hmle

lemma pval_eq_inner_Z0 {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hcap : capped8 X) (hnorm : normalizedFour X Y Z h) (hhpos : 0 < h) :
    ⟪flat4 Z 0, mixed4 Z⟫ = pval0 h Z :=
  pval_eq_inner0 Z h (centerZ_norm_sq hnorm) hhpos (Z_norm_sq_eq_three hcap hnorm)

lemma pval_eq_inner_Z1 {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hcap : capped8 X) (hnorm : normalizedFour X Y Z h) (hhpos : 0 < h) :
    ⟪flat4 Z 1, mixed4 Z⟫ = pval1 h Z :=
  pval_eq_inner1 Z h (centerZ_norm_sq hnorm) hhpos (Z_norm_sq_eq_three hcap hnorm)

lemma pval_eq_inner_Z2 {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hcap : capped8 X) (hnorm : normalizedFour X Y Z h) (hhpos : 0 < h) :
    ⟪flat4 Z 2, mixed4 Z⟫ = pval2 h Z :=
  pval_eq_inner2 Z h (centerZ_norm_sq hnorm) hhpos (Z_norm_sq_eq_three hcap hnorm)

lemma R2_sum_eq (hM340 : M340) {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hbest : bestLayers X Y Z h) (hhpos : 0 < h) :
    (pval0 h Y ^ 2 + pval1 h Y ^ 2 + pval2 h Y ^ 2) +
      (pval0 h Z ^ 2 + pval1 h Z ^ 2 + pval2 h Z ^ 2) = 2 * Pval h Y := by
  have h340 := hM340 X Y Z h hbest
  obtain ⟨hcap, hbh, hnorm, hsY, hsZ⟩ := hbest
  obtain ⟨hmix, hquad, _⟩ := h340
  have hY0 := pval_eq_inner0 Y h hnorm.2.1 hhpos (Y_norm_sq_eq_three hcap hnorm)
  have hY1 := pval_eq_inner1 Y h hnorm.2.1 hhpos (Y_norm_sq_eq_three hcap hnorm)
  have hY2 := pval_eq_inner2 Y h hnorm.2.1 hhpos (Y_norm_sq_eq_three hcap hnorm)
  have hZ0 := pval_eq_inner_Z0 hcap hnorm hhpos
  have hZ1 := pval_eq_inner_Z1 hcap hnorm hhpos
  have hZ2 := pval_eq_inner_Z2 hcap hnorm hhpos
  rw [← hY0, ← hY1, ← hY2, ← hZ0, ← hZ1, ← hZ2]
  rw [hmix]
  have hv : ⟪mixed4 Z, center4 Y⟫ = 0 := mixed4_Z_inner_centerY hnorm hhpos
  have hq := hquad (mixed4 Z) hv
  simp only [Fin.sum_univ_three] at hq
  ring_nf at hq ⊢
  rw [hq]
  rw [← hmix, ← mixed4_norm_sq Y h hnorm.2.1 hhpos (Y_norm_sq_eq_three hcap hnorm)]

lemma point_horiz_eq (Y : Points 4) (h : ℝ) (hh : ‖center4 Y‖ ^ 2 = h) (hhpos : 0 < h)
    (i : Fin 4) :
    Y i - (⟪Y i, center4 Y⟫ / h) • center4 Y =
      ∑ a : Fin 3, signs4 i a • flat4 Y a := by
  have hYc : ⟪Y i, center4 Y⟫ = h + signedSum Y i := by
    rw [real_inner_comm]
    exact center_inner_eq Y h hh i
  have hS : (∑ a : Fin 3, signs4 i a • flat4 Y a) =
      (∑ a : Fin 3, signs4 i a • axis4 Y a) -
        ((∑ a : Fin 3, signs4 i a * beta4 Y a) / h) • center4 Y := by
    calc
      (∑ a : Fin 3, signs4 i a • flat4 Y a)
          = ∑ a : Fin 3, (signs4 i a • axis4 Y a -
              (signs4 i a * beta4 Y a / h) • center4 Y) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            unfold flat4
            rw [hh, smul_sub, smul_smul]
            congr 1
            congr 1
            field_simp [hhpos.ne']
      _ = (∑ a : Fin 3, signs4 i a • axis4 Y a) -
            ∑ a : Fin 3, (signs4 i a * beta4 Y a / h) • center4 Y := by
            rw [Finset.sum_sub_distrib]
      _ = (∑ a : Fin 3, signs4 i a • axis4 Y a) -
            ((∑ a : Fin 3, signs4 i a * beta4 Y a) / h) • center4 Y := by
            congr 1
            rw [Finset.sum_div, Finset.sum_smul]
  rw [hS, hYc, expansion_eq4 Y i]
  have hsum : signedSum Y i = ∑ a : Fin 3, signs4 i a * beta4 Y a := rfl
  rw [hsum]
  have hc : (h + ∑ a : Fin 3, signs4 i a * beta4 Y a) / h =
      1 + (∑ a : Fin 3, signs4 i a * beta4 Y a) / h := by
    field_simp
  rw [hc, add_smul, one_smul]
  abel


/-! ## Initial root-box containment for the twenty M341 roots -/

/-- Real interval bounds of one layer at the root, multiplied by `D0 = 2^26`. -/
def ScaledBoxD0 (h : ℝ) (L : Points 4) : Prop :=
  0 ≤ (D0 : ℝ) * lW L ∧ (D0 : ℝ) * lW L ≤ 3 * (D0 : ℝ) / 4 ∧
  0 ≤ (D0 : ℝ) * lG (1 - h) L ∧ (D0 : ℝ) * lG (1 - h) L ≤ (D0 : ℝ) / 2 ∧
  0 ≤ (D0 : ℝ) * lF (1 - h) L ∧ (D0 : ℝ) * lF (1 - h) L ≤ 3 * (D0 : ℝ) / 4 ∧
  0 ≤ (D0 : ℝ) * lb L ∧ (D0 : ℝ) * lb L ≤ (D0 : ℝ) / 4 ∧
  -3 * (D0 : ℝ) / 8 ≤ (D0 : ℝ) * lc L ∧ (D0 : ℝ) * lc L ≤ 3 * (D0 : ℝ) / 8 ∧
  0 ≤ (D0 : ℝ) * la L ∧ (D0 : ℝ) * la L ≤ 5 * (D0 : ℝ) / 8

lemma D0_pos : (0 : ℝ) < (D0 : ℝ) := by norm_num [D0]

lemma scaledBox_of_layerInit {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hM337 : M337) (hbest : bestLayers X Y Z h)
    (hd1 : 1/20 ≤ 1 - h) (hd2 : 1 - h ≤ 1/4) :
    ScaledBoxD0 h Y ∧ ScaledBoxD0 h Z := by
  have hY := layer_init_Y hM337 hbest hd1 hd2
  have hZ := layer_init_Z hM337 hbest hd1 hd2
  have mk : ∀ L : Points 4, LayerInit h L → ScaledBoxD0 h L := by
    intro L hL
    obtain ⟨_, _, _, hW0, hb0, ha0, hg0, hg12, hgf, hf34, hW34,
      hpb, hpc, _, _, _, _, hb14, hc38, ha58, _⟩ := hL
    have hD : (0 : ℝ) < (D0 : ℝ) := D0_pos
    have hc := abs_le.mp hc38
    have hf0 : 0 ≤ lF (1 - h) L := le_trans hg0 hgf
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact mul_nonneg hD.le hW0
    · have := mul_le_mul_of_nonneg_left hW34 hD.le; linarith
    · exact mul_nonneg hD.le hg0
    · have := mul_le_mul_of_nonneg_left hg12 hD.le; linarith
    · exact mul_nonneg hD.le hf0
    · have := mul_le_mul_of_nonneg_left hf34 hD.le; linarith
    · exact mul_nonneg hD.le hb0
    · have := mul_le_mul_of_nonneg_left hb14 hD.le; linarith
    · have := mul_le_mul_of_nonneg_left hc.1 hD.le; linarith
    · have := mul_le_mul_of_nonneg_left hc.2 hD.le; linarith
    · exact mul_nonneg hD.le ha0
    · have := mul_le_mul_of_nonneg_left ha58 hD.le; linarith
  exact ⟨mk Y hY, mk Z hZ⟩

/-- Complete initial interface for M341: the twenty closed root boxes,
both layers' scaled initial intervals, and the two vertical moment bounds. -/
theorem initial_box_contains
    (hM336 : M336) (hM337 : M337) (hM338 : M338)
    {X : Points 8} {h : ℝ} (hcap : capped8 X) (hbh : bestHeight X h)
    (hd1 : 1/20 ≤ 1 - h) (hd2 : 1 - h ≤ 1/4) :
    ∃ Y Z : Points 4,
      bestLayers X Y Z h ∧ betaSum Y ≤ betaSum Z ∧
      (∃ n : ℤ, 5 ≤ n ∧ n ≤ 24 ∧
        (rootLo n : ℝ) ≤ (D0 : ℝ) * (1 - h) ∧
        (D0 : ℝ) * (1 - h) ≤ (rootHi n : ℝ)) ∧
      ScaledBoxD0 h Y ∧ ScaledBoxD0 h Z ∧
      0 ≤ (D0 : ℝ) * betaSum Y ∧
      (D0 : ℝ) * betaSum Y ≤ (D0 : ℝ) * ((1 - h) * h) ∧
      (D0 : ℝ) * ((1 - h) * h) ≤ (D0 : ℝ) * betaSum Z ∧
      (D0 : ℝ) * betaSum Z ≤ 2 * ((D0 : ℝ) * ((1 - h) * h)) := by
  obtain ⟨Y, Z, hbest, hle⟩ := hM336 X h hcap hbh
  have hroots := root_cover (1 - h) hd1 hd2
  have hboxes := scaledBox_of_layerInit hM337 hbest hd1 hd2
  have hL := two_layer_bounds hM337 hM338 hbest hle hd1 hd2
  obtain ⟨hsum, hLY, hLZ, hLY0, hLZ0⟩ := hL
  have hD : (0 : ℝ) < (D0 : ℝ) := D0_pos
  refine ⟨Y, Z, hbest, hle, hroots, hboxes.1, hboxes.2, ?_, ?_, ?_, ?_⟩
  · exact mul_nonneg hD.le hLY0
  · exact mul_le_mul_of_nonneg_left hLY hD.le
  · exact mul_le_mul_of_nonneg_left hLZ hD.le
  · have hLZup : betaSum Z ≤ 2 * ((1 - h) * h) := by linarith [hsum, hLY0]
    have := mul_le_mul_of_nonneg_left hLZup hD.le
    linarith


/-! ## Remaining real relations consumed by `Lay::check` -/

lemma layer_two_f_le (hM337 : M337) {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hbest : bestLayers X Y Z h) (hd1 : 1/20 ≤ 1 - h) (hd2 : 1 - h ≤ 1/4) :
    2 * lF (1 - h) Y ≤ 1 + 2 * (1 - h) - lG (1 - h) Y := by
  have h := layer_init_Y hM337 hbest hd1 hd2
  obtain ⟨hsum, _, hVW, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := h
  simp only [lU, lV, lW] at hsum hVW
  simp only [lF, lG, lU, lV, lW]
  linarith

lemma layer_two_f_le_Z (hM337 : M337) {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hbest : bestLayers X Y Z h) (hd1 : 1/20 ≤ 1 - h) (hd2 : 1 - h ≤ 1/4) :
    2 * lF (1 - h) Z ≤ 1 + 2 * (1 - h) - lG (1 - h) Z :=
  layer_two_f_le hM337 (bestLayers_exchange hbest) hd1 hd2

lemma layer_bc_sq (hM337 : M337) {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hbest : bestLayers X Y Z h) (hd1 : 1/20 ≤ 1 - h) (hd2 : 1 - h ≤ 1/4) :
    lb Y ^ 2 + lc Y ^ 2 = lL Y - la Y ^ 2 := by
  have h := layer_init_Y hM337 hbest hd1 hd2
  have hLs := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  linarith

lemma layer_bc_sq_Z (hM337 : M337) {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hbest : bestLayers X Y Z h) (hd1 : 1/20 ≤ 1 - h) (hd2 : 1 - h ≤ 1/4) :
    lb Z ^ 2 + lc Z ^ 2 = lL Z - la Z ^ 2 :=
  layer_bc_sq hM337 (bestLayers_exchange hbest) hd1 hd2

lemma layer_Q_bounds (hM337 : M337) {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hbest : bestLayers X Y Z h) (hd1 : 1/20 ≤ 1 - h) (hd2 : 1 - h ≤ 1/4) :
    0 ≤ h * lW Y - la Y ^ 2 ∧ h * lW Y - la Y ^ 2 ≤ 1 := by
  have hb := layer_bounds (Z := Z) hM337 hbest hd1 hd2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hW34, _, _, _, _, _, _, _, _, _, ha2⟩ := hb
  have hh0 : 0 ≤ h := by linarith
  constructor
  · nlinarith [ha2]
  · have hWle : h * lW Y ≤ 1 := by nlinarith [hh0, hW34, hd1]
    nlinarith [hWle, sq_nonneg (la Y)]

lemma layer_Q_bounds_Z (hM337 : M337) {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hbest : bestLayers X Y Z h) (hd1 : 1/20 ≤ 1 - h) (hd2 : 1 - h ≤ 1/4) :
    0 ≤ h * lW Z - la Z ^ 2 ∧ h * lW Z - la Z ^ 2 ≤ 1 :=
  layer_Q_bounds (Z := Y) hM337 (bestLayers_exchange hbest) hd1 hd2

lemma R22_eq_Q (h : ℝ) (Y : Points 4) (hh : h ≠ 0) :
    R22 h Y = (h * lW Y - la Y ^ 2) / h := by
  unfold R22
  field_simp [hh]

lemma layer_R_bounds_generic {Y : Points 4} {h : ℝ}
    (hh : ‖center4 Y‖ ^ 2 = h) (hhpos : 0 < h)
    (hn : ∀ i : Fin 4, ‖Y i‖ ^ 2 = 3)
    (hU0 : 0 ≤ lU Y) (hV0 : 0 ≤ lV Y) (hW0 : 0 ≤ lW Y)
    (hU2 : lU Y ≤ 2) (hV2 : lV Y ≤ 2) (hW2 : lW Y ≤ 2) :
    0 ≤ R00 h Y ∧ R00 h Y ≤ 2 ∧ 0 ≤ R11 h Y ∧ R11 h Y ≤ 2 ∧
      0 ≤ R22 h Y ∧ R22 h Y ≤ 2 := by
  have h0 := flat4_inner_diag0 Y h hh hhpos
  have h1 := flat4_inner_diag1 Y h hh hhpos
  have h2 := flat4_inner_diag2 Y h hh hhpos
  have hn0 : 0 ≤ ⟪flat4 Y 0, flat4 Y 0⟫ := by
    rw [real_inner_self_eq_norm_sq]; exact sq_nonneg _
  have hn1 : 0 ≤ ⟪flat4 Y 1, flat4 Y 1⟫ := by
    rw [real_inner_self_eq_norm_sq]; exact sq_nonneg _
  have hn2 : 0 ≤ ⟪flat4 Y 2, flat4 Y 2⟫ := by
    rw [real_inner_self_eq_norm_sq]; exact sq_nonneg _
  have hR00lo : 0 ≤ R00 h Y := by rw [← h0]; exact hn0
  have hR11lo : 0 ≤ R11 h Y := by rw [← h1]; exact hn1
  have hR22lo : 0 ≤ R22 h Y := by rw [← h2]; exact hn2
  have hR00up : R00 h Y ≤ 2 := by
    unfold R00
    have hq : 0 ≤ lb Y ^ 2 / h := div_nonneg (sq_nonneg _) hhpos.le
    have := hU2
    linarith
  have hR11up : R11 h Y ≤ 2 := by
    unfold R11
    have hq : 0 ≤ lc Y ^ 2 / h := div_nonneg (sq_nonneg _) hhpos.le
    have := hV2
    linarith
  have hR22up : R22 h Y ≤ 2 := by
    unfold R22
    have hq : 0 ≤ la Y ^ 2 / h := div_nonneg (sq_nonneg _) hhpos.le
    have := hW2
    linarith
  exact ⟨hR00lo, hR00up, hR11lo, hR11up, hR22lo, hR22up⟩


lemma layer_det_identity (hM337 : M337) {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hbest : bestLayers X Y Z h) :
    (lU Y * lV Y - la Y ^ 2) * (h * lW Y - la Y ^ 2) =
      (h * lU Y + lV Y * lW Y + 2 * la Y ^ 2) * lb Y ^ 2 +
      (h * lV Y + lU Y * lW Y + 2 * la Y ^ 2) * lc Y ^ 2 +
      6 * la Y * lb Y * lc Y - (lb Y ^ 2 - lc Y ^ 2) ^ 2 := by
  have h := hM337 X Y Z h hbest
  dsimp only at h
  obtain ⟨_, _, hdet⟩ := h
  simpa [lU, lV, lW, lb, lc, la] using hdet

lemma layer_det_identity_Z (hM337 : M337) {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hbest : bestLayers X Y Z h) :
    (lU Z * lV Z - la Z ^ 2) * (h * lW Z - la Z ^ 2) =
      (h * lU Z + lV Z * lW Z + 2 * la Z ^ 2) * lb Z ^ 2 +
      (h * lV Z + lU Z * lW Z + 2 * la Z ^ 2) * lc Z ^ 2 +
      6 * la Z * lb Z * lc Z - (lb Z ^ 2 - lc Z ^ 2) ^ 2 :=
  layer_det_identity hM337 (bestLayers_exchange hbest)

lemma Dval_eq_chkZ_sub (Y : Points 4) (h : ℝ) (hh : h ≠ 0)
    (hsum : lU Y + lV Y + lW Y = 2 + (1 - h)) :
    Dval h Y = 2 * lengthDeviation Y h 2 - (3 - h) ^ 2 / 3 + 4 * lL Y +
      (2 * (3 - h) - 3 * (lL Y / h)) * (lL Y / h) - 4 * Pval h Y / h := by
  have hW : aLen Y 2 = 3 - h - aLen Y 0 - aLen Y 1 := by
    have := hsum
    simp only [lU, lV, lW] at this
    linarith
  have hfg : lF (1 - h) Y - lG (1 - h) Y = aLen Y 0 - aLen Y 1 := by
    unfold lF lG lU lV; ring
  unfold Dval deltaval R22 R01 R02 R12 Tval Pval lengthDeviation lL lU lV lW lb lc la
  simp only [betaSum, Fin.sum_univ_three]
  rw [hfg, hW]
  field_simp [hh]
  ring

lemma Dval_eq_Z (hM337 : M337) (hM338 : M338) (hM340 : M340)
    {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hbest : bestLayers X Y Z h) (hle : betaSum Y ≤ betaSum Z)
    (hd1 : 1/20 ≤ 1 - h) (hd2 : 1 - h ≤ 1/4) :
    Dval h Y = Dval h Z := by
  have hpos : 0 < h := by linarith
  have hne : h ≠ 0 := hpos.ne'
  have hsumY : lU Y + lV Y + lW Y = 2 + (1 - h) := by
    have h := hM337 X Y Z h hbest
    dsimp only at h
    obtain ⟨hs, _, _⟩ := h
    simp only [lU, lV, lW]
    linarith
  have hsumZ : lU Z + lV Z + lW Z = 2 + (1 - h) := by
    have h := hM337 X Z Y h (bestLayers_exchange hbest)
    dsimp only at h
    obtain ⟨hs, _, _⟩ := h
    simp only [lU, lV, lW]
    linarith
  have hDY := Dval_eq_chkZ_sub Y h hne hsumY
  have hDZ := Dval_eq_chkZ_sub Z h hne hsumZ
  have h338 := hM338 X Y Z h hbest
  obtain ⟨hbtot, hdev, _, _⟩ := h338
  have hLtot := two_layer_bounds hM337 hM338 hbest hle hd1 hd2
  obtain ⟨hsumL, _, _, _, _⟩ := hLtot
  have hP := Pval_eq_Pval_Z hM340 hbest hpos
  have hLY : lL Y = betaSum Y := rfl
  have hLZ : lL Z = betaSum Z := rfl
  rw [hDY, hDZ, hP]
  have hdev' : lengthDeviation Y h 2 + 4 * betaSum Y =
      lengthDeviation Z h 2 + 4 * betaSum Z := hdev
  have hsumL' : betaSum Y + betaSum Z = 2 * (1 - h) * h := hbtot
  rw [← hLY, ← hLZ] at hdev' hsumL'
  have hd : (1 - h) ≠ 0 := by linarith
  field_simp [hne]
  nlinarith [hdev', hsumL']

/-! ## The 13-coordinate real vector, crude boxes and far root cover -/

/-- The 13-coordinate real vector fed to the box checker, in geometry order
`(d, g₁, f₁, W₁, b₁, c₁, a₁, g₂, f₂, W₂, b₂, c₂, a₂)`. -/
noncomputable def mkY (Y Z : Points 4) (h : ℝ) : Fin 13 → ℝ :=
  ![1 - h,
    lG (1 - h) Y, lF (1 - h) Y, lW Y, lb Y, lc Y, la Y,
    lG (1 - h) Z, lF (1 - h) Z, lW Z, lb Z, lc Z, la Z]

lemma mkY_apply0 (Y Z : Points 4) (h : ℝ) : mkY Y Z h 0 = 1 - h := rfl
lemma mkY_apply1 (Y Z : Points 4) (h : ℝ) : mkY Y Z h 1 = lG (1 - h) Y := rfl
lemma mkY_apply2 (Y Z : Points 4) (h : ℝ) : mkY Y Z h 2 = lF (1 - h) Y := rfl
lemma mkY_apply3 (Y Z : Points 4) (h : ℝ) : mkY Y Z h 3 = lW Y := rfl
lemma mkY_apply4 (Y Z : Points 4) (h : ℝ) : mkY Y Z h 4 = lb Y := rfl
lemma mkY_apply5 (Y Z : Points 4) (h : ℝ) : mkY Y Z h 5 = lc Y := rfl
lemma mkY_apply6 (Y Z : Points 4) (h : ℝ) : mkY Y Z h 6 = la Y := rfl
lemma mkY_apply7 (Y Z : Points 4) (h : ℝ) : mkY Y Z h 7 = lG (1 - h) Z := rfl
lemma mkY_apply8 (Y Z : Points 4) (h : ℝ) : mkY Y Z h 8 = lF (1 - h) Z := rfl
lemma mkY_apply9 (Y Z : Points 4) (h : ℝ) : mkY Y Z h 9 = lW Z := rfl
lemma mkY_apply10 (Y Z : Points 4) (h : ℝ) : mkY Y Z h 10 = lb Z := rfl
lemma mkY_apply11 (Y Z : Points 4) (h : ℝ) : mkY Y Z h 11 = lc Z := rfl
lemma mkY_apply12 (Y Z : Points 4) (h : ℝ) : mkY Y Z h 12 = la Z := rfl

/-- The initial integer bounds for the thirteen coordinates of `cover.cpp`. -/
def crudeCoord : Fin 13 → ℤ × ℤ :=
  ![(0, 0), (0, D0 / 2), (0, 3 * D0 / 4), (0, 3 * D0 / 4), (0, D0 / 4),
    (-(3 * D0 / 8), 3 * D0 / 8), (0, 5 * D0 / 8),
    (0, D0 / 2), (0, 3 * D0 / 4), (0, 3 * D0 / 4), (0, D0 / 4),
    (-(3 * D0 / 8), 3 * D0 / 8), (0, 5 * D0 / 8)]

/-- The `n`-th far root box: deficit interval `[rootLo n, rootHi n]` and the
crude initial bounds for the twelve remaining layer coordinates. -/
def rootBox (n : ℤ) : Fin 13 → ℤ × ℤ :=
  fun i => if i = 0 then (rootLo n, rootHi n) else crudeCoord i

/-- Real point membership in a 13-coordinate integer box, with the fixed-point
denominator `D0 = 2^26`. -/
def RealInside (B : Fin 13 → ℤ × ℤ) (y : Fin 13 → ℝ) : Prop :=
  ∀ i, ((B i).1 : ℝ) ≤ (D0 : ℝ) * y i ∧ (D0 : ℝ) * y i ≤ ((B i).2 : ℝ)

/-- The crude initial real bounds for the twelve layer coordinates. -/
def CrudeBounds (y : Fin 13 → ℝ) : Prop :=
  ∀ i : Fin 13, i ≠ 0 →
    ((crudeCoord i).1 : ℝ) ≤ (D0 : ℝ) * y i ∧ (D0 : ℝ) * y i ≤ ((crudeCoord i).2 : ℝ)

theorem realInside_rootBox_iff (n : ℤ) (y : Fin 13 → ℝ) :
    RealInside (rootBox n) y ↔
      ((rootLo n : ℝ) ≤ (D0 : ℝ) * y 0 ∧ (D0 : ℝ) * y 0 ≤ (rootHi n : ℝ)) ∧
        CrudeBounds y := by
  unfold RealInside rootBox CrudeBounds
  constructor
  · intro h
    refine ⟨by simpa using h 0, ?_⟩
    intro i hi
    simpa [hi] using h i
  · rintro ⟨h0, hc⟩ i
    by_cases hi : i = 0
    · subst hi
      simpa using h0
    · simpa [hi] using hc i hi

/-- Every fixed-point deficit `d ∈ [1/20, 1/4]` belongs to one of the twenty
closed far root intervals `[n, n+1]/100, n = 5..24`. -/
theorem root_cover_fin20 (y0 : ℝ) (hd0 : 1 / 20 ≤ y0) (hd1 : y0 ≤ 1 / 4) :
    ∃ k : Fin 20,
      (rootLo ((k.val : ℤ) + 5) : ℝ) ≤ (D0 : ℝ) * y0 ∧
        (D0 : ℝ) * y0 ≤ (rootHi ((k.val : ℤ) + 5) : ℝ) := by
  obtain ⟨n, hn5, hn24, hlo, hhi⟩ := root_cover y0 hd0 hd1
  have hn : n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨
      n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨
      n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 := by omega
  rcases hn with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    subst h <;>
    first
    | exact ⟨⟨0, by decide⟩, by simpa using hlo, by simpa using hhi⟩
    | exact ⟨⟨1, by decide⟩, by simpa using hlo, by simpa using hhi⟩
    | exact ⟨⟨2, by decide⟩, by simpa using hlo, by simpa using hhi⟩
    | exact ⟨⟨3, by decide⟩, by simpa using hlo, by simpa using hhi⟩
    | exact ⟨⟨4, by decide⟩, by simpa using hlo, by simpa using hhi⟩
    | exact ⟨⟨5, by decide⟩, by simpa using hlo, by simpa using hhi⟩
    | exact ⟨⟨6, by decide⟩, by simpa using hlo, by simpa using hhi⟩
    | exact ⟨⟨7, by decide⟩, by simpa using hlo, by simpa using hhi⟩
    | exact ⟨⟨8, by decide⟩, by simpa using hlo, by simpa using hhi⟩
    | exact ⟨⟨9, by decide⟩, by simpa using hlo, by simpa using hhi⟩
    | exact ⟨⟨10, by decide⟩, by simpa using hlo, by simpa using hhi⟩
    | exact ⟨⟨11, by decide⟩, by simpa using hlo, by simpa using hhi⟩
    | exact ⟨⟨12, by decide⟩, by simpa using hlo, by simpa using hhi⟩
    | exact ⟨⟨13, by decide⟩, by simpa using hlo, by simpa using hhi⟩
    | exact ⟨⟨14, by decide⟩, by simpa using hlo, by simpa using hhi⟩
    | exact ⟨⟨15, by decide⟩, by simpa using hlo, by simpa using hhi⟩
    | exact ⟨⟨16, by decide⟩, by simpa using hlo, by simpa using hhi⟩
    | exact ⟨⟨17, by decide⟩, by simpa using hlo, by simpa using hhi⟩
    | exact ⟨⟨18, by decide⟩, by simpa using hlo, by simpa using hhi⟩
    | exact ⟨⟨19, by decide⟩, by simpa using hlo, by simpa using hhi⟩

/-- If `y 0 ∈ [1/20, 1/4]` and `y` satisfies the crude layer bounds, then `y`
belongs to one of the twenty closed far root boxes. -/
theorem mem_some_rootBox_far (y : Fin 13 → ℝ)
    (hd0 : 1 / 20 ≤ y 0) (hd1 : y 0 ≤ 1 / 4) (hcrude : CrudeBounds y) :
    ∃ k : Fin 20, RealInside (rootBox ((k.val : ℤ) + 5)) y := by
  obtain ⟨k, hlo, hhi⟩ := root_cover_fin20 (y 0) hd0 hd1
  exact ⟨k, (realInside_rootBox_iff ((k.val : ℤ) + 5) y).2 ⟨⟨hlo, hhi⟩, hcrude⟩⟩

theorem crudeBounds_mkY {Y Z : Points 4} {h : ℝ}
    (hY : ScaledBoxD0 h Y) (hZ : ScaledBoxD0 h Z) :
    CrudeBounds (mkY Y Z h) := by
  have hD : (D0 : ℝ) = 67108864 := by norm_num [D0]
  intro i hi
  fin_cases i
  · exact absurd rfl hi
  · rcases hY with ⟨_, _, hg0, hg1, _, _, _, _, _, _, _, _⟩
    simp [crudeCoord, mkY, hD]
    norm_num [D0] at *
    constructor <;> linarith
  · rcases hY with ⟨_, _, _, _, hf0, hf1, _, _, _, _, _, _⟩
    simp [crudeCoord, mkY, hD]
    norm_num [D0] at *
    constructor <;> linarith
  · rcases hY with ⟨hW0, hW1, _, _, _, _, _, _, _, _, _, _⟩
    simp [crudeCoord, mkY, hD]
    norm_num [D0] at *
    constructor <;> linarith
  · rcases hY with ⟨_, _, _, _, _, _, hb0, hb1, _, _, _, _⟩
    simp [crudeCoord, mkY, hD]
    norm_num [D0] at *
    constructor <;> linarith
  · rcases hY with ⟨_, _, _, _, _, _, _, _, hc0, hc1, _, _⟩
    simp [crudeCoord, mkY, hD]
    norm_num [D0] at *
    constructor <;> linarith
  · rcases hY with ⟨_, _, _, _, _, _, _, _, _, _, ha0, ha1⟩
    simp [crudeCoord, mkY, hD]
    norm_num [D0] at *
    constructor <;> linarith
  · rcases hZ with ⟨_, _, hg0, hg1, _, _, _, _, _, _, _, _⟩
    simp [crudeCoord, mkY, hD]
    norm_num [D0] at *
    constructor <;> linarith
  · rcases hZ with ⟨_, _, _, _, hf0, hf1, _, _, _, _, _, _⟩
    simp [crudeCoord, mkY, hD]
    norm_num [D0] at *
    constructor <;> linarith
  · rcases hZ with ⟨hW0, hW1, _, _, _, _, _, _, _, _, _, _⟩
    simp [crudeCoord, mkY, hD]
    norm_num [D0] at *
    constructor <;> linarith
  · rcases hZ with ⟨_, _, _, _, _, _, hb0, hb1, _, _, _, _⟩
    simp [crudeCoord, mkY, hD]
    norm_num [D0] at *
    constructor <;> linarith
  · rcases hZ with ⟨_, _, _, _, _, _, _, _, hc0, hc1, _, _⟩
    simp [crudeCoord, mkY, hD]
    norm_num [D0] at *
    constructor <;> linarith
  · rcases hZ with ⟨_, _, _, _, _, _, _, _, _, _, ha0, ha1⟩
    simp [crudeCoord, mkY, hD]
    norm_num [D0] at *
    constructor <;> linarith

/-! ## Real checker invariants at the far entry (d ≤ 1/4) -/

/-- Real invariants of one layer used by the checker (`BasicInv` of the M342
near development, with the far upper bound `d ≤ 1/4`). -/
structure BasicInv (d H U V W b c a : ℝ) : Prop where
  hH : H = 1 - d
  hHpos : 0 < H
  hd0 : 0 < d
  hdhi : d ≤ 1 / 4
  sum : U + V + W = 2 + d
  hVU : V ≤ U
  hWV : W ≤ V
  hW0 : 0 ≤ W
  hW34 : W ≤ 3 / 4
  hb0 : 0 ≤ b
  hb14 : b ≤ 1 / 4
  ha0 : 0 ≤ a
  ha58 : a ≤ 5 / 8
  hc38 : |c| ≤ 3 / 8
  h2b : 2 * b ≤ 1 + d - U
  h2c : 2 * |c| ≤ 1 + d - V
  h2a : 2 * a ≤ 1 + d - W
  ha2 : a ^ 2 ≤ W * H
  hdet : (U * V - a ^ 2) * (H * W - a ^ 2) =
    (H * U + V * W + 2 * a ^ 2) * b ^ 2 +
    (H * V + U * W + 2 * a ^ 2) * c ^ 2 +
    6 * a * b * c - (b ^ 2 - c ^ 2) ^ 2

lemma BasicInv.gf_eq {d H U V W b c a : ℝ} (h : BasicInv d H U V W b c a) :
    (1 + d - U) + (1 + d - V) = d + W := by
  have := h.sum
  linarith

lemma BasicInv.V_eq {d H U V W b c a : ℝ} (h : BasicInv d H U V W b c a) :
    V = 1 + (1 + d - U) - W := by
  have := h.sum
  linarith

/-- `BasicInv` for the first layer `Y`, from `M337` and the far deficit range. -/
lemma basicInv_Y (hM337 : M337) {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hbest : bestLayers X Y Z h) (hd1 : 1/20 ≤ 1 - h) (hd2 : 1 - h ≤ 1/4) :
    BasicInv (1 - h) h (lU Y) (lV Y) (lW Y) (lb Y) (lc Y) (la Y) := by
  have H := layer_bounds hM337 hbest hd1 hd2
  obtain ⟨hsum, hVU, hWV, hW0, hb0, ha0, hg0, hgle, hgf, hf32, hW34,
    hpb, hpc, hpa, hident, hVident, hLs, hb14, hc38, ha58, ha2⟩ := H
  exact ⟨by ring, by linarith, by linarith, hd2, hsum, hVU, hWV, hW0, hW34,
    hb0, hb14, ha0, ha58, hc38, hpb, hpc, hpa, ha2, layer_det_identity hM337 hbest⟩

/-- `BasicInv` for the second layer `Z`. -/
lemma basicInv_Z (hM337 : M337) {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hbest : bestLayers X Y Z h) (hd1 : 1/20 ≤ 1 - h) (hd2 : 1 - h ≤ 1/4) :
    BasicInv (1 - h) h (lU Z) (lV Z) (lW Z) (lb Z) (lc Z) (la Z) :=
  basicInv_Y hM337 (bestLayers_exchange hbest) hd1 hd2

/-- The real checker `Ecost` expression of one layer. -/
def EcostR (d : ℝ) (L : Points 4) : ℝ :=
  3 / 2 * (((2 + d) / 3) - lW L) ^ 2 + (1 / 2) * (lF d L - lG d L) ^ 2

/-- `Ecost` equals the squared length deviation sum. -/
lemma EcostR_eq_lengthDeviation (Y : Points 4) (h : ℝ)
    (hsum : lU Y + lV Y + lW Y = 2 + (1 - h)) :
    EcostR (1 - h) Y = lengthDeviation Y h 2 := by
  simp only [lU, lV, lW, lF, lG, EcostR, lengthDeviation, Fin.sum_univ_three] at hsum ⊢
  have hU : aLen Y 0 = 2 + (1 - h) - aLen Y 1 - aLen Y 2 := by linarith
  rw [hU]
  ring

/-- `Z = (2+d)/3 - W` lies in `[0, 3/4]` for one layer. -/
lemma layer_Z_bounds (hM337 : M337) {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hbest : bestLayers X Y Z h) (hd1 : 1/20 ≤ 1 - h) (hd2 : 1 - h ≤ 1/4) :
    0 ≤ (2 + (1 - h)) / 3 - lW Y ∧ (2 + (1 - h)) / 3 - lW Y ≤ 3 / 4 := by
  have H := layer_bounds hM337 hbest hd1 hd2
  obtain ⟨hsum, hVU, hWV, hW0, _, _, _, _, _, _, hW34, _⟩ := H
  simp only [lW] at hsum hVU hWV hW0 hW34 ⊢
  have h3 : 3 * aLen Y 2 ≤ 2 + (1 - h) := by linarith
  constructor <;> linarith

/-- `r = f - g = U - V` lies in `[0, 1+d]` for one layer. -/
lemma layer_r_bounds (hM337 : M337) {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hbest : bestLayers X Y Z h) (hd1 : 1/20 ≤ 1 - h) (hd2 : 1 - h ≤ 1/4) :
    0 ≤ lF (1 - h) Y - lG (1 - h) Y ∧
      lF (1 - h) Y - lG (1 - h) Y ≤ 1 + (1 - h) := by
  have H := layer_bounds hM337 hbest hd1 hd2
  obtain ⟨hsum, hVU, hWV, hW0, hb0, _, _, _, _, _, _, _, _, _, hident, hVident, _,
    hb14, _, _, _⟩ := H
  simp only [lF, lG, lU, lV, lW] at *
  constructor <;> linarith

/-- Crude real upper bound `Ecost ≤ 2` for one layer. -/
lemma EcostR_bounds (hM337 : M337) {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hbest : bestLayers X Y Z h) (hd1 : 1/20 ≤ 1 - h) (hd2 : 1 - h ≤ 1/4) :
    0 ≤ EcostR (1 - h) Y ∧ EcostR (1 - h) Y ≤ 2 := by
  have hZ := layer_Z_bounds hM337 hbest hd1 hd2
  have hr := layer_r_bounds hM337 hbest hd1 hd2
  unfold EcostR
  constructor
  · positivity
  · nlinarith [hZ.1, hZ.2, hr.1, hr.2, sq_nonneg ((2 + (1 - h)) / 3 - lW Y),
      sq_nonneg (lF (1 - h) Y - lG (1 - h) Y)]

lemma EcostR_bounds_Z (hM337 : M337) {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hbest : bestLayers X Y Z h) (hd1 : 1/20 ≤ 1 - h) (hd2 : 1 - h ≤ 1/4) :
    0 ≤ EcostR (1 - h) Z ∧ EcostR (1 - h) Z ≤ 2 :=
  EcostR_bounds hM337 (bestLayers_exchange hbest) hd1 hd2

/-- `M338` balance in `Ecost` form: the two layer `Ecost` values differ by
`4 (betaSum Z - betaSum Y)`. -/
lemma EcostR_balance (hM337 : M337) (hM338 : M338)
    {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hbest : bestLayers X Y Z h) (hd1 : 1/20 ≤ 1 - h) (hd2 : 1 - h ≤ 1/4) :
    EcostR (1 - h) Y - EcostR (1 - h) Z = 4 * (betaSum Z - betaSum Y) := by
  have hy := layer_bounds hM337 hbest hd1 hd2
  have hz := layer_bounds hM337 (bestLayers_exchange hbest) hd1 hd2
  obtain ⟨hsumy, _⟩ := hy
  obtain ⟨hsumz, _⟩ := hz
  rw [EcostR_eq_lengthDeviation Y h hsumy, EcostR_eq_lengthDeviation Z h hsumz]
  have h338 := hM338 X Y Z h hbest
  linarith [h338.2.1]

/-- The real split gap `(Ecost Y - Ecost Z)/8` equals `(betaSum Z - betaSum Y)/2`
and lies in `[0,1]`. -/
lemma gap_identities (hM337 : M337) (hM338 : M338)
    {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hbest : bestLayers X Y Z h) (hle : betaSum Y ≤ betaSum Z)
    (hd1 : 1/20 ≤ 1 - h) (hd2 : 1 - h ≤ 1/4) :
    (EcostR (1 - h) Y - EcostR (1 - h) Z) / 8 = (betaSum Z - betaSum Y) / 2 ∧
    0 ≤ (EcostR (1 - h) Y - EcostR (1 - h) Z) / 8 ∧
    (EcostR (1 - h) Y - EcostR (1 - h) Z) / 8 ≤ 1 ∧
    (1 - h) * h - (EcostR (1 - h) Y - EcostR (1 - h) Z) / 8 = betaSum Y ∧
    (1 - h) * h + (EcostR (1 - h) Y - EcostR (1 - h) Z) / 8 = betaSum Z := by
  have hbal := EcostR_balance hM337 hM338 hbest hd1 hd2
  have htot := (two_layer_bounds hM337 hM338 hbest hle hd1 hd2).1
  have hY := EcostR_bounds hM337 hbest hd1 hd2
  have hZ := EcostR_bounds_Z hM337 hbest hd1 hd2
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- `chkSecondOne` re-entry identities: the `e` computed from the other
layer's `Ecost` and `8 (dH - L)` equals the current layer's `Ecost`. -/
lemma chkSecondOne_e (hM337 : M337) (hM338 : M338)
    {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hbest : bestLayers X Y Z h) (hle : betaSum Y ≤ betaSum Z)
    (hd1 : 1/20 ≤ 1 - h) (hd2 : 1 - h ≤ 1/4) :
    EcostR (1 - h) Z + 8 * ((1 - h) * h - betaSum Y) = EcostR (1 - h) Y ∧
    EcostR (1 - h) Y + 8 * ((1 - h) * h - betaSum Z) = EcostR (1 - h) Z := by
  have hbal := EcostR_balance hM337 hM338 hbest hd1 hd2
  have htot := (two_layer_bounds hM337 hM338 hbest hle hd1 hd2).1
  constructor <;> linarith

/-- `chkSecondOne` square identity: `(2 e - r^2)/3 = ((2+d)/3 - W)^2`. -/
lemma chkSecondOne_sq (Y : Points 4) (h : ℝ) :
    (2 * EcostR (1 - h) Y - (lF (1 - h) Y - lG (1 - h) Y) ^ 2) / 3 =
      ((2 + (1 - h)) / 3 - lW Y) ^ 2 := by
  unfold EcostR
  ring

/-! ## Length-deviation moments, `cmom` and the `delta` budget -/

/-- `Z = (3-h)/3 - W` of a layer. -/
def mdevZ (Y : Points 4) (h : ℝ) : ℝ := (3 - h) / 3 - lW Y
/-- `r = U - V` of a layer. -/
def mdevR (Y : Points 4) : ℝ := lU Y - lV Y
/-- Quadratic length-deviation energy (`= EcostR`). -/
def mdevE (Y : Points 4) (h : ℝ) : ℝ := (3 * mdevZ Y h ^ 2 + mdevR Y ^ 2) / 2
/-- Cubic length-deviation moment contribution. -/
def mdevC (Y : Points 4) (h : ℝ) : ℝ :=
  3 * mdevZ Y h * (mdevR Y ^ 2 - mdevZ Y h ^ 2) / 4

lemma EcostR_eq_mdevE (Y : Points 4) (h : ℝ) : EcostR (1 - h) Y = mdevE Y h := by
  simp only [EcostR, mdevE, mdevZ, mdevR, lU, lV, lW, lF, lG]
  ring

lemma lengthDeviation_two_eq (Y : Points 4) {h : ℝ}
    (hsum : lU Y + lV Y + lW Y = 2 + (1 - h)) :
    lengthDeviation Y h 2 = mdevE Y h := by
  rw [← EcostR_eq_lengthDeviation Y h hsum, EcostR_eq_mdevE]

lemma lengthDeviation_three_eq (Y : Points 4) {h : ℝ}
    (hsum : lU Y + lV Y + lW Y = 2 + (1 - h)) :
    lengthDeviation Y h 3 = mdevC Y h := by
  simp only [lengthDeviation, Fin.sum_univ_three, mdevC, mdevZ, mdevR, lU, lV, lW] at hsum ⊢
  have hW : aLen Y 2 = 3 - h - aLen Y 0 - aLen Y 1 := by linarith
  rw [hW]
  ring

/-- The `(7c)` deviation budget `delta_l = sum_i (g_i^2 - 4 beta_i^2)`. -/
def mdevDelta (Y : Points 4) (h : ℝ) : ℝ :=
  (1 - 4 * (1 - h)) ^ 2 / 3 + mdevE Y h + 4 * ((1 - h) * h - betaSum Y)

lemma delta_eq_sum (Y : Points 4) {h : ℝ}
    (hsum : lU Y + lV Y + lW Y = 2 + (1 - h)) :
    (∑ i : Fin 3, ((1 + (1 - h) - aLen Y i) ^ 2 - 4 * beta4 Y i ^ 2))
      = mdevDelta Y h := by
  simp only [mdevDelta, mdevE, mdevZ, mdevR, betaSum, lU, lV, lW] at hsum ⊢
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  have hW : aLen Y 2 = 3 - h - aLen Y 0 - aLen Y 1 := by linarith
  rw [hW]
  ring

/-- The scalar constant `G(d)` of `cmom`. -/
def cmomG (h : ℝ) : ℝ :=
  8 / 225 * (254 - 1347 * (1 - h) - 3090 * (1 - h) ^ 2 + 3400 * (1 - h) ^ 3)

/-- `M339` rewritten in the `Z, r` variables used by `cmom`. -/
theorem cmom_of_M339 (hM339 : M339) {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hl : bestLayers X Y Z h)
    (hUY : lU Y + lV Y + lW Y = 2 + (1 - h))
    (hUZ : lU Z + lV Z + lW Z = 2 + (1 - h)) :
    0 ≤ cmomG h + (41 / 5 - 4 * (1 - h)) * (mdevE Y h + mdevE Z h)
      - 8 * (mdevC Y h + mdevC Z h) := by
  have h := hM339 X Y Z h hl
  dsimp only at h
  have hy2 := lengthDeviation_two_eq Y hUY
  have hz2 := lengthDeviation_two_eq Z hUZ
  have hy3 := lengthDeviation_three_eq Y hUY
  have hz3 := lengthDeviation_three_eq Z hUZ
  rw [hy2, hz2, hy3, hz3] at h
  unfold cmomG
  simpa using h

/-- `block` inequality in `qval` form (the real content of `block`). -/
lemma blockE_le_up (hM337 : M337) (hM338 : M338) {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hbest : bestLayers X Y Z h) :
    qval0 Y + qval1 Y - qval2 Z ≤
      4 * (2 * h - 1 - (2 * (1 - h) - lW Y - lW Z) / 4) ^ 2
        + ((lF (1 - h) Y - lG (1 - h) Y) ^ 2 +
            (lF (1 - h) Z - lG (1 - h) Z) ^ 2) / 4 :=
  block_bound hM337 hM338 hbest

/-- `M337` length sum without let-bindings. -/
lemma sum_lU_of_M337 (hM337 : M337) {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hl : bestLayers X Y Z h) :
    lU Y + lV Y + lW Y = 2 + (1 - h) := by
  have h := hM337 X Y Z h hl
  dsimp only at h
  simp only [lU, lV, lW]
  linarith [h.1]

lemma sum_lU_of_M337_Z (hM337 : M337) {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hl : bestLayers X Y Z h) :
    lU Z + lV Z + lW Z = 2 + (1 - h) :=
  sum_lU_of_M337 hM337 (bestLayers_exchange hl)

/-- `(7b)`: the two layers' `L` and `E` are determined by each other. -/
lemma layer_balance_of_M338 (hM338 : M338) {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hl : bestLayers X Y Z h) (hord : betaSum Y ≤ betaSum Z) :
    betaSum Y + betaSum Z = 2 * (1 - h) * h ∧
    lengthDeviation Y h 2 - lengthDeviation Z h 2 = 4 * (betaSum Z - betaSum Y) ∧
    betaSum Y = (1 - h) * h - (lengthDeviation Y h 2 - lengthDeviation Z h 2) / 8 ∧
    betaSum Z = (1 - h) * h + (lengthDeviation Y h 2 - lengthDeviation Z h 2) / 8 ∧
    lengthDeviation Z h 2 ≤ lengthDeviation Y h 2 := by
  have hm := hM338 X Y Z h hl
  have h1 : betaSum Y + betaSum Z = 2 * (1 - h) * h := hm.1
  have h2 : lengthDeviation Y h 2 + 4 * betaSum Y
      = lengthDeviation Z h 2 + 4 * betaSum Z := hm.2.1
  refine ⟨h1, by linarith, by linarith, by linarith, by linarith⟩

/-- `(7c)`: each deviation budget term is at most the total `delta_l`. -/
lemma delta_term_nonneg_of_M337 (hM337 : M337) {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hl : bestLayers X Y Z h) (j : Fin 3) :
    0 ≤ (1 + (1 - h) - aLen Y j) ^ 2 - 4 * beta4 Y j ^ 2 := by
  have h337 := hM337 X Y Z h hl
  dsimp only at h337
  have hb := h337.2.1 j
  have hb' : 2 * |beta4 Y j| ≤ 1 + (1 - h) - aLen Y j := by linarith
  have h2 : (2 * |beta4 Y j|) ^ 2 = 4 * beta4 Y j ^ 2 := by
    rw [mul_pow, sq_abs]; ring
  have h1 : (2 * |beta4 Y j|) ^ 2 ≤ (1 + (1 - h) - aLen Y j) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hb' 2
  rw [h2] at h1
  linarith

lemma delta_term_nonneg_of_M337_Z (hM337 : M337) {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hl : bestLayers X Y Z h) (j : Fin 3) :
    0 ≤ (1 + (1 - h) - aLen Z j) ^ 2 - 4 * beta4 Z j ^ 2 := by
  have h337 := hM337 X Z Y h (bestLayers_exchange hl)
  dsimp only at h337
  have hb := h337.2.1 j
  have hb' : 2 * |beta4 Z j| ≤ 1 + (1 - h) - aLen Z j := by linarith
  have h2 : (2 * |beta4 Z j|) ^ 2 = 4 * beta4 Z j ^ 2 := by
    rw [mul_pow, sq_abs]; ring
  have h1 : (2 * |beta4 Z j|) ^ 2 ≤ (1 + (1 - h) - aLen Z j) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hb' 2
  rw [h2] at h1
  linarith

lemma delta_term_le_of_M337 (hM337 : M337) {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hl : bestLayers X Y Z h) (i : Fin 3) :
    (1 + (1 - h) - aLen Y i) ^ 2 - 4 * beta4 Y i ^ 2 ≤ mdevDelta Y h := by
  have hd := delta_eq_sum Y (sum_lU_of_M337 hM337 hl)
  rw [← hd]
  exact Finset.single_le_sum
    (f := fun j : Fin 3 => (1 + (1 - h) - aLen Y j) ^ 2 - 4 * beta4 Y j ^ 2)
    (fun j _ => delta_term_nonneg_of_M337 hM337 hl j)
    (Finset.mem_univ i)

lemma delta_term_le_of_M337_Z (hM337 : M337) {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hl : bestLayers X Y Z h) (i : Fin 3) :
    (1 + (1 - h) - aLen Z i) ^ 2 - 4 * beta4 Z i ^ 2 ≤ mdevDelta Z h := by
  have hd := delta_eq_sum Z (sum_lU_of_M337_Z hM337 hl)
  rw [← hd]
  exact Finset.single_le_sum
    (f := fun j : Fin 3 => (1 + (1 - h) - aLen Z j) ^ 2 - 4 * beta4 Z j ^ 2)
    (fun j _ => delta_term_nonneg_of_M337_Z hM337 hl j)
    (Finset.mem_univ i)

/-! ## Elementary algebra for the `Dval` bound and the `R2` test -/

lemma cauchy3 (X Y : Fin 3 → ℝ) :
    (∑ i, X i * Y i) ^ 2 ≤ (∑ i, X i ^ 2) * (∑ i, Y i ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3)) X Y
  simpa using h

/-- Elementary 2x2 trace-free bound: if both `C_Y` and `C_Z = 2I - C_Y` are
positive semidefinite then the squared trace-free part is in `[0,4]`. -/
lemma traceless_bound (A B D Az Bz Dz : ℝ)
    (hA : A + Az = 2) (hB : B + Bz = 2) (hD : D + Dz = 0)
    (hAn : 0 ≤ A) (hBn : 0 ≤ B) (hAzn : 0 ≤ Az) (hBzn : 0 ≤ Bz)
    (hPSDy : D ^ 2 ≤ A * B) (hPSDz : Dz ^ 2 ≤ Az * Bz) :
    0 ≤ (A - B) ^ 2 + 4 * D ^ 2 ∧ (A - B) ^ 2 + 4 * D ^ 2 ≤ 4 := by
  have hDz : Dz = -D := by linarith
  subst hDz
  have h3 : (A - B) ^ 2 + 4 * D ^ 2 ≤ 4 := by
    have h1 : (A - B) ^ 2 + 4 * D ^ 2 ≤ (A + B) ^ 2 := by nlinarith
    have h2 : (A - B) ^ 2 + 4 * D ^ 2 ≤ (4 - (A + B)) ^ 2 := by
      have hzsq : (-D) ^ 2 ≤ Az * Bz := hPSDz
      nlinarith
    nlinarith [sq_nonneg (A + B - 2)]
  exact ⟨by positivity, h3⟩

/-- Evaluation of `Dval` in adapted coordinates. -/
lemma Dval_eq_traceless (X Y : Fin 3 → ℝ) :
    2 * (∑ i : Fin 3, ∑ j : Fin 3, (X i * X j + Y i * Y j) ^ 2)
        - (∑ i : Fin 3, (X i * X i + Y i * Y i)) ^ 2
      = (∑ i, X i ^ 2) ^ 2 - 2 * (∑ i, X i ^ 2) * (∑ i, Y i ^ 2)
        + (∑ i, Y i ^ 2) ^ 2 + 4 * (∑ i, X i * Y i) ^ 2 := by
  simp only [Fin.sum_univ_three]
  ring

/-- The `chk` bound `|2 R2 - T P| ≤ P * sqrt Dval` in adapted coordinates. -/
lemma R2_test_bound (A B D u v : ℝ) :
    (2 * (A * u ^ 2 + 2 * D * u * v + B * v ^ 2) - (A + B) * (u ^ 2 + v ^ 2)) ^ 2
      ≤ ((A - B) ^ 2 + 4 * D ^ 2) * (u ^ 2 + v ^ 2) ^ 2 := by
  have hid : ((A - B) ^ 2 + 4 * D ^ 2) * (u ^ 2 + v ^ 2) ^ 2
        - (2 * (A * u ^ 2 + 2 * D * u * v + B * v ^ 2)
            - (A + B) * (u ^ 2 + v ^ 2)) ^ 2
      = ((A - B) * (2 * u * v) - 2 * D * (u ^ 2 - v ^ 2)) ^ 2 := by ring
  nlinarith [sq_nonneg ((A - B) * (2 * u * v) - 2 * D * (u ^ 2 - v ^ 2))]

/-! ## The far initial interface theorem -/

/-- Feasible real 13-vectors arising from the geometric M336–M340 data. -/
noncomputable def FeasibleY (y : Fin 13 → ℝ) : Prop :=
  ∃ (X : Points 8) (h : ℝ) (Y Z : Points 4),
    capped8 X ∧ bestHeight X h ∧ bestLayers X Y Z h ∧ betaSum Y ≤ betaSum Z ∧
      y = mkY Y Z h

/-- Every feasible far vector lies in one of the twenty closed root boxes. -/
theorem feasible_mem_some_rootBox_far
    (hM336 : M336) (hM337 : M337) (hM338 : M338)
    {X : Points 8} {h : ℝ} (hcap : capped8 X) (hbh : bestHeight X h)
    (hd1 : 1/20 ≤ 1 - h) (hd2 : 1 - h ≤ 1/4) :
    ∃ Y Z : Points 4, bestLayers X Y Z h ∧ betaSum Y ≤ betaSum Z ∧
      ∃ k : Fin 20, RealInside (rootBox ((k.val : ℤ) + 5)) (mkY Y Z h) := by
  obtain ⟨Y, Z, hbest, hle⟩ := hM336 X h hcap hbh
  have hboxes := scaledBox_of_layerInit hM337 hbest hd1 hd2
  have hcrude := crudeBounds_mkY hboxes.1 hboxes.2
  have hz0 : mkY Y Z h 0 = 1 - h := rfl
  obtain ⟨k, hk⟩ := mem_some_rootBox_far (mkY Y Z h) (by rw [hz0]; exact hd1)
    (by rw [hz0]; exact hd2) hcrude
  exact ⟨Y, Z, hbest, hle, k, hk⟩

/-- Complete far initial interface: the twenty closed root boxes, both layers'
initial intervals, the two-layer vertical moment bounds, the real single-layer
invariants `BasicInv`, and the `Dval/Pval/R2/Ecost` coupling identities. -/
theorem initial_interface_far
    (hM336 : M336) (hM337 : M337) (hM338 : M338)
    (hM339 : M339) (hM340 : M340)
    {X : Points 8} {h : ℝ} (hcap : capped8 X) (hbh : bestHeight X h)
    (hd1 : 1/20 ≤ 1 - h) (hd2 : 1 - h ≤ 1/4) :
    ∃ Y Z : Points 4,
      bestLayers X Y Z h ∧ betaSum Y ≤ betaSum Z ∧
      (∃ k : Fin 20, RealInside (rootBox ((k.val : ℤ) + 5)) (mkY Y Z h)) ∧
      ScaledBoxD0 h Y ∧ ScaledBoxD0 h Z ∧
      BasicInv (1 - h) h (lU Y) (lV Y) (lW Y) (lb Y) (lc Y) (la Y) ∧
      BasicInv (1 - h) h (lU Z) (lV Z) (lW Z) (lb Z) (lc Z) (la Z) ∧
      betaSum Y + betaSum Z = 2 * (1 - h) * h ∧
      0 ≤ betaSum Y ∧ betaSum Y ≤ (1 - h) * h ∧ (1 - h) * h ≤ betaSum Z ∧
      betaSum Z ≤ 2 * ((1 - h) * h) ∧
      Dval h Y = Dval h Z ∧ Pval h Y = Pval h Z ∧
      0 ≤ Pval h Y ∧ Pval h Y ≤ 2 * betaSum Y ∧
      (pval0 h Y ^ 2 + pval1 h Y ^ 2 + pval2 h Y ^ 2) +
        (pval0 h Z ^ 2 + pval1 h Z ^ 2 + pval2 h Z ^ 2) = 2 * Pval h Y ∧
      EcostR (1 - h) Y - EcostR (1 - h) Z = 4 * (betaSum Z - betaSum Y) ∧
      0 ≤ (EcostR (1 - h) Y - EcostR (1 - h) Z) / 8 ∧
      (EcostR (1 - h) Y - EcostR (1 - h) Z) / 8 ≤ 1 ∧
      (1 - h) * h - (EcostR (1 - h) Y - EcostR (1 - h) Z) / 8 = betaSum Y ∧
      (1 - h) * h + (EcostR (1 - h) Y - EcostR (1 - h) Z) / 8 = betaSum Z ∧
      EcostR (1 - h) Z + 8 * ((1 - h) * h - betaSum Y) = EcostR (1 - h) Y ∧
      EcostR (1 - h) Y + 8 * ((1 - h) * h - betaSum Z) = EcostR (1 - h) Z ∧
      0 ≤ EcostR (1 - h) Y ∧ EcostR (1 - h) Y ≤ 2 ∧
      0 ≤ EcostR (1 - h) Z ∧ EcostR (1 - h) Z ≤ 2 ∧
      0 ≤ cmomG h + (41 / 5 - 4 * (1 - h)) * (mdevE Y h + mdevE Z h)
        - 8 * (mdevC Y h + mdevC Z h) := by
  obtain ⟨Y, Z, hbest, hle⟩ := hM336 X h hcap hbh
  have hhpos : 0 < h := by linarith
  have hboxes := scaledBox_of_layerInit hM337 hbest hd1 hd2
  have hroots := root_cover (1 - h) hd1 hd2
  have hL := two_layer_bounds hM337 hM338 hbest hle hd1 hd2
  obtain ⟨hsumL, hLY, hLZ, hLY0, hLZ0⟩ := hL
  have hcrude := crudeBounds_mkY hboxes.1 hboxes.2
  have hz0 : mkY Y Z h 0 = 1 - h := rfl
  obtain ⟨k, hk⟩ := mem_some_rootBox_far (mkY Y Z h) (by rw [hz0]; exact hd1)
    (by rw [hz0]; exact hd2) hcrude
  have hD := Dval_eq_Z hM337 hM338 hM340 hbest hle hd1 hd2
  have hP := Pval_eq_Pval_Z hM340 hbest hhpos
  have hP0 := Pval_nonneg Y h (hbest.2.2.1.2.1) hhpos
    (Y_norm_sq_eq_three hcap hbest.2.2.1)
  have hP2 := Pval_le_two_L hM340 hbest hhpos
  have hR2 := R2_sum_eq hM340 hbest hhpos
  have hbal := EcostR_balance hM337 hM338 hbest hd1 hd2
  have hgap := gap_identities hM337 hM338 hbest hle hd1 hd2
  have hsec := chkSecondOne_e hM337 hM338 hbest hle hd1 hd2
  have hEY := EcostR_bounds hM337 hbest hd1 hd2
  have hEZ := EcostR_bounds_Z hM337 hbest hd1 hd2
  have hcmom := cmom_of_M339 hM339 hbest (sum_lU_of_M337 hM337 hbest)
    (sum_lU_of_M337_Z hM337 hbest)
  have hLZup : betaSum Z ≤ 2 * ((1 - h) * h) := by linarith
  refine ⟨Y, Z, hbest, hle, ⟨k, hk⟩, hboxes.1, hboxes.2,
    basicInv_Y hM337 hbest hd1 hd2, basicInv_Z hM337 hbest hd1 hd2,
    hsumL, hLY0, hLY, hLZ, hLZup, hD, hP, hP0, hP2, hR2, hbal,
    hgap.2.1, hgap.2.2.1, hgap.2.2.2.1, hgap.2.2.2.2, hsec.1, hsec.2,
    hEY.1, hEY.2, hEZ.1, hEZ.2, hcmom⟩

end M341FarInterface
end Sphere.Proofs
