import SphereWork.M573.Projection

/-!
The four contacts in direction a match the two parity blocks bijectively.
Averaging a mixed term gives zero by signed orthogonality. Thus all the
error in a group average is bounded by the squared transverse norm.
-/

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Filter
namespace Sphere.Work.M573
open Sphere.Tasks

def flip (a : A) (j : J) : J := ⟨(j.val ^^^ (a.val+1)) % 4, by omega⟩
def L (j : J) := idx 0 j
def R (a : A) (j : J) := idx 1 (flip a j)
def edge (X : V) (a : A) (j : J) := ⟪X (L j), X (R a j)⟫
def gap (X : V) (ε : ℝ) (a : A) (j : J) := 1/3 - ε - edge X a j
def g (X : V) (ε : ℝ) (a : A) := (∑ j, gap X ε a j) / 4

lemma gap_nonneg {X : V} {ε : ℝ} (hx : MaxLe X (1/3-ε)) (a : A) (j : J) :
    0 ≤ gap X ε a j := by
  apply sub_nonneg.mpr
  apply hx
  simp only [L, R, idx, Fin.mk_lt_mk]
  simp
  exact j.isLt.trans_le (Nat.le_add_right _ _)

lemma gap_le {X : V} {ε : ℝ} (hx : MaxLe X (1/3-ε)) (a : A) (j : J) :
    gap X ε a j ≤ 4*g X ε a := by
  unfold g
  have h := Finset.single_le_sum (s := Finset.univ) (f := gap X ε a)
    (fun b _ => gap_nonneg hx a b) (Finset.mem_univ j)
  linarith

lemma g_nonneg {X : V} {ε : ℝ} (hx : MaxLe X (1/3-ε)) (a : A) :
    0 ≤ g X ε a :=
  div_nonneg (Finset.sum_nonneg (fun j _ => gap_nonneg hx a j)) (by norm_num)

private lemma flip_sum (a : A) (v : J → ℝ) : ∑ j, v (flip a j) = ∑ j, v j := by
  fin_cases a <;> norm_num [Fin.sum_univ_four, flip] <;> ring

private def sg (a b : A) : ℝ := if b = a then -1 else 1

private lemma sign_R (a b : A) (j : J) :
    cubeSigns (R a j) b = cubeSigns (L j) b * sg a b := by
  fin_cases a <;> fin_cases b <;> fin_cases j <;>
    norm_num [L, R, idx, flip, sg, cubeSigns]

private lemma sign_L (a b : A) (j : J) :
    cubeSigns (L j) b = cubeSigns (R a j) b * sg a b := by
  rw [sign_R]
  unfold sg
  split <;> ring

lemma P_edge (X : V) (a : A) (j : J) :
    edge (P X) a j = (∑ b, m X b) - 2*D X - 2*m X a + 4*(d X a)^2 := by
  have hc (b : A) :
      P X (L j) b * P X (R a j) b =
        (m X b - 2*(d X b)^2) - (if b = a then 2*m X b - 4*(d X b)^2 else 0) := by
    have he : cubeSigns (L j) b * cubeSigns (R a j) b = sg a b := by
      rw [sign_R, ← mul_assoc, sign_sq, one_mul]
    calc
      _ = (cubeSigns (L j) b * cubeSigns (R a j) b) * (M X 0 b * M X 1 b) := by
        unfold L R
        rw [P_idx, P_idx]
        ring
      _ = _ := by
        rw [he, M_zero, M_one]
        unfold m sg
        split <;> ring
  unfold edge D
  rw [inner_coords]
  simp_rw [hc]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp
  ring

private lemma PW_edge_sum (X : V) (a : A) :
    (∑ j, ⟪P X (L j), W X (R a j)⟫) = 0 := by
  simp_rw [inner_coords]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro b _
  have he (j : J) : P X (L j) b * W X (R a j) b =
      (cubeSigns (R a j) b * W X (R a j) b) * (sg a b * M X 0 b) := by
    rw [P_apply, sign_L]
    have hb : block (L j) = 0 := block_idx _ _
    rw [hb]
    ring
  simp_rw [he]
  rw [← Finset.sum_mul]
  unfold R
  rw [flip_sum a (fun j => cubeSigns (idx 1 j) b * W X (idx 1 j) b), W_sum, zero_mul]

private lemma WP_edge_sum (X : V) (a : A) :
    (∑ j, ⟪W X (L j), P X (R a j)⟫) = 0 := by
  simp_rw [inner_coords]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro b _
  have he (j : J) : W X (L j) b * P X (R a j) b =
      (cubeSigns (L j) b * W X (L j) b) * (sg a b * M X 1 b) := by
    rw [P_apply, sign_R]
    have hb : block (R a j) = 1 := block_idx _ _
    rw [hb]
    ring
  simp_rw [he]
  rw [← Finset.sum_mul]
  unfold L
  rw [W_sum, zero_mul]

lemma edge_split (X : V) (a : A) :
    (∑ j, edge X a j) = (∑ j, edge (P X) a j) + ∑ j, edge (W X) a j := by
  have he (j : J) : edge X a j =
      edge (P X) a j + edge (W X) a j + ⟪P X (L j), W X (R a j)⟫ +
        ⟪W X (L j), P X (R a j)⟫ := by
    unfold edge
    conv => lhs; rw [← W_add_P X (L j), ← W_add_P X (R a j)]
    rw [inner_add_left, inner_add_right, inner_add_right]
    ring
  simp_rw [he]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    PW_edge_sum, WP_edge_sum, add_zero, add_zero]

lemma g_upper {X : V} {ε : ℝ} (hX : UnitPoints X) (a : A) :
    g X ε a ≤ -ε + 2*f X a + 2*(D X - 2*(d X a)^2) + 2*‖W X‖^2 := by
  have hW (j : J) : -‖W X‖^2 ≤ edge (W X) a j := by
    apply (abs_le.mp (show |edge (W X) a j| ≤ ‖W X‖^2 from ?_)).1
    rw [sq]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (norm_le_pi_norm _ _) (norm_le_pi_norm _ _) (norm_nonneg _) (norm_nonneg _))
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hW j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hsum
  have hm : 1 - (∑ b, m X b) ≤ ‖W X‖^2 := by
    rw [m_sum]
    linarith [(lenSq_bounds hX 0).2, (lenSq_bounds hX 1).2]
  unfold g gap
  rw [Finset.sum_sub_distrib, edge_split]
  simp only [P_edge, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat]
  linarith only [hsum, hm, (f_bounds X a).1]

end Sphere.Work.M573
