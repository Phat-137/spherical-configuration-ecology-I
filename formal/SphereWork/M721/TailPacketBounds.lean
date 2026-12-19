import SphereWork.M721.TailAssembly

/-! Coefficient bounds for the normalized retained tail packets. These
do not require a divided difference across coincident interval endpoints. -/
noncomputable section
namespace Sphere.Proofs.M721Work

theorem tail_pitch_error {r c p s L S : ℝ}
    (hr : 0≤r) (hc : 0≤c) (hL : 0≤L) (hS : 0<S)
    (hw : (r * |s|)*L≤S) :
    |(r^2*c*L-p*S)*s/S|≤r*c+|p*s| := by
  have hA : |(r^2*c*L)*s/S|≤r*c := by
    rw [abs_div,abs_mul,abs_of_pos hS,
      abs_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg r) hc) hL)]
    apply (div_le_iff₀ hS).mpr
    have h := mul_le_mul_of_nonneg_left hw (mul_nonneg hr hc)
    calc
      _ = (r*c)*((r * |s|)*L) := by ring
      _ ≤ _ := h
  have hB : (p*S)*s/S=p*s := by
    field_simp [hS.ne'] <;> ring
  have he : (r^2*c*L-p*S)*s/S=(r^2*c*L)*s/S-(p*S)*s/S := by ring
  rw [he,sub_eq_add_neg,hB]
  have hz := abs_add_le ((r^2*c*L)*s/S) (-((p*S)*s/S))
  rw [abs_neg,hB] at hz
  exact hz.trans (add_le_add_left hA _)

theorem tail_j_normalized {r c p s S L : ℝ}
    (hr : 0<r) (hS : 0<S) (hL : 0≤L) (hw : (r * |s|)*L≤S) :
    ∃ t : ℝ, 0≤t ∧ t≤|s|/r ∧ (c*S-p*s^2*L)/S=c-p*t := by
  obtain ⟨h0,h1⟩ := divided_tail_L_from_w hr hS hL hw
  refine ⟨s^2*(L/S),h0,h1,?_⟩
  field_simp [hS.ne'] <;> ring

theorem omitted_unsigned_angular {r c p L S : ℝ}
    (hc : 0≤c) (hp : p≤0) (hL : 0≤L) (hS : 0≤S) : 0≤r^2*c*L-p*S :=
  sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg hp hS).trans
    (mul_nonneg (mul_nonneg (sq_nonneg r) hc) hL))

lemma pair_state_zero_after_two (n : ℕ) : pairS 0 0 (n+2)=0 ∧ pairL 0 0 (n+2)=0 := by
  induction n with
  | zero => norm_num [pairS,pairL,pairState]
  | succ n ih =>
    have he : n+1+2=(n+2)+1 := by omega
    rw [he,pairS_succ 0 0 (n+2),pairL_succ 0 0 (n+2),ih.1,ih.2]
    norm_num

theorem tail_zero_weight_row {t w : ℝ} (ht : 0≤t) (hw : 0≤w) (hwt : w≤t)
    (n : ℕ) (hz : pairS t w (n+2)=0) : pairL t w (n+2)=0 := by
  have hs : t^(n+2)≤0 := hz ▸ pairS_lower ht n.succ.succ
  have ht0 : t=0 := by
    by_contra ht0
    exact (not_le_of_gt (pow_pos (lt_of_le_of_ne ht (Ne.symm ht0)) _)) hs
  have hw0 : w=0 := le_antisymm (ht0 ▸ hwt) hw
  rw [ht0,hw0]
  exact (pair_state_zero_after_two n).2

end Sphere.Proofs.M721Work
