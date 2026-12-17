import SphereTasks.Part3

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

private lemma inner_eq_sum_fin3 (x y : E) : ⟪x, y⟫ = ∑ a : Fin 3, x.ofLp a * y.ofLp a := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma signs4_sum_zero (a : Fin 3) : ∑ i : Fin 4, signs4 i a = 0 := by
  fin_cases a <;> norm_num [signs4, Fin.sum_univ_four]

private lemma signs4_sum_mul (a b : Fin 3) :
    ∑ i : Fin 4, signs4 i a * signs4 i b = if a = b then 4 else 0 := by
  fin_cases a <;> fin_cases b <;> norm_num [signs4, Fin.sum_univ_four]

private lemma signs4_expand_sum (x : E) (u : Fin 3 → E) (v w : E) :
    ∑ i : Fin 4, ⟪x + ∑ a : Fin 3, signs4 i a • u a, v⟫ *
      ⟪x + ∑ a : Fin 3, signs4 i a • u a, w⟫
    = 4 * ⟪x, v⟫ * ⟪x, w⟫ + 4 * ∑ a : Fin 3, ⟪u a, v⟫ * ⟪u a, w⟫ := by
  have hinner : ∀ (i : Fin 4) (z : E),
      ⟪x + ∑ a : Fin 3, signs4 i a • u a, z⟫
        = ⟪x, z⟫ + ∑ a : Fin 3, signs4 i a * ⟪u a, z⟫ := by
    intro i z
    rw [inner_add_left, sum_inner]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [inner_smul_left, conj_trivial]
  simp_rw [hinner]
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, signs4]
  norm_num
  ring

private lemma design2_inner_sum (X : Points 8) (hd : Design2 X) (v w : E) :
    ∑ k : Fin 8, ⟪X k, v⟫ * ⟪X k, w⟫ = (8/3 : ℝ) * ⟪v, w⟫ := by
  have hterm : ∀ k : Fin 8,
      ⟪X k, v⟫ * ⟪X k, w⟫
        = ∑ a : Fin 3, ∑ b : Fin 3, (X k a * X k b) * (v.ofLp a * w.ofLp b) := by
    intro k
    rw [inner_eq_sum_fin3, inner_eq_sum_fin3, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  calc
    ∑ k : Fin 8, ⟪X k, v⟫ * ⟪X k, w⟫
        = ∑ k : Fin 8, ∑ a : Fin 3, ∑ b : Fin 3,
            (X k a * X k b) * (v.ofLp a * w.ofLp b) := by
          simp_rw [hterm]
    _ = ∑ a : Fin 3, ∑ b : Fin 3,
          (∑ k : Fin 8, X k a * X k b) * (v.ofLp a * w.ofLp b) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_mul]
    _ = ∑ a : Fin 3, ∑ b : Fin 3,
          (if a = b then (8/3 : ℝ) else 0) * (v.ofLp a * w.ofLp b) := by
          simp [hd.2]
    _ = (8/3 : ℝ) * ⟪v, w⟫ := by
          rw [inner_eq_sum_fin3]
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          calc
            ∑ b : Fin 3, (if a = b then (8/3 : ℝ) else 0) * (v.ofLp a * w.ofLp b)
                = ∑ b : Fin 3, (if a = b then (8/3 : ℝ) * (v.ofLp a * w.ofLp b) else 0) := by
                  refine Finset.sum_congr rfl fun b _ => ?_
                  split_ifs <;> ring
            _ = (8/3 : ℝ) * (v.ofLp a * w.ofLp a) := by
                  rw [Finset.sum_eq_single a]
                  · simp
                  · intro b _ hb
                    have hab : a ≠ b := fun h => hb h.symm
                    simp [hab]
                  · intro h
                    exact absurd (Finset.mem_univ a) h

private lemma partition_inner_sum (X : Points 8) (σ : Equiv.Perm (Fin 8)) (hd : Design2 X)
    (v w : E) :
    (∑ i : Fin 4, ⟪Real.sqrt 3 • X (σ (Fin.castAdd 4 i)), v⟫ *
        ⟪Real.sqrt 3 • X (σ (Fin.castAdd 4 i)), w⟫) +
    (∑ j : Fin 4, ⟪Real.sqrt 3 • X (σ (Fin.natAdd 4 j)), v⟫ *
        ⟪Real.sqrt 3 • X (σ (Fin.natAdd 4 j)), w⟫)
    = 8 * ⟪v, w⟫ := by
  have hsplit :
      (∑ i : Fin 4, ⟪X (σ (Fin.castAdd 4 i)), v⟫ * ⟪X (σ (Fin.castAdd 4 i)), w⟫) +
      (∑ j : Fin 4, ⟪X (σ (Fin.natAdd 4 j)), v⟫ * ⟪X (σ (Fin.natAdd 4 j)), w⟫)
      = ∑ k : Fin 8, ⟪X k, v⟫ * ⟪X k, w⟫ := by
    let f : Fin 8 → ℝ := fun k => ⟪X k, v⟫ * ⟪X k, w⟫
    calc
      (∑ i : Fin 4, f (σ (Fin.castAdd 4 i))) + (∑ j : Fin 4, f (σ (Fin.natAdd 4 j)))
          = ∑ k : Fin 8, f (σ k) :=
            (Fin.sum_univ_add (a := 4) (b := 4) (f := fun k : Fin 8 => f (σ k))).symm
      _ = ∑ k : Fin 8, f k := Equiv.sum_comp σ f
  have hscale : ∀ k : Fin 8,
      ⟪Real.sqrt 3 • X k, v⟫ * ⟪Real.sqrt 3 • X k, w⟫
        = 3 * (⟪X k, v⟫ * ⟪X k, w⟫) := by
    intro k
    rw [inner_smul_left, inner_smul_left, conj_trivial]
    have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := by
      rw [← pow_two, Real.sq_sqrt (by norm_num)]
    calc
      (Real.sqrt 3 * ⟪X k, v⟫) * (Real.sqrt 3 * ⟪X k, w⟫)
          = (Real.sqrt 3 * Real.sqrt 3) * (⟪X k, v⟫ * ⟪X k, w⟫) := by ring
      _ = 3 * (⟪X k, v⟫ * ⟪X k, w⟫) := by rw [hs]
  simp_rw [hscale, ← Finset.mul_sum, ← mul_add, hsplit, design2_inner_sum X hd v w]
  ring

private lemma layer_sum (hM307 : M307) (L : Points 4)
    (hLnorm : ∀ i, ‖L i‖ = Real.sqrt 3) :
    ∑ a : Fin 3, aLen L a = 3 - ‖center4 L‖^2 := by
  have h := (hM307 L (Real.sqrt 3) hLnorm).2.1
  have hr : (Real.sqrt 3)^2 = 3 := by
    rw [Real.sq_sqrt (by norm_num)]
  rw [hr] at h
  have hs : ∑ a : Fin 3, ‖axis4 L a‖ ^ 2 = 3 - ‖center4 L‖ ^ 2 := by linarith
  simpa [aLen] using hs

private lemma layer_edge_sq (hM307 : M307) (L : Points 4)
    (hLnorm : ∀ i, ‖L i‖ = Real.sqrt 3)
    (hLedge : ∀ i j, i ≠ j → ⟪L i, L j⟫ ≤ 1)
    {i j : Fin 4} {a : Fin 3} (hij : i ≠ j) (hs : signs4 i a = signs4 j a) :
    ‖center4 L + signs4 i a • axis4 L a‖^2 ≤ 2 := by
  have h := (hM307 L (Real.sqrt 3) hLnorm).2.2.2.1 i j a hij hs
  have hr : (Real.sqrt 3)^2 = 3 := by
    rw [Real.sq_sqrt (by norm_num)]
  have hle := hLedge i j hij
  rw [dGram, hr] at h
  linarith

private lemma norm_add_smul_sq_of_sq_one (c u : E) (s : ℝ) (hs : s^2 = 1) :
    ‖c + s • u‖^2 = ‖c‖^2 + 2 * s * ⟪c,u⟫ + ‖u‖^2 := by
  have hc : ‖c‖^2 = ⟪c,c⟫ := (real_inner_self_eq_norm_sq c).symm
  have hu : ‖u‖^2 = ⟪u,u⟫ := (real_inner_self_eq_norm_sq u).symm
  rw [hc, hu, ← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial]
  rw [real_inner_comm u c]
  nlinarith [hs]

private lemma layer_beta_bound (hM307 : M307) (L : Points 4)
    (hLnorm : ∀ i, ‖L i‖ = Real.sqrt 3)
    (hLedge : ∀ i j, i ≠ j → ⟪L i, L j⟫ ≤ 1) (a : Fin 3) :
    2 * |beta4 L a| ≤ 2 - ‖center4 L‖^2 - aLen L a := by
  have hplus_sq : ‖center4 L + axis4 L a‖^2 ≤ 2 := by
    fin_cases a
    · simpa [signs4] using layer_edge_sq hM307 L hLnorm hLedge
        (i := (0 : Fin 4)) (j := (1 : Fin 4)) (a := (0 : Fin 3))
        (by decide) (by norm_num [signs4])
    · simpa [signs4] using layer_edge_sq hM307 L hLnorm hLedge
        (i := (0 : Fin 4)) (j := (2 : Fin 4)) (a := (1 : Fin 3))
        (by decide) (by norm_num [signs4])
    · simpa [signs4] using layer_edge_sq hM307 L hLnorm hLedge
        (i := (0 : Fin 4)) (j := (3 : Fin 4)) (a := (2 : Fin 3))
        (by decide) (by norm_num [signs4])
  have hminus_sq : ‖center4 L - axis4 L a‖^2 ≤ 2 := by
    fin_cases a
    · have h := layer_edge_sq hM307 L hLnorm hLedge
        (i := (2 : Fin 4)) (j := (3 : Fin 4)) (a := (0 : Fin 3))
        (by decide) (by norm_num [signs4])
      simpa [signs4, sub_eq_add_neg] using h
    · have h := layer_edge_sq hM307 L hLnorm hLedge
        (i := (1 : Fin 4)) (j := (3 : Fin 4)) (a := (1 : Fin 3))
        (by decide) (by norm_num [signs4])
      simpa [signs4, sub_eq_add_neg] using h
    · have h := layer_edge_sq hM307 L hLnorm hLedge
        (i := (1 : Fin 4)) (j := (2 : Fin 4)) (a := (2 : Fin 3))
        (by decide) (by norm_num [signs4])
      simpa [signs4, sub_eq_add_neg] using h
  have hplus_exp := norm_add_smul_sq_of_sq_one (center4 L) (axis4 L a) 1 (by norm_num)
  have hp : ‖center4 L + axis4 L a‖^2 = ‖center4 L‖^2 + 2 * beta4 L a + aLen L a := by
    simpa [beta4, aLen] using hplus_exp
  have hminus_exp := norm_add_smul_sq_of_sq_one (center4 L) (axis4 L a) (-1) (by norm_num)
  have hm : ‖center4 L - axis4 L a‖^2 = ‖center4 L‖^2 - 2 * beta4 L a + aLen L a := by
    have hc : center4 L + (-1 : ℝ) • axis4 L a = center4 L - axis4 L a := by simp [sub_eq_add_neg]
    rw [hc] at hminus_exp
    simp only [beta4, aLen]
    linarith [hminus_exp]
  have hb1 : 2 * beta4 L a ≤ 2 - ‖center4 L‖^2 - aLen L a := by linarith
  have hb2 : -(2 * beta4 L a) ≤ 2 - ‖center4 L‖^2 - aLen L a := by linarith
  have hle : |beta4 L a| ≤ (2 - ‖center4 L‖^2 - aLen L a) / 2 := by
    rw [abs_le]
    constructor <;> linarith
  linarith

private lemma layer_axis_inner (hM307 : M307) (L : Points 4)
    (hLnorm : ∀ i, ‖L i‖ = Real.sqrt 3) :
    ⟪axis4 L 0, axis4 L 1⟫ = -beta4 L 2 ∧
    ⟪axis4 L 1, axis4 L 2⟫ = -beta4 L 0 ∧
    ⟪axis4 L 2, axis4 L 0⟫ = -beta4 L 1 := by
  have h := (hM307 L (Real.sqrt 3) hLnorm).2.2.1
  refine ⟨?_, ?_, ?_⟩
  · have h' := h (i := (2 : Fin 3)) (j := (0 : Fin 3)) (k := (1 : Fin 3))
      (by decide) (by decide) (by decide)
    simpa [beta4] using h'
  · have h' := h (i := (0 : Fin 3)) (j := (1 : Fin 3)) (k := (2 : Fin 3))
      (by decide) (by decide) (by decide)
    simpa [beta4] using h'
  · have h' := h (i := (1 : Fin 3)) (j := (2 : Fin 3)) (k := (0 : Fin 3))
      (by decide) (by decide) (by decide)
    simpa [beta4] using h'

private lemma layer_center_inner_sq (hM307 : M307) (L : Points 4)
    (hLnorm : ∀ i, ‖L i‖ = Real.sqrt 3) :
    ∑ i : Fin 4, ⟪L i, center4 L⟫ ^ 2
      = 4 * (‖center4 L‖ ^ 2) ^ 2 + 4 * betaSum L := by
  have hrepr : ∀ i : Fin 4, L i = center4 L + ∑ a : Fin 3, signs4 i a • axis4 L a :=
    fun i => (hM307 L (Real.sqrt 3) hLnorm).1 i
  have h := signs4_expand_sum (center4 L) (fun a : Fin 3 => axis4 L a)
    (center4 L) (center4 L)
  have hc : ‖center4 L‖ ^ 2 = ⟪center4 L, center4 L⟫ :=
    (real_inner_self_eq_norm_sq (center4 L)).symm
  calc
    ∑ i : Fin 4, ⟪L i, center4 L⟫ ^ 2
        = ∑ i : Fin 4,
            ⟪center4 L + ∑ a : Fin 3, signs4 i a • axis4 L a, center4 L⟫ *
            ⟪center4 L + ∑ a : Fin 3, signs4 i a • axis4 L a, center4 L⟫ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hrepr i, sq]
    _ = 4 * ⟪center4 L, center4 L⟫ * ⟪center4 L, center4 L⟫ +
          4 * ∑ a : Fin 3, ⟪axis4 L a, center4 L⟫ * ⟪axis4 L a, center4 L⟫ := h
    _ = 4 * (‖center4 L‖ ^ 2) ^ 2 + 4 * betaSum L := by
          rw [← hc]
          congr 1
          · ring
          · congr 1
            unfold betaSum beta4
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [real_inner_comm (axis4 L a) (center4 L), sq]

private lemma betaSum_add_eq (hM307 : M307) (X : Points 8) (σ : Equiv.Perm (Fin 8))
    (hD2 : Design2 X) (Y Z : Points 4)
    (hYσ : ∀ i : Fin 4, Y i = Real.sqrt 3 • X (σ (Fin.castAdd 4 i)))
    (hZσ : ∀ j : Fin 4, Z j = Real.sqrt 3 • X (σ (Fin.natAdd 4 j)))
    (hYnorm : ∀ i, ‖Y i‖ = Real.sqrt 3)
    (hZnorm : ∀ j, ‖Z j‖ = Real.sqrt 3)
    (hcenterZ : center4 Z = -center4 Y) :
    betaSum Y + betaSum Z = 2 * (1 - ‖center4 Y‖ ^ 2) * ‖center4 Y‖ ^ 2 := by
  let t : E := center4 Y
  have htZ : center4 Z = -t := hcenterZ
  have hpart := partition_inner_sum X σ hD2 t t
  have hpart' : (∑ i : Fin 4, ⟪Y i, t⟫ ^ 2) + (∑ j : Fin 4, ⟪Z j, t⟫ ^ 2)
      = 8 * ⟪t, t⟫ := by
    simpa [hYσ, hZσ, sq] using hpart
  have hY0 := layer_center_inner_sq hM307 Y hYnorm
  have hZ0 := layer_center_inner_sq hM307 Z hZnorm
  have hY' : ∑ i : Fin 4, ⟪Y i, t⟫ ^ 2
      = 4 * (‖t‖ ^ 2) ^ 2 + 4 * betaSum Y := by
    simpa [t] using hY0
  have hZ' : ∑ j : Fin 4, ⟪Z j, t⟫ ^ 2
      = 4 * (‖t‖ ^ 2) ^ 2 + 4 * betaSum Z := by
    have hneg : ∑ j : Fin 4, ⟪Z j, center4 Z⟫ ^ 2
        = ∑ j : Fin 4, ⟪Z j, t⟫ ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [htZ, inner_neg_right]
      ring
    have hnorm : ‖center4 Z‖ ^ 2 = ‖t‖ ^ 2 := by rw [htZ, norm_neg]
    rw [← hneg, hZ0, hnorm]
  have ht : ⟪t, t⟫ = ‖t‖ ^ 2 := real_inner_self_eq_norm_sq t
  rw [ht] at hpart'
  nlinarith [hpart', hY', hZ']

private lemma scalar_prelim
    {h d U V W b c a : ℝ}
    (hd : d = 1 - h) (hhpos : 0 < h) (hdpos : 0 < d) (hdle : d ≤ 1/100)
    (hUV : V ≤ U) (hVW : W ≤ V) (_hW0 : 0 ≤ W)
    (hsum : U + V + W = 2 + d)
    (hb : 2 * |b| ≤ 2 - h - U)
    (hc : 2 * |c| ≤ 2 - h - V)
    (_ha : 2 * |a| ≤ 2 - h - W)
    (haB : a ^ 2 + b ^ 2 + c ^ 2 ≤ 2 * d * h) :
    b ^ 2 + c ^ 2 ≤ (d + W) ^ 2 / 4 ∧
    b ^ 2 + c ^ 2 ≤ 0.02 ∧
    a ^ 2 / h ≤ 2 * d ∧
    (1 + |a| / h) ^ 2 ≤ 1.31 ∧
    W ≤ 0.67 ∧
    1 - W - 0.162 ≤ V - |a| - (b ^ 2 + c ^ 2) / h := by
  have hh_le_one : h ≤ 1 := by linarith
  have hh_ge : 0.99 ≤ h := by linarith
  have hdh_le : d * h ≤ 1/100 := by
    have := mul_le_mul hdle hh_le_one (le_of_lt hhpos) (by norm_num : (0:ℝ) ≤ 1/100)
    simpa using this
  have hW067 : W ≤ 0.67 := by linarith [hsum, hUV, hVW, hdle]
  have hg0 : 0 ≤ 1 + d - U := by
    have := abs_nonneg b
    linarith
  have hf0 : 0 ≤ 1 + d - V := by
    have := abs_nonneg c
    linarith
  have hgf : (1 + d - U) + (1 + d - V) = d + W := by linarith [hsum]
  have hb_sq : b ^ 2 ≤ (1 + d - U) ^ 2 / 4 := by
    have h1 : 2 * |b| ≤ 1 + d - U := by linarith
    have h2 : (2 * |b|) ^ 2 ≤ (1 + d - U) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow, sq_abs] at h2
    linarith
  have hc_sq : c ^ 2 ≤ (1 + d - V) ^ 2 / 4 := by
    have h1 : 2 * |c| ≤ 1 + d - V := by linarith
    have h2 : (2 * |c|) ^ 2 ≤ (1 + d - V) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow, sq_abs] at h2
    linarith
  have hB0_w : b ^ 2 + c ^ 2 ≤ (d + W) ^ 2 / 4 := by
    have h1 : b ^ 2 + c ^ 2 ≤ ((1 + d - U) ^ 2 + (1 + d - V) ^ 2) / 4 := by
      linarith
    have h2 : (1 + d - U) ^ 2 + (1 + d - V) ^ 2 ≤
        ((1 + d - U) + (1 + d - V)) ^ 2 := by
      nlinarith only [hg0, hf0]
    have h3 : ((1 + d - U) ^ 2 + (1 + d - V) ^ 2) / 4 ≤ (d + W) ^ 2 / 4 := by
      rw [← hgf]
      linarith
    linarith
  have hB0_002 : b ^ 2 + c ^ 2 ≤ 0.02 := by
    linarith [haB, sq_nonneg a, hdh_le]
  have ha2_le : a ^ 2 ≤ 2 * d * h := by
    linarith [haB, sq_nonneg b, sq_nonneg c]
  have ha2_div2d : a ^ 2 / h ≤ 2 * d := by
    rw [div_le_iff₀ hhpos]
    linarith [ha2_le]
  have ha2_div : a ^ 2 / h ≤ 0.02 := by linarith [ha2_div2d, hdle]
  have ha_abs_le : |a| ≤ 0.142 := by
    have ha2_le002 : a ^ 2 ≤ 0.02 := by
      have h2d : 2 * d ≤ 0.02 := by linarith
      have h2dh : 2 * d * h ≤ 0.02 := by linarith [hdh_le]
      linarith [ha2_le, h2dh]
    by_contra hgt
    rw [not_le] at hgt
    have hsq : (0.142 : ℝ) ^ 2 < |a| ^ 2 := by
      nlinarith only [abs_nonneg a, hgt]
    rw [sq_abs] at hsq
    norm_num at hsq
    linarith
  have hBdiv : (b ^ 2 + c ^ 2) / h ≤ 0.02 := by
    rw [div_le_iff₀ hhpos]
    have h1 : b ^ 2 + c ^ 2 ≤ 2 * d * h := by
      linarith [haB, sq_nonneg a]
    have h2 : 2 * d * h ≤ 0.02 * h := by
      have h2d : 2 * d ≤ 0.02 := by linarith
      have := mul_le_mul_of_nonneg_right h2d (le_of_lt hhpos)
      linarith
    linarith
  have hx_nonneg : 0 ≤ |a| / h := div_nonneg (abs_nonneg a) (le_of_lt hhpos)
  have hx_sq : (|a| / h) ^ 2 ≤ 0.02021 := by
    rw [div_pow, sq_abs, div_le_iff₀ (sq_pos_of_pos hhpos)]
    have ha2h : a ^ 2 ≤ 0.02 * h := (div_le_iff₀ hhpos).mp ha2_div
    have hpos : 0 ≤ 0.02021 * h - 0.02 := by linarith
    have hmul : 0 ≤ h * (0.02021 * h - 0.02) := mul_nonneg (le_of_lt hhpos) hpos
    nlinarith only [ha2h, hmul]
  have hx_le : |a| / h ≤ 0.143 := by
    by_contra hgt
    rw [not_le] at hgt
    have hsq : (0.143 : ℝ) ^ 2 < (|a| / h) ^ 2 := by
      nlinarith only [hx_nonneg, hgt]
    norm_num at hsq
    linarith [hx_sq]
  have hratio : (1 + |a| / h) ^ 2 ≤ 1.31 := by
    nlinarith only [hx_nonneg, hx_le, hx_sq]
  have hlam : 1 - W - 0.162 ≤ V - |a| - (b ^ 2 + c ^ 2) / h := by
    have hV : V = 1 - W + (1 + d - U) := by linarith [hsum, hd]
    linarith [hV, hg0, ha_abs_le, hBdiv]
  exact ⟨hB0_w, hB0_002, ha2_div2d, hratio, hW067, hlam⟩

private lemma scalar_final
    {h d V W b c a : ℝ}
    (_hd : d = 1 - h) (_hhpos : 0 < h) (hdpos : 0 < d) (hdle : d ≤ 1/100)
    (hW0 : 0 ≤ W)
    (hB0_w : b ^ 2 + c ^ 2 ≤ (d + W) ^ 2 / 4)
    (hB0_002 : b ^ 2 + c ^ 2 ≤ 0.02)
    (ha2_div2d : a ^ 2 / h ≤ 2 * d)
    (hW067 : W ≤ 0.67)
    (hlam_ge : 1 - W - 0.162 ≤ V - |a| - (b ^ 2 + c ^ 2) / h)
    (hzratio : W - a ^ 2 / h ≤
      1.31 * (b ^ 2 + c ^ 2) / (V - |a| - (b ^ 2 + c ^ 2) / h)) :
    W ≤ 2.1 * d ∧
    b ^ 2 + c ^ 2 ≤ 2.41 * d ^ 2 ∧
    W - a ^ 2 / h ≤ 1.61 * (b ^ 2 + c ^ 2) := by
  have hB0_nonneg : 0 ≤ b ^ 2 + c ^ 2 := by positivity
  have ha2_div : a ^ 2 / h ≤ 0.02 := by linarith [ha2_div2d, hdle]
  have hlam_pos : 0 < V - |a| - (b ^ 2 + c ^ 2) / h := by
    linarith [hW067, hlam_ge]
  -- first iteration
  have hBdiv1 : (b ^ 2 + c ^ 2) / (V - |a| - (b ^ 2 + c ^ 2) / h) ≤ 0.02 / 0.168 := by
    rw [div_le_div_iff₀ hlam_pos (by norm_num : (0:ℝ) < 0.168)]
    nlinarith only [hB0_002, hW067, hlam_ge]
  have hz1 : W - a ^ 2 / h ≤ 1.31 * (0.02 / 0.168) := by
    have h : 1.31 * (b ^ 2 + c ^ 2) / (V - |a| - (b ^ 2 + c ^ 2) / h)
        ≤ 1.31 * (0.02 / 0.168) := by
      calc
        1.31 * (b ^ 2 + c ^ 2) / (V - |a| - (b ^ 2 + c ^ 2) / h)
            = 1.31 * ((b ^ 2 + c ^ 2) / (V - |a| - (b ^ 2 + c ^ 2) / h)) := by ring
        _ ≤ 1.31 * (0.02 / 0.168) :=
            mul_le_mul_of_nonneg_left hBdiv1 (by norm_num : (0:ℝ) ≤ 1.31)
    linarith [hzratio, h]
  have hW178 : W ≤ 0.178 := by linarith [hz1, ha2_div]
  -- second iteration
  have hlam_ge2 : 0.66 ≤ V - |a| - (b ^ 2 + c ^ 2) / h := by
    linarith [hW178, hlam_ge]
  have hBdiv2 : (b ^ 2 + c ^ 2) / (V - |a| - (b ^ 2 + c ^ 2) / h) ≤ 0.02 / 0.66 := by
    rw [div_le_div_iff₀ hlam_pos (by norm_num : (0:ℝ) < 0.66)]
    nlinarith only [hB0_002, hlam_ge2]
  have hz2 : W - a ^ 2 / h ≤ 1.31 * (0.02 / 0.66) := by
    have h : 1.31 * (b ^ 2 + c ^ 2) / (V - |a| - (b ^ 2 + c ^ 2) / h)
        ≤ 1.31 * (0.02 / 0.66) := by
      calc
        1.31 * (b ^ 2 + c ^ 2) / (V - |a| - (b ^ 2 + c ^ 2) / h)
            = 1.31 * ((b ^ 2 + c ^ 2) / (V - |a| - (b ^ 2 + c ^ 2) / h)) := by ring
        _ ≤ 1.31 * (0.02 / 0.66) :=
            mul_le_mul_of_nonneg_left hBdiv2 (by norm_num : (0:ℝ) ≤ 1.31)
    linarith [hzratio, h]
  have hW061 : W ≤ 0.061 := by linarith [hz2, ha2_div]
  -- quadratic bound
  have hlam_ge777 : 0.777 ≤ V - |a| - (b ^ 2 + c ^ 2) / h := by
    linarith [hW061, hlam_ge]
  have hcoef : 1.31 * (b ^ 2 + c ^ 2) /
      (V - |a| - (b ^ 2 + c ^ 2) / h) ≤ 0.422 * (d + W) ^ 2 := by
    rw [div_le_iff₀ hlam_pos]
    have hsq : 0 ≤ (d + W) ^ 2 := sq_nonneg _
    have hprod : 0.777 * (d + W) ^ 2 ≤ (d + W) ^ 2 * (V - |a| - (b ^ 2 + c ^ 2) / h) := by
      have := mul_le_mul_of_nonneg_left hlam_ge777 hsq
      linarith
    have hBmul : 1.31 * (b ^ 2 + c ^ 2) ≤ 0.3275 * (d + W) ^ 2 := by
      nlinarith only [hB0_w, hsq]
    nlinarith only [hBmul, hprod, hsq]
  have hWquad : W ≤ 2 * d + 0.422 * (d + W) ^ 2 := by
    linarith [hzratio, hcoef, ha2_div2d]
  -- derivative / factorization argument
  have hW21 : W ≤ 2.1 * d := by
    by_contra hle
    have hgt : 2.1 * d < W := lt_of_not_ge hle
    have hdiff : 2 * d + 0.422 * (d + W) ^ 2 - W
        = (W - 2.1 * d) * (0.422 * (W + 4.1 * d) - 1) - d * (0.1 - 4.05542 * d) := by
      ring
    have hprod1 : (W - 2.1 * d) * (0.422 * (W + 4.1 * d) - 1) ≤ 0 := by
      apply mul_nonpos_of_nonneg_of_nonpos
      · linarith
      · nlinarith only [hW061, hdle]
    have h2pos : 0 < 0.1 - 4.05542 * d := by linarith [hdle]
    have hprod2 : 0 < d * (0.1 - 4.05542 * d) := mul_pos hdpos h2pos
    linarith [hWquad, hdiff, hprod1, hprod2]
  have hB0_241 : b ^ 2 + c ^ 2 ≤ 2.41 * d ^ 2 := by
    have hsq : (d + W) ^ 2 ≤ (3.1 * d) ^ 2 := by
      nlinarith only [hW0, hdpos, hW21]
    nlinarith only [hB0_w, hsq]
  have hlam_ge817 : 0.817 ≤ V - |a| - (b ^ 2 + c ^ 2) / h := by
    linarith [hW21, hdle, hlam_ge]
  have hz161 : W - a ^ 2 / h ≤ 1.61 * (b ^ 2 + c ^ 2) := by
    have h158 : 1.31 * (b ^ 2 + c ^ 2) /
        (V - |a| - (b ^ 2 + c ^ 2) / h) ≤ 1.61 * (b ^ 2 + c ^ 2) := by
      rw [div_le_iff₀ hlam_pos]
      nlinarith only [hB0_nonneg, hlam_ge817]
    linarith [hzratio, h158]
  exact ⟨hW21, hB0_241, hz161⟩

private lemma flat4_orth (L : Points 4) (h : ℝ) (hh : ‖center4 L‖ ^ 2 = h)
    (hhpos : 0 < h) (i : Fin 3) :
    ⟪center4 L, flat4 L i⟫ = 0 := by
  unfold flat4
  rw [hh]
  rw [inner_sub_right, inner_smul_right]
  have htu : ⟪center4 L, axis4 L i⟫ = beta4 L i := rfl
  rw [htu, real_inner_self_eq_norm_sq, hh]
  field_simp [ne_of_gt hhpos]
  ring

private lemma flat4_norm_sq (L : Points 4) (h : ℝ) (hh : ‖center4 L‖ ^ 2 = h)
    (hhpos : 0 < h) (i : Fin 3) :
    ‖flat4 L i‖ ^ 2 = aLen L i - beta4 L i ^ 2 / h := by
  have hdef : flat4 L i = axis4 L i - (beta4 L i / h) • center4 L := by
    unfold flat4
    rw [hh]
  rw [hdef, norm_sub_sq_real]
  have h1 : ⟪axis4 L i, (beta4 L i / h) • center4 L⟫ = beta4 L i ^ 2 / h := by
    rw [inner_smul_right]
    have htu : ⟪axis4 L i, center4 L⟫ = beta4 L i := (real_inner_comm _ _).trans rfl
    rw [htu]
    field_simp [ne_of_gt hhpos]
  have h2 : ‖(beta4 L i / h) • center4 L‖ ^ 2 = beta4 L i ^ 2 / h := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hh]
    field_simp [ne_of_gt hhpos]
  rw [h1, h2, aLen]
  ring

private lemma flat4_inner_formula (L : Points 4) (h : ℝ) (hh : ‖center4 L‖ ^ 2 = h)
    (hhpos : 0 < h) (i j : Fin 3) :
    ⟪flat4 L i, flat4 L j⟫
      = ⟪axis4 L i, axis4 L j⟫ - beta4 L i * beta4 L j / h := by
  have hdefi : flat4 L i = axis4 L i - (beta4 L i / h) • center4 L := by
    unfold flat4
    rw [hh]
  have hdefj : flat4 L j = axis4 L j - (beta4 L j / h) • center4 L := by
    unfold flat4
    rw [hh]
  rw [hdefi, hdefj]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial]
  have hui : ⟪axis4 L i, center4 L⟫ = beta4 L i := (real_inner_comm _ _).trans rfl
  have hcc : ⟪center4 L, center4 L⟫ = h := by
    rw [real_inner_self_eq_norm_sq, hh]
  have huj : ⟪center4 L, axis4 L j⟫ = beta4 L j := rfl
  rw [hui, hcc, huj]
  field_simp [ne_of_gt hhpos]
  ring

private lemma sq_norm_smul_add (f0 f1 : E) (x y : ℝ) :
    ‖x • f0 + y • f1‖ ^ 2
      = ⟪f0, f0⟫ * x ^ 2 + 2 * ⟪f0, f1⟫ * x * y + ⟪f1, f1⟫ * y ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial]
  rw [real_inner_comm f1 f0]
  ring

private lemma two_dim_quad_bound (U V b c a h x y : ℝ)
    (hUV : V ≤ U) (hhpos : 0 < h) :
    (V - |a| - (b ^ 2 + c ^ 2) / h) * (x ^ 2 + y ^ 2)
      ≤ (U - b ^ 2 / h) * x ^ 2 + 2 * (-a - b * c / h) * x * y
          + (V - c ^ 2 / h) * y ^ 2 := by
  have hcs : (b * x + c * y) ^ 2 ≤ (b ^ 2 + c ^ 2) * (x ^ 2 + y ^ 2) := by
    nlinarith only [sq_nonneg (b * y - c * x)]
  have hxy : 2 * |x| * |y| ≤ x ^ 2 + y ^ 2 := by
    nlinarith only [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]
  have hlin : -2 * a * x * y ≥ -|a| * (x ^ 2 + y ^ 2) := by
    have h1 : 2 * a * x * y ≤ |2 * a * x * y| := le_abs_self _
    have h2 : |2 * a * x * y| = 2 * |a| * |x| * |y| := by
      rw [abs_mul, abs_mul, abs_mul]
      norm_num
    have h3 : 2 * |a| * |x| * |y| ≤ |a| * (x ^ 2 + y ^ 2) := by
      have := mul_le_mul_of_nonneg_left hxy (abs_nonneg a)
      nlinarith
    linarith
  have hdiv : (b * x + c * y) ^ 2 / h ≤ (b ^ 2 + c ^ 2) / h * (x ^ 2 + y ^ 2) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hhpos hhpos]
    nlinarith [hcs, hhpos]
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  have hdiff : (U - b ^ 2 / h) * x ^ 2 + 2 * (-a - b * c / h) * x * y
        + (V - c ^ 2 / h) * y ^ 2
      - (V - |a| - (b ^ 2 + c ^ 2) / h) * (x ^ 2 + y ^ 2)
      = (U - V) * x ^ 2 + (-2 * a * x * y + |a| * (x ^ 2 + y ^ 2))
        + ((b ^ 2 + c ^ 2) / h * (x ^ 2 + y ^ 2) - (b * x + c * y) ^ 2 / h) := by
    ring
  have hterm1 : 0 ≤ (U - V) * x ^ 2 := mul_nonneg (by linarith) hx2
  have hterm3 : 0 ≤ (b ^ 2 + c ^ 2) / h * (x ^ 2 + y ^ 2) - (b * x + c * y) ^ 2 / h := by
    linarith
  linarith [hdiff, hterm1, hlin, hterm3]

private lemma mixed_vec_sq_le (a b c h : ℝ) (hhpos : 0 < h) :
    (c + a * b / h) ^ 2 + (b + a * c / h) ^ 2
      ≤ (1 + |a| / h) ^ 2 * (b ^ 2 + c ^ 2) := by
  have hx : a * b / h = (a / h) * b := by ring
  have hx' : a * c / h = (a / h) * c := by ring
  rw [hx, hx']
  have hform : (c + a / h * b) ^ 2 + (b + a / h * c) ^ 2
      = (b ^ 2 + c ^ 2) * (1 + (a / h) ^ 2) + 4 * (a / h) * b * c := by ring
  have hbc_abs : |4 * b * c| ≤ 2 * (b ^ 2 + c ^ 2) := by
    have hbc : 2 * |b * c| ≤ b ^ 2 + c ^ 2 := by
      have := sq_nonneg (|b| - |c|)
      nlinarith [sq_abs b, sq_abs c, abs_mul b c, abs_nonneg b, abs_nonneg c]
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
    nlinarith [hbc, abs_mul b c]
  have hcross : 4 * (a / h) * b * c ≤ 2 * |a / h| * (b ^ 2 + c ^ 2) := by
    have hle1 : 4 * b * c ≤ 2 * (b ^ 2 + c ^ 2) := (le_abs_self _).trans hbc_abs
    have hle2 : -(4 * b * c) ≤ 2 * (b ^ 2 + c ^ 2) := (neg_le_abs _).trans hbc_abs
    rcases le_or_gt 0 (a / h) with hpos | hneg
    · rw [abs_of_nonneg hpos]
      have := mul_le_mul_of_nonneg_left hle1 hpos
      linarith
    · rw [abs_of_neg hneg]
      have hpos' : 0 ≤ -(a / h) := le_of_lt (neg_pos.mpr hneg)
      have := mul_le_mul_of_nonneg_left hle2 hpos'
      nlinarith
  have habs : |a / h| = |a| / h := by
    rw [abs_div, abs_of_pos hhpos]
  have hsq : |a / h| ^ 2 = (a / h) ^ 2 := sq_abs (a / h)
  have hstep : (b ^ 2 + c ^ 2) * (1 + (a / h) ^ 2) + 4 * (a / h) * b * c
      ≤ (b ^ 2 + c ^ 2) * (1 + (a / h) ^ 2) + 2 * |a / h| * (b ^ 2 + c ^ 2) := by
    linarith [hcross]
  have hrew : (b ^ 2 + c ^ 2) * (1 + (a / h) ^ 2) + 2 * |a / h| * (b ^ 2 + c ^ 2)
      = (1 + |a| / h) ^ 2 * (b ^ 2 + c ^ 2) := by
    rw [← habs, ← hsq]
    ring
  rw [hform]
  exact le_trans hstep (le_of_eq hrew)

private lemma span_norm_sq_bound
    (f0 f1 w : E) (lam : ℝ) (hlam_pos : 0 < lam)
    (hspan : ∃ x y : ℝ, x • f0 + y • f1 = w)
    (hquad : ∀ x y : ℝ, lam * (x ^ 2 + y ^ 2) ≤ ‖x • f0 + y • f1‖ ^ 2) :
    ‖w‖ ^ 2 ≤ (⟪f0, w⟫ ^ 2 + ⟪f1, w⟫ ^ 2) / lam := by
  rcases hspan with ⟨x, y, hxy⟩
  have hnw : ‖w‖ ^ 2 = x * ⟪f0, w⟫ + y * ⟪f1, w⟫ := by
    calc
      ‖w‖ ^ 2 = ⟪w, w⟫ := (real_inner_self_eq_norm_sq w).symm
      _ = ⟪x • f0 + y • f1, x • f0 + y • f1⟫ := by rw [hxy]
      _ = x * ⟪f0, x • f0 + y • f1⟫ + y * ⟪f1, x • f0 + y • f1⟫ := by
          simp only [inner_add_left, inner_smul_left, conj_trivial]
      _ = x * ⟪f0, w⟫ + y * ⟪f1, w⟫ := by rw [hxy]
  have h1 : lam * (x ^ 2 + y ^ 2) ≤ ‖w‖ ^ 2 := by
    rw [← hxy]
    exact hquad x y
  have h2 : (x * ⟪f0, w⟫ + y * ⟪f1, w⟫) ^ 2
      ≤ (x ^ 2 + y ^ 2) * (⟪f0, w⟫ ^ 2 + ⟪f1, w⟫ ^ 2) := by
    nlinarith only [sq_nonneg (x * ⟪f1, w⟫ - y * ⟪f0, w⟫)]
  rw [le_div_iff₀ hlam_pos]
  by_cases hS : x ^ 2 + y ^ 2 = 0
  · have hx0 : x = 0 := by nlinarith only [sq_nonneg x, sq_nonneg y, hS]
    have hy0 : y = 0 := by nlinarith only [sq_nonneg x, sq_nonneg y, hS]
    have hw0 : w = 0 := by rw [← hxy, hx0, hy0]; simp
    rw [hw0]
    simp
  · have hSpos : 0 < x ^ 2 + y ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hS)
    have hnw_nonneg : 0 ≤ ‖w‖ ^ 2 := by positivity
    have h3 : lam * (x ^ 2 + y ^ 2) * ‖w‖ ^ 2 ≤ ‖w‖ ^ 2 * ‖w‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_right h1 hnw_nonneg
      linarith
    have h4 : ‖w‖ ^ 2 * ‖w‖ ^ 2
        ≤ (x ^ 2 + y ^ 2) * (⟪f0, w⟫ ^ 2 + ⟪f1, w⟫ ^ 2) := by
      rw [hnw]
      simpa [pow_two] using h2
    have h5 : (x ^ 2 + y ^ 2) * (lam * ‖w‖ ^ 2)
        ≤ (x ^ 2 + y ^ 2) * (⟪f0, w⟫ ^ 2 + ⟪f1, w⟫ ^ 2) := by
      nlinarith [h3, h4]
    have h6 : lam * ‖w‖ ^ 2 ≤ ⟪f0, w⟫ ^ 2 + ⟪f1, w⟫ ^ 2 :=
      le_of_mul_le_mul_left h5 hSpos
    linarith

private lemma layer_bounds (hM307 : M307) (L : Points 4) (h : ℝ)
    (hLnorm : ∀ i, ‖L i‖ = Real.sqrt 3)
    (hLedge : ∀ i j, i ≠ j → ⟪L i, L j⟫ ≤ 1)
    (hh : ‖center4 L‖ ^ 2 = h) (hhpos : 0 < h)
    (hsorted : Antitone (aLen L))
    (hbetaSum : betaSum L ≤ 2 * (1 - h) * h)
    (hdpos : 0 < 1 - h) (hdle : 1 - h ≤ 1/100) :
    aLen L 2 ≤ 2.1 * (1 - h) ∧
    beta4 L 0 ^ 2 + beta4 L 1 ^ 2 ≤ 2.41 * (1 - h) ^ 2 ∧
    ‖flat4 L 2‖ ^ 2 ≤ 1.61 * (beta4 L 0 ^ 2 + beta4 L 1 ^ 2) := by
  have hUV : aLen L 1 ≤ aLen L 0 := hsorted (by decide : (0 : Fin 3) ≤ 1)
  have hVW : aLen L 2 ≤ aLen L 1 := hsorted (by decide : (1 : Fin 3) ≤ 2)
  have hW0 : 0 ≤ aLen L 2 := by unfold aLen; positivity
  have hsum0 := layer_sum hM307 L hLnorm
  rw [Fin.sum_univ_three, hh] at hsum0
  have hsum : aLen L 0 + aLen L 1 + aLen L 2 = 2 + (1 - h) := by linarith
  have hb : 2 * |beta4 L 0| ≤ 2 - h - aLen L 0 := by
    have := layer_beta_bound hM307 L hLnorm hLedge 0
    rw [hh] at this
    exact this
  have hc : 2 * |beta4 L 1| ≤ 2 - h - aLen L 1 := by
    have := layer_beta_bound hM307 L hLnorm hLedge 1
    rw [hh] at this
    exact this
  have ha : 2 * |beta4 L 2| ≤ 2 - h - aLen L 2 := by
    have := layer_beta_bound hM307 L hLnorm hLedge 2
    rw [hh] at this
    exact this
  have hbetaSum_eq : beta4 L 2 ^ 2 + beta4 L 0 ^ 2 + beta4 L 1 ^ 2 = betaSum L := by
    unfold betaSum
    rw [Fin.sum_univ_three]
    ring
  have haB : beta4 L 2 ^ 2 + beta4 L 0 ^ 2 + beta4 L 1 ^ 2 ≤ 2 * (1 - h) * h := by
    rw [hbetaSum_eq]
    exact hbetaSum
  have hpre := scalar_prelim (h := h) (d := 1 - h) (U := aLen L 0) (V := aLen L 1)
    (W := aLen L 2) (b := beta4 L 0) (c := beta4 L 1) (a := beta4 L 2)
    rfl hhpos hdpos hdle hUV hVW hW0 hsum hb hc ha haB
  rcases hpre with ⟨hB0_w, hB0_002, ha2_div2d, hratio, hW067, hlam_ge⟩
  have hlam_pos : 0 < aLen L 1 - |beta4 L 2| -
      (beta4 L 0 ^ 2 + beta4 L 1 ^ 2) / h := by
    linarith [hlam_ge, hW067]
  have hf0_orth : ⟪center4 L, flat4 L 0⟫ = 0 := flat4_orth L h hh hhpos 0
  have hf1_orth : ⟪center4 L, flat4 L 1⟫ = 0 := flat4_orth L h hh hhpos 1
  have hf2_orth : ⟪center4 L, flat4 L 2⟫ = 0 := flat4_orth L h hh hhpos 2
  have hf0_norm : ‖flat4 L 0‖ ^ 2 = aLen L 0 - beta4 L 0 ^ 2 / h :=
    flat4_norm_sq L h hh hhpos 0
  have hf1_norm : ‖flat4 L 1‖ ^ 2 = aLen L 1 - beta4 L 1 ^ 2 / h :=
    flat4_norm_sq L h hh hhpos 1
  have hG11 : ⟪flat4 L 0, flat4 L 0⟫ = aLen L 0 - beta4 L 0 ^ 2 / h := by
    rw [real_inner_self_eq_norm_sq]
    exact hf0_norm
  have hG22 : ⟪flat4 L 1, flat4 L 1⟫ = aLen L 1 - beta4 L 1 ^ 2 / h := by
    rw [real_inner_self_eq_norm_sq]
    exact hf1_norm
  have haxis := layer_axis_inner hM307 L hLnorm
  have hpair01 := flat4_inner_formula L h hh hhpos 0 1
  have hG12 : ⟪flat4 L 0, flat4 L 1⟫
      = -beta4 L 2 - beta4 L 0 * beta4 L 1 / h := by
    rw [hpair01, haxis.1]
  have hpair02 := flat4_inner_formula L h hh hhpos 0 2
  have hu02 : ⟪axis4 L 0, axis4 L 2⟫ = -beta4 L 1 := by
    rw [real_inner_comm]
    exact haxis.2.2
  have hq0 : ⟪flat4 L 0, flat4 L 2⟫
      = -beta4 L 1 - beta4 L 2 * beta4 L 0 / h := by
    rw [hpair02, hu02]
    ring
  have hpair12 := flat4_inner_formula L h hh hhpos 1 2
  have hq1 : ⟪flat4 L 1, flat4 L 2⟫
      = -beta4 L 0 - beta4 L 2 * beta4 L 1 / h := by
    rw [hpair12, haxis.2.1]
    ring
  have hlam_quad : ∀ x y : ℝ,
      (aLen L 1 - |beta4 L 2| - (beta4 L 0 ^ 2 + beta4 L 1 ^ 2) / h) *
          (x ^ 2 + y ^ 2)
        ≤ ‖x • flat4 L 0 + y • flat4 L 1‖ ^ 2 := by
    intro x y
    rw [sq_norm_smul_add, hG11, hG12, hG22]
    exact two_dim_quad_bound (aLen L 0) (aLen L 1) (beta4 L 0) (beta4 L 1)
      (beta4 L 2) h x y hUV hhpos
  have ht_ne : center4 L ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hh
    norm_num at hh
    linarith
  have hfinH : Module.finrank ℝ ((ℝ ∙ center4 L)ᗮ) = 2 := by
    have horth := Submodule.finrank_add_finrank_orthogonal (𝕜 := ℝ)
      (K := (ℝ ∙ center4 L : Submodule ℝ E))
    have hspan1 : Module.finrank ℝ (ℝ ∙ center4 L : Submodule ℝ E) = 1 :=
      finrank_span_singleton ht_ne
    have hE3 : Module.finrank ℝ E = 3 := by rw [finrank_euclideanSpace_fin]
    rw [hspan1, hE3] at horth
    omega
  have hf0H : flat4 L 0 ∈ (ℝ ∙ center4 L)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact hf0_orth
  have hf1H : flat4 L 1 ∈ (ℝ ∙ center4 L)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact hf1_orth
  have hf2H : flat4 L 2 ∈ (ℝ ∙ center4 L)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact hf2_orth
  have hlin : LinearIndependent ℝ ![flat4 L 0, flat4 L 1] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsumg : g 0 • flat4 L 0 + g 1 • flat4 L 1 = 0 := by
      simpa [Fin.sum_univ_two] using hg
    have hquad := hlam_quad (g 0) (g 1)
    rw [hsumg] at hquad
    have hzero : ‖(0 : E)‖ ^ 2 = 0 := by simp
    rw [hzero] at hquad
    have hsq : g 0 ^ 2 + g 1 ^ 2 ≤ 0 := by
      nlinarith only [hquad, hlam_pos]
    have hg0 : g 0 = 0 := by nlinarith only [sq_nonneg (g 0), sq_nonneg (g 1), hsq]
    have hg1 : g 1 = 0 := by nlinarith only [sq_nonneg (g 0), sq_nonneg (g 1), hsq]
    intro i
    fin_cases i
    · exact hg0
    · exact hg1
  have hSfin : Module.finrank ℝ
      (Submodule.span ℝ ({flat4 L 0, flat4 L 1} : Set E)) = 2 := by
    have h := finrank_span_eq_card (R := ℝ) hlin
    have hrange : Set.range ![flat4 L 0, flat4 L 1] =
        ({flat4 L 0, flat4 L 1} : Set E) := by
      ext z
      simp [or_comm]
    rw [hrange] at h
    simpa using h
  have hSle : Submodule.span ℝ ({flat4 L 0, flat4 L 1} : Set E) ≤
      (ℝ ∙ center4 L)ᗮ := by
    rw [Submodule.span_le]
    intro z hz
    simp at hz
    rcases hz with rfl | rfl
    · exact hf0H
    · exact hf1H
  have hSH : Submodule.span ℝ ({flat4 L 0, flat4 L 1} : Set E) =
      (ℝ ∙ center4 L)ᗮ :=
    Submodule.eq_of_le_of_finrank_eq hSle (by rw [hSfin, hfinH])
  have hwspan : flat4 L 2 ∈
      Submodule.span ℝ ({flat4 L 0, flat4 L 1} : Set E) := by
    rw [hSH]
    exact hf2H
  have hspan : ∃ x y : ℝ, x • flat4 L 0 + y • flat4 L 1 = flat4 L 2 :=
    (Submodule.mem_span_pair).mp hwspan
  have hspan_bound := span_norm_sq_bound (flat4 L 0) (flat4 L 1) (flat4 L 2)
    (aLen L 1 - |beta4 L 2| - (beta4 L 0 ^ 2 + beta4 L 1 ^ 2) / h)
    hlam_pos hspan hlam_quad
  have hQ_le : ⟪flat4 L 0, flat4 L 2⟫ ^ 2 + ⟪flat4 L 1, flat4 L 2⟫ ^ 2
      ≤ (1 + |beta4 L 2| / h) ^ 2 * (beta4 L 0 ^ 2 + beta4 L 1 ^ 2) := by
    rw [hq0, hq1]
    have hEq : (-beta4 L 1 - beta4 L 2 * beta4 L 0 / h) ^ 2
          + (-beta4 L 0 - beta4 L 2 * beta4 L 1 / h) ^ 2
        = (beta4 L 1 + beta4 L 2 * beta4 L 0 / h) ^ 2
          + (beta4 L 0 + beta4 L 2 * beta4 L 1 / h) ^ 2 := by ring
    rw [hEq]
    exact mixed_vec_sq_le (beta4 L 2) (beta4 L 0) (beta4 L 1) h hhpos
  have hB0_nonneg : 0 ≤ beta4 L 0 ^ 2 + beta4 L 1 ^ 2 := by positivity
  have hQ_le131 : ⟪flat4 L 0, flat4 L 2⟫ ^ 2 + ⟪flat4 L 1, flat4 L 2⟫ ^ 2
      ≤ 1.31 * (beta4 L 0 ^ 2 + beta4 L 1 ^ 2) := by
    nlinarith only [hQ_le, hratio, hB0_nonneg]
  have hz_eq : ‖flat4 L 2‖ ^ 2 = aLen L 2 - beta4 L 2 ^ 2 / h :=
    flat4_norm_sq L h hh hhpos 2
  have hzratio : aLen L 2 - beta4 L 2 ^ 2 / h
      ≤ 1.31 * (beta4 L 0 ^ 2 + beta4 L 1 ^ 2) /
          (aLen L 1 - |beta4 L 2| - (beta4 L 0 ^ 2 + beta4 L 1 ^ 2) / h) := by
    rw [← hz_eq]
    calc
      ‖flat4 L 2‖ ^ 2
          ≤ (⟪flat4 L 0, flat4 L 2⟫ ^ 2 + ⟪flat4 L 1, flat4 L 2⟫ ^ 2) /
              (aLen L 1 - |beta4 L 2| - (beta4 L 0 ^ 2 + beta4 L 1 ^ 2) / h) :=
            hspan_bound
      _ ≤ 1.31 * (beta4 L 0 ^ 2 + beta4 L 1 ^ 2) /
              (aLen L 1 - |beta4 L 2| - (beta4 L 0 ^ 2 + beta4 L 1 ^ 2) / h) := by
            exact div_le_div_of_nonneg_right hQ_le131 (le_of_lt hlam_pos)
  have hfin := scalar_final (h := h) (d := 1 - h) (V := aLen L 1)
    (W := aLen L 2) (b := beta4 L 0) (c := beta4 L 1) (a := beta4 L 2)
    rfl hhpos hdpos hdle hW0 hB0_w hB0_002 ha2_div2d hW067 hlam_ge hzratio
  refine ⟨hfin.1, hfin.2.1, ?_⟩
  rw [hz_eq]
  exact hfin.2.2

theorem verifiedM343 (hM307 : M307) : M343 := by
  intro X Y Z h hsmall
  dsimp only
  rcases hsmall with ⟨hc, hnorm, hsY, hsZ, hdpos, hdle⟩
  rcases hc with ⟨hdesign, hmax⟩
  rcases hdesign with ⟨hconfig, hD2⟩
  rcases hnorm with ⟨⟨σ, hYσ, hZσ⟩, hhY, hcZ⟩
  have hXnorm : ∀ k : Fin 8, ‖X k‖ = 1 := hconfig.2
  have hYnorm : ∀ i : Fin 4, ‖Y i‖ = Real.sqrt 3 := by
    intro i
    rw [hYσ i, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 3), hXnorm, mul_one]
  have hZnorm : ∀ j : Fin 4, ‖Z j‖ = Real.sqrt 3 := by
    intro j
    rw [hZσ j, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 3), hXnorm, mul_one]
  have hinner_le : ∀ k l : Fin 8, k ≠ l → ⟪X k, X l⟫ ≤ 1/3 := by
    intro k l hkl
    rcases lt_or_gt_of_ne hkl with hlt | hgt
    · exact hmax k l hlt
    · have h' := hmax l k hgt
      rwa [real_inner_comm] at h'
  have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := by
    rw [← pow_two, Real.sq_sqrt (by norm_num)]
  have hYedge : ∀ i j : Fin 4, i ≠ j → ⟪Y i, Y j⟫ ≤ 1 := by
    intro i j hij
    have hkl : σ (Fin.castAdd 4 i) ≠ σ (Fin.castAdd 4 j) := by
      intro hEq
      have h0 : Fin.castAdd 4 i = Fin.castAdd 4 j := σ.injective hEq
      have hv := congrArg Fin.val h0
      simp at hv
      exact hij (Fin.ext hv)
    have hineq := hinner_le _ _ hkl
    rw [hYσ i, hYσ j, inner_smul_left, inner_smul_right, conj_trivial]
    calc
      Real.sqrt 3 * (Real.sqrt 3 * ⟪X (σ (Fin.castAdd 4 i)), X (σ (Fin.castAdd 4 j))⟫)
          = (Real.sqrt 3 * Real.sqrt 3) * ⟪X (σ (Fin.castAdd 4 i)), X (σ (Fin.castAdd 4 j))⟫ := by ring
      _ = 3 * ⟪X (σ (Fin.castAdd 4 i)), X (σ (Fin.castAdd 4 j))⟫ := by rw [hs3]
      _ ≤ 3 * (1/3) := by nlinarith [hineq]
      _ = 1 := by norm_num
  have hZedge : ∀ i j : Fin 4, i ≠ j → ⟪Z i, Z j⟫ ≤ 1 := by
    intro i j hij
    have hkl : σ (Fin.natAdd 4 i) ≠ σ (Fin.natAdd 4 j) := by
      intro hEq
      have h0 : Fin.natAdd 4 i = Fin.natAdd 4 j := σ.injective hEq
      have hv := congrArg Fin.val h0
      simp at hv
      exact hij (Fin.ext (by omega))
    have hineq := hinner_le _ _ hkl
    rw [hZσ i, hZσ j, inner_smul_left, inner_smul_right, conj_trivial]
    calc
      Real.sqrt 3 * (Real.sqrt 3 * ⟪X (σ (Fin.natAdd 4 i)), X (σ (Fin.natAdd 4 j))⟫)
          = (Real.sqrt 3 * Real.sqrt 3) * ⟪X (σ (Fin.natAdd 4 i)), X (σ (Fin.natAdd 4 j))⟫ := by ring
      _ = 3 * ⟪X (σ (Fin.natAdd 4 i)), X (σ (Fin.natAdd 4 j))⟫ := by rw [hs3]
      _ ≤ 3 * (1/3) := by nlinarith [hineq]
      _ = 1 := by norm_num
  have hhpos : 0 < h := by linarith
  have hZcenter : ‖center4 Z‖ ^ 2 = h := by
    rw [hcZ, norm_neg, hhY]
  have hbeta_add := betaSum_add_eq hM307 X σ hD2 Y Z hYσ hZσ hYnorm hZnorm hcZ
  rw [hhY] at hbeta_add
  have hbetaSumY_nonneg : 0 ≤ betaSum Y := by
    unfold betaSum
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have hbetaSumZ_nonneg : 0 ≤ betaSum Z := by
    unfold betaSum
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have hBY : betaSum Y ≤ 2 * (1 - h) * h := by linarith
  have hBZ : betaSum Z ≤ 2 * (1 - h) * h := by linarith
  have hYL := layer_bounds hM307 Y h hYnorm hYedge hhY hhpos hsY.1 hBY hdpos hdle
  have hZL := layer_bounds hM307 Z h hZnorm hZedge hZcenter hhpos hsZ.1 hBZ hdpos hdle
  rcases hYL with ⟨hYW, hYB, hYz⟩
  rcases hZL with ⟨hZW, hZB, hZz⟩
  refine ⟨hYW, hYB, ?_⟩
  have hYB0_nonneg : 0 ≤ beta4 Y 0 ^ 2 + beta4 Y 1 ^ 2 := by positivity
  have hZB0_nonneg : 0 ≤ beta4 Z 0 ^ 2 + beta4 Z 1 ^ 2 := by positivity
  calc
    ‖flat4 Y 2‖ ^ 2 + ‖flat4 Z 2‖ ^ 2
        ≤ 1.61 * (beta4 Y 0 ^ 2 + beta4 Y 1 ^ 2)
            + 1.61 * (beta4 Z 0 ^ 2 + beta4 Z 1 ^ 2) := by linarith
    _ = 1.61 * ((beta4 Y 0 ^ 2 + beta4 Y 1 ^ 2) +
            (beta4 Z 0 ^ 2 + beta4 Z 1 ^ 2)) := by ring
    _ ≤ 1.61 * (2 * (2.41 * (1 - h) ^ 2)) := by
          nlinarith only [hYB, hZB]
    _ ≤ 7.8 * (1 - h) ^ 2 := by nlinarith only [sq_nonneg (1 - h)]
