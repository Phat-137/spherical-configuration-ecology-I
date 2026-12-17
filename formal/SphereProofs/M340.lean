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
  -- expand outer sum explicitly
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

theorem verifiedM340 (hM307 : M307) (hM335 : M335) : M340 := by
  intro X Y Z h hbest
  rcases hbest with ⟨hc, hbestH, hnorm, hsY, hsZ⟩
  rcases hnorm with ⟨⟨σ, hYσ, hZσ⟩, hhY, hcZ0⟩
  have hXd2 : Design2 X := hc.1.2
  have hXcfg : Configuration X := hc.1.1
  have hXmax : MaxLe X (1/3) := hc.2
  have hXnorm : ∀ k : Fin 8, ‖X k‖ = 1 := hXcfg.2
  have hXinj : Function.Injective X := hXcfg.1
  have hhge : (3/4 : ℝ) ≤ h := (hM335 X hc).2.2 h hbestH
  have hhpos : 0 < h := by linarith
  have hhne : h ≠ 0 := ne_of_gt hhpos
  let t : E := center4 Y
  have htY : center4 Y = t := rfl
  have htZ : center4 Z = -t := by simpa [t] using hcZ0
  have htnorm : ‖t‖ ^ 2 = h := by simpa [t] using hhY
  have htnormZ : ‖center4 Z‖ ^ 2 = h := by rw [htZ, norm_neg, htnorm]
  have hself : ⟪t, t⟫ = h := by rw [real_inner_self_eq_norm_sq, htnorm]
  have hYnorm : ∀ i : Fin 4, ‖Y i‖ = Real.sqrt 3 := by
    intro i
    rw [hYσ i, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg 3), hXnorm _, mul_one]
  have hZnorm : ∀ j : Fin 4, ‖Z j‖ = Real.sqrt 3 := by
    intro j
    rw [hZσ j, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg 3), hXnorm _, mul_one]
  have hYrepr : ∀ i : Fin 4, Y i = t + ∑ a : Fin 3, signs4 i a • axis4 Y a := by
    intro i
    have h := (hM307 Y (Real.sqrt 3) hYnorm).1 i
    simpa [t] using h
  have hZrepr : ∀ j : Fin 4, Z j = -t + ∑ a : Fin 3, signs4 j a • axis4 Z a := by
    intro j
    have h := (hM307 Z (Real.sqrt 3) hZnorm).1 j
    simpa [t, htZ] using h
  have hmoment : ∀ v w : E,
      ∑ a : Fin 3,
        (⟪axis4 Y a, v⟫ * ⟪axis4 Y a, w⟫ + ⟪axis4 Z a, v⟫ * ⟪axis4 Z a, w⟫)
        = 2 * ⟪v, w⟫ - 2 * ⟪t, v⟫ * ⟪t, w⟫ := by
    intro v w
    have hpart :
        (∑ i : Fin 4, ⟪Y i, v⟫ * ⟪Y i, w⟫) +
        (∑ j : Fin 4, ⟪Z j, v⟫ * ⟪Z j, w⟫) = 8 * ⟪v, w⟫ := by
      simpa [hYσ, hZσ] using partition_inner_sum X σ hXd2 v w
    have hYsum :
        ∑ i : Fin 4, ⟪Y i, v⟫ * ⟪Y i, w⟫
          = 4 * ⟪t, v⟫ * ⟪t, w⟫ +
            4 * ∑ a : Fin 3, ⟪axis4 Y a, v⟫ * ⟪axis4 Y a, w⟫ := by
      calc
        ∑ i : Fin 4, ⟪Y i, v⟫ * ⟪Y i, w⟫
            = ∑ i : Fin 4,
                ⟪t + ∑ a : Fin 3, signs4 i a • axis4 Y a, v⟫ *
                ⟪t + ∑ a : Fin 3, signs4 i a • axis4 Y a, w⟫ := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [hYrepr i]
        _ = 4 * ⟪t, v⟫ * ⟪t, w⟫ +
              4 * ∑ a : Fin 3, ⟪axis4 Y a, v⟫ * ⟪axis4 Y a, w⟫ :=
              signs4_expand_sum t (fun a => axis4 Y a) v w
    have hZsum :
        ∑ j : Fin 4, ⟪Z j, v⟫ * ⟪Z j, w⟫
          = 4 * ⟪t, v⟫ * ⟪t, w⟫ +
            4 * ∑ a : Fin 3, ⟪axis4 Z a, v⟫ * ⟪axis4 Z a, w⟫ := by
      calc
        ∑ j : Fin 4, ⟪Z j, v⟫ * ⟪Z j, w⟫
            = ∑ j : Fin 4,
                ⟪(-t) + ∑ a : Fin 3, signs4 j a • axis4 Z a, v⟫ *
                ⟪(-t) + ∑ a : Fin 3, signs4 j a • axis4 Z a, w⟫ := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [hZrepr j]
        _ = 4 * ⟪-t, v⟫ * ⟪-t, w⟫ +
              4 * ∑ a : Fin 3, ⟪axis4 Z a, v⟫ * ⟪axis4 Z a, w⟫ :=
              signs4_expand_sum (-t) (fun a => axis4 Z a) v w
        _ = 4 * ⟪t, v⟫ * ⟪t, w⟫ +
              4 * ∑ a : Fin 3, ⟪axis4 Z a, v⟫ * ⟪axis4 Z a, w⟫ := by
              rw [inner_neg_left, inner_neg_left]
              ring
    rw [Finset.sum_add_distrib]
    linarith [hpart, hYsum, hZsum]
  let u : Fin 3 → E := fun a => axis4 Y a
  let d : Fin 3 → E := fun a => axis4 Z a
  let β : Fin 3 → ℝ := fun a => ⟪t, u a⟫
  let δ : Fin 3 → ℝ := fun a => ⟪t, d a⟫
  let f : Fin 3 → E := fun a => u a - (β a / h) • t
  let g : Fin 3 → E := fun a => d a - (δ a / h) • t
  have hbetaY : ∀ a : Fin 3, beta4 Y a = β a := by
    intro a
    simp [beta4, β, u, t]
  have hbetaZ : ∀ a : Fin 3, beta4 Z a = -δ a := by
    intro a
    simp [beta4, δ, d, htZ]
  have hflatY : ∀ a : Fin 3, flat4 Y a = f a := by
    intro a
    simp [flat4, f, β, u, t, beta4, htnorm]
  have hflatZ : ∀ a : Fin 3, flat4 Z a = g a := by
    intro a
    simp [flat4, g, δ, d, beta4, htZ, htnorm, neg_div, neg_smul]
  have hf_perp : ∀ a : Fin 3, ⟪t, f a⟫ = 0 := by
    intro a
    simp only [f, β, u, inner_sub_right, inner_smul_right, hself]
    field_simp [hhne]
    ring
  have hg_perp : ∀ a : Fin 3, ⟪t, g a⟫ = 0 := by
    intro a
    simp only [g, δ, d, inner_sub_right, inner_smul_right, hself]
    field_simp [hhne]
    ring
  have hu_eq : ∀ a : Fin 3, u a = f a + (β a / h) • t := by
    intro a
    simp [f]
  have hd_eq : ∀ a : Fin 3, d a = g a + (δ a / h) • t := by
    intro a
    simp [g]
  have hu_inner_v : ∀ (a : Fin 3) (v : E), ⟪t, v⟫ = 0 → ⟪u a, v⟫ = ⟪f a, v⟫ := by
    intro a v hv
    rw [hu_eq a, inner_add_left, inner_smul_left, conj_trivial, hv, mul_zero, add_zero]
  have hu_inner_t : ∀ a : Fin 3, ⟪u a, t⟫ = β a := by
    intro a
    have hft : ⟪f a, t⟫ = 0 := by rw [real_inner_comm, hf_perp a]
    rw [hu_eq a, inner_add_left, inner_smul_left, conj_trivial, hft, zero_add, hself]
    field_simp [hhne]
  have hd_inner_v : ∀ (a : Fin 3) (v : E), ⟪t, v⟫ = 0 → ⟪d a, v⟫ = ⟪g a, v⟫ := by
    intro a v hv
    rw [hd_eq a, inner_add_left, inner_smul_left, conj_trivial, hv, mul_zero, add_zero]
  have hd_inner_t : ∀ a : Fin 3, ⟪d a, t⟫ = δ a := by
    intro a
    have hgt : ⟪g a, t⟫ = 0 := by rw [real_inner_comm, hg_perp a]
    rw [hd_eq a, inner_add_left, inner_smul_left, conj_trivial, hgt, zero_add, hself]
    field_simp [hhne]
  have hP_def : mixed4 Y = ∑ a : Fin 3, β a • f a := by
    unfold mixed4
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hbetaY a, hflatY a]
  have hQ_def : mixed4 Z = - ∑ a : Fin 3, δ a • g a := by
    unfold mixed4
    have hterm : ∀ a : Fin 3, beta4 Z a • flat4 Z a = -(δ a • g a) := by
      intro a
      rw [hbetaZ a, hflatZ a, neg_smul]
    simp_rw [hterm, Finset.sum_neg_distrib]
  have hP_perp : ⟪t, mixed4 Y⟫ = 0 := by
    rw [hP_def, inner_sum]
    exact Finset.sum_eq_zero fun a _ => by
      rw [inner_smul_right, hf_perp a, mul_zero]
  have hQ_perp : ⟪t, mixed4 Z⟫ = 0 := by
    rw [hQ_def, inner_neg_right, inner_sum, neg_eq_zero]
    exact Finset.sum_eq_zero fun a _ => by
      rw [inner_smul_right, hg_perp a, mul_zero]
  have hmixed_orth : ∀ v : E, ⟪t, v⟫ = 0 → ⟪mixed4 Y - mixed4 Z, v⟫ = 0 := by
    intro v hv
    have hm := hmoment v t
    have hL :
        (∑ a : Fin 3,
          (⟪axis4 Y a, v⟫ * ⟪axis4 Y a, t⟫ +
           ⟪axis4 Z a, v⟫ * ⟪axis4 Z a, t⟫))
        = ∑ a : Fin 3, (β a * ⟪f a, v⟫ + δ a * ⟪g a, v⟫) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      change ⟪u a, v⟫ * ⟪u a, t⟫ + ⟪d a, v⟫ * ⟪d a, t⟫
        = β a * ⟪f a, v⟫ + δ a * ⟪g a, v⟫
      rw [hu_inner_v a v hv, hu_inner_t a, hd_inner_v a v hv, hd_inner_t a]
      ring
    have hr : (2 : ℝ) * ⟪v, t⟫ - 2 * ⟪t, v⟫ * ⟪t, t⟫ = 0 := by
      have hvt : ⟪v, t⟫ = 0 := by rwa [real_inner_comm]
      rw [hv, hvt]
      ring
    rw [hL, hr] at hm
    have hdiff : mixed4 Y - mixed4 Z
        = (∑ a : Fin 3, β a • f a) + (∑ a : Fin 3, δ a • g a) := by
      rw [hP_def, hQ_def, sub_neg_eq_add]
    rw [hdiff, inner_add_left, sum_inner, sum_inner]
    simp_rw [inner_smul_left, conj_trivial]
    rw [← Finset.sum_add_distrib]
    exact hm
  have hmixed_eq : mixed4 Y = mixed4 Z := by
    have hv0 : ⟪t, mixed4 Y - mixed4 Z⟫ = 0 := by
      rw [inner_sub_right, hP_perp, hQ_perp, sub_zero]
    have hzero : ⟪mixed4 Y - mixed4 Z, mixed4 Y - mixed4 Z⟫ = 0 :=
      hmixed_orth (mixed4 Y - mixed4 Z) hv0
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)
  have henergy : ∀ v : E, ⟪v, center4 Y⟫ = 0 →
      ∑ i : Fin 3, (⟪flat4 Y i, v⟫ ^ 2 + ⟪flat4 Z i, v⟫ ^ 2) = 2 * ‖v‖ ^ 2 := by
    intro v hv0
    have hv' : ⟪v, t⟫ = 0 := by simpa [t] using hv0
    have hv : ⟪t, v⟫ = 0 := by rwa [real_inner_comm]
    have hm := hmoment v v
    have hL :
        (∑ a : Fin 3,
          (⟪axis4 Y a, v⟫ * ⟪axis4 Y a, v⟫ +
           ⟪axis4 Z a, v⟫ * ⟪axis4 Z a, v⟫))
        = ∑ a : Fin 3, (⟪f a, v⟫ ^ 2 + ⟪g a, v⟫ ^ 2) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      change ⟪u a, v⟫ * ⟪u a, v⟫ + ⟪d a, v⟫ * ⟪d a, v⟫
        = ⟪f a, v⟫ ^ 2 + ⟪g a, v⟫ ^ 2
      rw [hu_inner_v a v hv, hd_inner_v a v hv]
      ring
    rw [hL] at hm
    have hR : (2 : ℝ) * ⟪v, v⟫ - 2 * ⟪t, v⟫ * ⟪t, v⟫ = 2 * ‖v‖ ^ 2 := by
      rw [hv, real_inner_self_eq_norm_sq]
      ring
    rw [hR] at hm
    simp_rw [← hflatY, ← hflatZ] at hm
    exact hm
  have hcross : ∀ i j : Fin 4,
      ⟪Y i - (⟪Y i, center4 Y⟫ / h) • center4 Y,
        Z j - (⟪Z j, center4 Z⟫ / h) • center4 Z⟫
      ≤ 1 + ⟪Y i, center4 Y⟫ * ⟪Z j, center4 Z⟫ / h := by
    intro i j
    have hYZ : ⟪Y i, Z j⟫ ≤ 1 := by
      let k : Fin 8 := σ (Fin.castAdd 4 i)
      let l : Fin 8 := σ (Fin.natAdd 4 j)
      have hkl : k ≠ l := by
        intro hkl
        have h0 : Fin.castAdd 4 i = Fin.natAdd 4 j := σ.injective hkl
        have hv := congrArg Fin.val h0
        simp at hv
        omega
      have hx : ⟪X k, X l⟫ ≤ 1/3 := by
        rcases lt_or_gt_of_ne hkl with hlt | hgt
        · exact hXmax k l hlt
        · have h' := hXmax l k hgt
          rwa [real_inner_comm] at h'
      have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := by
        rw [← pow_two, Real.sq_sqrt (by norm_num)]
      rw [hYσ i, hZσ j, inner_smul_left, inner_smul_right, conj_trivial]
      change Real.sqrt 3 * (Real.sqrt 3 * ⟪X k, X l⟫) ≤ 1
      calc
        Real.sqrt 3 * (Real.sqrt 3 * ⟪X k, X l⟫)
            = (Real.sqrt 3 * Real.sqrt 3) * ⟪X k, X l⟫ := by ring
        _ = 3 * ⟪X k, X l⟫ := by rw [hs]
        _ ≤ 3 * (1/3) := by nlinarith
        _ = 1 := by norm_num
    let a : ℝ := ⟪Y i, t⟫
    let b : ℝ := ⟪Z j, t⟫
    have hprojY : (⟪Y i, center4 Y⟫ / h) • center4 Y = (a / h) • t := by
      simp [a, t]
    have hprojZ : (⟪Z j, center4 Z⟫ / h) • center4 Z = (b / h) • t := by
      dsimp only [b]
      rw [htZ]
      simp only [inner_neg_right, neg_div]
      rw [neg_smul, smul_neg, neg_neg]
    rw [hprojY, hprojZ]
    have hLHS : ⟪Y i - (a / h) • t, Z j - (b / h) • t⟫
        = ⟪Y i, Z j⟫ - a * b / h := by
      have hb' : ⟪t, Z j⟫ = b := by
        rw [real_inner_comm]
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        conj_trivial, hself, hb']
      field_simp [hhne]
      ring
    have hRHS : 1 + ⟪Y i, center4 Y⟫ * ⟪Z j, center4 Z⟫ / h = 1 - a * b / h := by
      have hay : ⟪Y i, center4 Y⟫ = a := by simp [a, t]
      have hbz : ⟪Z j, center4 Z⟫ = -b := by simp [b, htZ]
      rw [hay, hbz]
      ring
    rw [hLHS, hRHS]
    linarith
  refine ⟨hmixed_eq, ?_, hcross⟩
  intro v hv
  exact henergy v hv

