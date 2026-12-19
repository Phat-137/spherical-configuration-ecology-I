import SphereWork.M528.M3P.Global
import SphereWork.M528.D1.UniformExistence

/-!
# Uniform collision-freeness on a compact exponent window

For `s` in a compact interval of positive exponents, a configuration with
penalized energy below that of a cap-feasible configuration `Z` is injective
for all sufficiently large penalty exponent `H`; the threshold is uniform in
`s`.
-/

noncomputable section
set_option maxHeartbeats 2000000
open scoped RealInnerProductSpace BigOperators Topology
open Filter Topology

namespace Sphere.Proofs.M528Work.M4Q

open Sphere Sphere.Tasks Sphere.Proofs.M528Work.M3P
open Sphere.Proofs.M528Work.D1

/-- Uniform-in-`s` collision-freeness for a fixed cap-feasible comparison
configuration `Z`. -/
theorem collision_free_window
    {s1 s2 M c : ℝ} (hs1 : 0 < s1) (hs12 : s1 ≤ s2)
    (hc : 0 < c) (hM : M < 1) {Z : Points 7} (hZ : MaxLe Z M)
    (hZenergy : ∃ Bz : ℝ, ∀ s ∈ Set.Icc s1 s2,
      Energy (dot (softExp s)) Z ≤ Bz) :
    ∃ H0 : ℝ, ∀ H ≥ H0, ∀ s ∈ Set.Icc s1 s2, ∀ Y ∈ KP,
      EH (softExp s) M c H Y ≤ EH (softExp s) M c H Z →
        Function.Injective Y := by
  obtain ⟨Bz, hBz⟩ := hZenergy
  -- explicit uniform lower bound for softExp on [-1,1]
  let m0 : ℝ := -((Real.exp s2 + 1) / s1)
  have hm0 : ∀ s ∈ Set.Icc s1 s2, ∀ t ∈ Set.Icc (-1 : ℝ) 1, m0 ≤ softExp s t := by
    intro s hs t ht
    have hs0 : 0 < s := lt_of_lt_of_le hs1 hs.1
    have h1 : |Real.exp (s * t) - 1| ≤ Real.exp s2 + 1 := by
      rw [abs_le]
      constructor
      · have hpos1 := Real.exp_pos (s * t)
        have hpos2 := Real.exp_pos s2
        linarith
      · have hle : Real.exp (s * t) ≤ Real.exp s2 := by
          apply Real.exp_le_exp.mpr
          have hts : |s * t| ≤ s2 := by
            rw [abs_mul, abs_of_pos hs0]
            have ht' : |t| ≤ 1 := by rw [abs_le]; exact ⟨ht.1, ht.2⟩
            obtain ⟨ht1, ht2⟩ := abs_le.mp ht'
            have hsle : s ≤ s2 := hs.2
            nlinarith [hs0, ht1, ht2, hsle]
          exact (le_abs_self _).trans hts
        linarith
    have hb : -(Real.exp s2 + 1) ≤ Real.exp (s * t) - 1 := (abs_le.mp h1).1
    have h2 : -((Real.exp s2 + 1) / s) ≤ (Real.exp (s * t) - 1) / s := by
      rw [le_div_iff₀ hs0]
      have hmul : ((Real.exp s2 + 1) / s) * s = Real.exp s2 + 1 := by
        field_simp [hs0.ne']
      linarith
    have h3 : (Real.exp s2 + 1) / s ≤ (Real.exp s2 + 1) / s1 :=
      div_le_div_of_nonneg_left (by positivity) hs1 hs.1
    have h4 : -((Real.exp s2 + 1) / s1) ≤ (Real.exp (s * t) - 1) / s := by linarith
    simpa [softExp, m0] using h4
  set N : ℝ := ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j), (1 : ℝ)
    with hN
  have hN21 : N = 21 := by
    have hc : ∑ i : Fin 7, (Finset.univ.filter (fun j : Fin 7 => i < j)).card = 21 := by
      decide
    rw [hN]
    simp only [Finset.sum_const, nsmul_eq_mul]
    rw [← Finset.sum_mul]
    have : (∑ i : Fin 7, ((Finset.univ.filter (fun j : Fin 7 => i < j)).card : ℝ)) = 21 := by
      exact_mod_cast hc
    simpa using this
  set B : ℝ := Bz - N * m0 + c * N with hBdef
  have h1M : 0 < 1 - M := by linarith
  have hk : 0 < c * (1 - M) ^ 2 / 2 := by positivity
  refine ⟨max 1 ((B + 1) / (c * (1 - M) ^ 2 / 2)), ?_⟩
  intro H hH s hs Y hY hle
  have hH1 : (1 : ℝ) ≤ H := le_trans (le_max_left _ _) hH
  have hHB : (B + 1) / (c * (1 - M) ^ 2 / 2) ≤ H := le_trans (le_max_right _ _) hH
  rw [div_le_iff₀ hk] at hHB
  by_contra hninj
  obtain ⟨a, b, hab, hne⟩ : ∃ a b, Y a = Y b ∧ a ≠ b := by
    simp only [Function.Injective, not_forall] at hninj
    obtain ⟨a, b, h1, h2⟩ := hninj
    exact ⟨a, b, h1, h2⟩
  obtain ⟨p, q, hpq, hYpq⟩ : ∃ p q : Fin 7, p < q ∧ Y p = Y q := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨a, b, h, hab⟩
    · exact ⟨b, a, h, hab.symm⟩
  have hHpos : 0 < H := by linarith
  -- lower bound for Energy Y
  have hfY : N * m0 ≤ Energy (dot (softExp s)) Y := by
    rw [hN]
    simp only [Finset.sum_mul, one_mul]
    unfold Energy dot
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
    have hmem := inner_mem_Icc (hY i) (hY j)
    exact hm0 s hs _ ⟨hmem.1, hmem.2⟩
  -- penalty lower bound
  have hpen : c * H * (1 - M) ^ 2 / 2 ≤
      ∑ i, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
        c / H * Real.exp (H * (⟪Y i, Y j⟫ - M)) := by
    have hterm : c / H * Real.exp (H * (⟪Y p, Y q⟫ - M)) ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => p < j),
          c / H * Real.exp (H * (⟪Y p, Y j⟫ - M)) :=
      Finset.single_le_sum (f := fun j => c / H * Real.exp (H * (⟪Y p, Y j⟫ - M)))
        (fun j _ => by positivity) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq⟩)
    have hrow : ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => p < j),
          c / H * Real.exp (H * (⟪Y p, Y j⟫ - M)) ≤
        ∑ i, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
          c / H * Real.exp (H * (⟪Y i, Y j⟫ - M)) :=
      Finset.single_le_sum (f := fun i => ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
        c / H * Real.exp (H * (⟪Y i, Y j⟫ - M)))
        (fun i _ => Finset.sum_nonneg fun j _ => by positivity)
        (Finset.mem_univ p)
    have hval : ⟪Y p, Y q⟫ = 1 := by
      rw [← hYpq, real_inner_self_eq_norm_sq, hY p, one_pow]
    have hexp : (H * (1 - M)) ^ 2 / 2 ≤ Real.exp (H * (⟪Y p, Y q⟫ - M)) := by
      rw [hval]
      have := Real.quadratic_le_exp_of_nonneg (x := H * (1 - M)) (by positivity)
      nlinarith [mul_pos hHpos h1M]
    have hmul : c * H * (1 - M) ^ 2 / 2 ≤
        c / H * Real.exp (H * (⟪Y p, Y q⟫ - M)) := by
      have h := mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ c / H)
      have he : c / H * ((H * (1 - M)) ^ 2 / 2) = c * H * (1 - M) ^ 2 / 2 := by
        field_simp
      linarith
    linarith
  -- upper bound for Energy Z + penalty Z
  have hZpen : ∑ i, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
      c / H * Real.exp (H * (⟪Z i, Z j⟫ - M)) ≤ c * N := by
    rw [hN]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hij := (Finset.mem_filter.mp hj).2
    have he : Real.exp (H * (⟪Z i, Z j⟫ - M)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonneg_of_nonpos hHpos.le (by linarith [hZ i j hij])
    have hcH : c / H ≤ c := div_le_self hc.le hH1
    calc c / H * Real.exp (H * (⟪Z i, Z j⟫ - M)) ≤ c / H * 1 :=
          mul_le_mul_of_nonneg_left he (by positivity)
      _ ≤ c * 1 := by linarith
  have hZle : Energy (dot (softExp s)) Z ≤ Bz := hBz s hs
  rw [EH_split, EH_split] at hle
  have hBval : Bz - N * m0 + c * N ≤
      Energy (dot (softExp s)) Z - N * m0 + c * N := by linarith
  -- contradiction
  have hHB' : B + 1 ≤ H * (c * (1 - M) ^ 2 / 2) := hHB
  have hpenH : c * H * (1 - M) ^ 2 / 2 = H * (c * (1 - M) ^ 2 / 2) := by ring
  have hlow : N * m0 + H * (c * (1 - M) ^ 2 / 2) ≤ Bz + c * N := by
    have h1 : Energy (dot (softExp s)) Y + ∑ i, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
        c / H * Real.exp (H * (⟪Y i, Y j⟫ - M)) ≤ Bz + c * N := by linarith
    nlinarith [hfY, hpen, hpenH]
  have hup : Bz + c * N = B + N * m0 := by dsimp [B]; ring
  linarith [hlow, hup, hHB']

end Sphere.Proofs.M528Work.M4Q
