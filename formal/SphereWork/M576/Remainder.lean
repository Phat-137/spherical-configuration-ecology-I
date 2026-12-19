import SphereWork.M576.Frame

noncomputable section
namespace Sphere.Proofs.M576Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace BigOperators Topology

/-- A first-derivative estimate suffices since the exponent on the
given path is little-oh of ε^(3/2). This includes the zero exponent. -/
private lemma rest_bound {s : ℝ} (hs : |s| ≤ 1) {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |(thresholdPot s x - x^2) - (thresholdPot s y - y^2)| ≤ 2 * |s| * |x-y| := by
  by_cases h : s = 0
  · simp [h,thresholdPot]
  let f (t : ℝ) := 2 / s^2 * (Real.exp (s*t)-1-s*t) - t^2
  let g (t : ℝ) := 2 / s * (Real.exp (s*t)-1-s*t)
  have hd (t : ℝ) : HasDerivAt f (g t) t := by
    have ht := (hasDerivAt_id' t).const_mul s
    have ht2 : HasDerivAt (fun x : ℝ => x^2) (1*t+t*1) t := by
      simp only [sq]
      exact (hasDerivAt_id' t).mul (hasDerivAt_id' t)
    have he := (((ht.exp.sub_const 1).sub ht).const_mul (2/s^2)).sub ht2
    convert he using 1
    unfold g
    field_simp
    ring
  have bound (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) : ‖deriv f t‖ ≤ 2 * |s| := by
    rw [(hd t).deriv,Real.norm_eq_abs]
    unfold g
    rw [abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have tt := abs_le.mpr ht
    have le : |s*t| ≤ |s| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg s) tt
    have hh : (s*t)^2 ≤ |s|^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) le 2
    have hb := (Real.abs_exp_sub_one_sub_id_le (le.trans hs)).trans hh
    apply (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2/|s|)).trans_eq
    have hne := abs_ne_zero.mpr h
    field_simp
  have c := (convex_Icc (-1:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (hd t).differentiableAt) bound (abs_le.mp hy) (abs_le.mp hx)
  simpa only [f,thresholdPot,ite_eq_right h,Real.norm_eq_abs] using c

private lemma dot_dist {X Z : Points 8} (hx : UnitPoints X) (hz : UnitPoints Z) (i j) :
    |⟪X i,X j⟫ - ⟪Z i,Z j⟫| ≤ 2 * ‖X-Z‖ := by
  have d (k : Fin 8) : ‖X k - Z k‖ ≤ ‖X-Z‖ := norm_le_pi_norm (X-Z) k
  have p := abs_real_inner_le_norm (X i - Z i) (X j)
  have q := abs_real_inner_le_norm (Z i) (X j - Z j)
  rw [hx,mul_one,inner_sub_left] at p
  rw [hz,one_mul,inner_sub_right] at q
  exact abs_le.mpr ⟨by linarith [(abs_le.mp p).1,(abs_le.mp q).1,d i,d j],
    by linarith [(abs_le.mp p).2,(abs_le.mp q).2,d i,d j]⟩

theorem moment_compare {Y Z : Points 8} {s : ℝ} (hy : UnitPoints Y) (hz : UnitPoints Z)
    (hs : |s| ≤ 1) (hm : Energy (dot (thresholdPot s)) Y ≤ Energy (dot (thresholdPot s)) Z) :
    moment Y 2 - moment Z 2 ≤ 256 * |s| * ‖Y-Z‖ := by
  let C := 4 * |s| * ‖Y-Z‖
  let f (X : Points 8) (i j : Fin 8) :=
    if i < j then thresholdPot s ⟪X i,X j⟫ - ⟪X i,X j⟫^2 else 0
  have hf (X : Points 8) :
      ∑ i, ∑ j, f X i j = Energy (dot (thresholdPot s)) X - moment X 2 := by
    simp only [f,moment,Energy,dot,← Finset.sum_filter,Finset.sum_sub_distrib]
  have he (i j) : f Z i j - f Y i j ≤ C := by
    unfold f
    split
    · have h (X : Points 8) (u : UnitPoints X) : |⟪X i,X j⟫| ≤ 1 := by
        simpa only [u i,u j,one_mul] using abs_real_inner_le_norm (X i) (X j)
      have b := rest_bound hs (h Z hz) (h Y hy)
      have t := dot_dist hz hy i j
      rw [norm_sub_rev] at t
      refine (le_abs_self _).trans (b.trans ?_)
      unfold C
      linarith [mul_le_mul_of_nonneg_left t (abs_nonneg s)]
    · rw [sub_self]
      unfold C
      positivity
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => he i j
  simp only [Finset.sum_sub_distrib,hf,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,C] at hh
  linarith

end Sphere.Proofs.M576Work
