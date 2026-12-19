import SphereWork.M712.Cosine
noncomputable section
namespace Sphere.M712Bridge.Cosine
open Real
private lemma mono {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 1) (h : x ≤ y) :
    cos (π*y) ≤ cos (π*x) :=
  cos_le_cos_of_nonneg_of_le_pi (mul_nonneg pi_pos.le hx)
    (mul_le_of_le_one_right pi_pos.le hy) (mul_le_mul_of_nonneg_left h pi_pos.le)

theorem co {x l u : ℝ} (hl : 0 ≤ l) (hu : u ≤ 2) (hx : |x| ∈ Set.Icc l u) :
    (if u ≤ 1 then cos (π*u) else if 1 ≤ l then cos (π*(2-l)) else -1) ≤ cos (π*x) ∧
    cos (π*x) ≤ cos (π*min l (2-u)) := by
  refine ⟨?_,(cosine_bound _ _ _ hl hu hx).2⟩
  rw [folded (x:=x)]
  have hp : 0 ≤ min |x| (2-|x|) := le_min (abs_nonneg _) (sub_nonneg.mpr (hx.2.trans hu))
  split
  next h => exact mono hp h ((min_le_left _ _).trans hx.2)
  next =>
    split
    next h => exact mono hp (by linarith) ((min_le_right _ _).trans (by linarith [hx.1]))
    next => exact neg_one_le_cos _

theorem si (x : ℝ) : sin (π*x) = cos (π*(1/2-x)) := by
  rw [show π*(1/2-x) = π/2-π*x by ring,cos_pi_div_two_sub]

theorem grid {i t L R U V : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hi : i ∈ Set.Icc (0:ℝ) 65535)
    (h1 : C 18 (π*(i/65536)) ∈ Set.Icc L R)
    (h2 : C 18 (π*((i+1)/65536)) ∈ Set.Icc U V) :
    cos (π*((i+t)/65536)) ∈ Set.Icc
      ((1-t)*L+t*U-1/unit-2/65536^2)
      ((1-t)*R+t*V+1/unit+2/65536^2) := by
  let x := π*(i/65536)
  let y := π*((i+1)/65536)
  have hp : π < 4 := by
    let g := fun z : ℝ => sin z - z*cos z
    have dg (z : ℝ) : HasDerivAt g (z*sin z) z := by
      apply ((hasDerivAt_sin z).sub ((hasDerivAt_id' z).mul (hasDerivAt_cos z))).congr_deriv
      ring
    obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope g (fun z => z*sin z)
      (show (0:ℝ) < π/4 by positivity)
      (fun y _ => (dg y).continuousAt.continuousWithinAt) (fun y _ => dg y)
    have hh := mul_pos hc.1 (sin_pos_of_pos_of_lt_pi hc.1 (by linarith [hc.2,pi_pos]))
    rw [he,sub_zero] at hh
    rw [lt_div_iff₀ (by positivity),zero_mul] at hh
    have q := hh
    simp [g,sin_pi_div_four,cos_pi_div_four] at q
    by_contra! h
    linarith [mul_le_mul_of_nonneg_right h (show 0 ≤ Real.sqrt 2 by positivity)]
  have ex := abs_le.mp (table_error (x:=x) (by
    unfold x; constructor
    · exact mul_nonneg pi_pos.le (by linarith [hi.1])
    · exact (mul_le_of_le_one_right pi_pos.le (by linarith [hi.2])).trans hp.le))
  have ey := abs_le.mp (table_error (x:=y) (by
    unfold y; constructor
    · exact mul_nonneg pi_pos.le (by linarith [hi.1])
    · exact (mul_le_of_le_one_right pi_pos.le (by linarith [hi.2])).trans hp.le))
  have h := abs_le.mp (interpolate x y t ht (by
    rw [show y-x=π/65536 by unfold x y; ring,abs_of_pos (by positivity)]
    linarith))
  rw [show (1-t)*x+t*y = π*((i+t)/65536) by unfold x y; ring] at h
  change C 18 x ∈ Set.Icc L R at h1
  change C 18 y ∈ Set.Icc U V at h2
  have a := sub_nonneg.mpr ht.2
  constructor
  · linarith only [h.2,mul_le_mul_of_nonneg_left (show L-1/unit ≤ cos x by linarith [h1.1,ex.1]) a,
      mul_le_mul_of_nonneg_left (show U-1/unit ≤ cos y by linarith [h2.1,ey.1]) ht.1]
  · linarith only [h.1,mul_le_mul_of_nonneg_left (show cos x ≤ R+1/unit by linarith [h1.2,ex.2]) a,
      mul_le_mul_of_nonneg_left (show cos y ≤ V+1/unit by linarith [h2.2,ey.2]) ht.1]
end Sphere.M712Bridge.Cosine

