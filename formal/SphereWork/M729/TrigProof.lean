import SphereWork.M729.SeedBound

namespace Sphere.Proofs.M729Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

noncomputable section

/-! Repeated doubling and certified short rotations. -/

private lemma allowance_le {n : ℕ} (hn : n ≤ 50) : allowance n ≤ factor := by
  exact (Nat.sub_le_sub_right (Nat.mul_le_mul_left (1024*den)
    (Nat.pow_le_pow_right (by decide : 0 < 6) hn)) 1).trans (by decide)

private lemma allowance_step (n : ℕ) :
    3 * allowance n + 1 + (3 * allowance n + 1) ≤ allowance (n+1) := by
  unfold allowance
  rw [pow_succ, ← Nat.mul_assoc]
  have h : 0 < 1024 * den * 6^n :=
    Nat.mul_pos (by decide : 0 < 1024 * den) (pow_pos (by decide) _)
  omega

private lemma big_mul {x y u v e} (h : Near big x u 1 e) (k : Near big y v 1 e)
    (he : e ≤ factor) : Near big (x*y) (ml big u v) 1 (3*e+1) := by
  have hmag : |x*y| ≤ ((1:ℕ):ℝ)*((1:ℕ):ℝ) := by
    rw [abs_mul]
    exact mul_le_mul h.mag k.mag (abs_nonneg _) (Nat.cast_nonneg _)
  have he' : e ≤ big := he.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < den))
  have hprod : e*e ≤ e*big := Nat.mul_le_mul_left e he'
  simp only [Nat.cast_one, one_mul] at hmag
  refine ⟨by simpa only [Nat.cast_one] using hmag, ?_⟩
  exact (h.err.mul_cost k.err h.mag k.mag (by linarith [abs_le.mp hmag])
    (by decide) hprod).weaken (by omega)

private lemma double_ok {x n : ℕ} (hx : x ≤ 6*den) (hn : n ≤ 50) :
    Trig big ((2:ℝ)^n * tiny x) ((seed x).double big n) (allowance n) := by
  induction n with
  | zero => simpa only [pow_zero, one_mul, Spin.double] using seed_ok hx
  | succ n ih =>
    have hh := ih (by omega)
    have he := allowance_le (by omega : n ≤ 50)
    have hcc := big_mul hh.c hh.c he
    have hss := big_mul hh.s hh.s he
    have hsc := big_mul hh.s hh.c he
    have hcs := big_mul hh.c hh.s he
    rw [pow_succ, mul_right_comm, mul_two, Spin.double]
    constructor
    · rw [Real.cos_add]
      exact (hcc.sub hss).err.weaken (allowance_step _)
    · rw [show ∀ t, Real.sin (t+t) = Real.sin t*Real.cos t + Real.cos t*Real.sin t from
        fun t => by rw [Real.sin_add]]
      have hres := (hsc.add hcs).err.weaken (allowance_step n)
      simp only [Spin.turn]
      exact hres

private lemma shrink {x u : ℝ} {v : ℕ} (h : Close big x v (allowance 50))
    (hu : u = x) : Close den u (Nat.div v factor) 2 := by
  subst u
  have h' := h.weaken (allowance_le (by decide : 50 ≤ 50))
  unfold Close big at h'
  rw [Nat.cast_mul, ← mul_assoc] at h'
  have h'' : |(v:ℝ) - (64+x)*den*factor| ≤ 1*(factor:ℝ) := by rwa [one_mul]
  change Close den x (v / factor) 2
  simpa only [Close, Nat.cast_ofNat, one_add_one_eq_two] using
    floor_bound v factor (by decide) h''

lemma trig_ok {x : ℕ} (hx : x ≤ 6*den) : Trig den (realOf x) (trig x) 2 := by
  have ht := double_ok hx (by decide : 50 ≤ 50)
  rw [tiny, mul_div_cancel₀ _ (by norm_num : (2:ℝ)^50 ≠ 0)] at ht
  exact ⟨shrink ht.cos rfl, shrink ht.sin rfl⟩

lemma Trig.back {x u e} (h : Trig den x u e) : Trig den (-x) u.back e := by
  rw [show u.back = ⟨u.c, fixNeg u.s⟩ from rfl]
  constructor
  · rw [Real.cos_neg]
    exact h.cos
  · rw [Real.sin_neg]
    exact h.s.neg.err

lemma Trig.turn {x y u v e f} (h : Trig den x u e) (k : Trig den y v f)
    (hf : e*f ≤ den := by decide) :
    Trig den (x+y) (u.turn v) (2*(e+f+2)) := by
  have hcc := h.c.mul k.c (hf := hf)
  have hss := h.s.mul k.s (hf := hf)
  have hsc := h.s.mul k.c (hf := hf)
  have hcs := h.c.mul k.s (hf := hf)
  constructor
  · rw [Real.cos_add]
    exact (hcc.sub hss).err.weaken (by omega)
  · rw [show Real.sin (x+y) = Real.sin x*Real.cos y + Real.cos x*Real.sin y by
      rw [Real.sin_add]]
    have hres := (hsc.add hcs).err.weaken (f := 2*(e+f+2)) (by omega)
    simp only [Spin.turn]
    exact hres

lemma Trig.weaken {x u e f} (h : Trig den x u e) (he : e ≤ f) : Trig den x u f :=
  ⟨h.cos.weaken he, h.sin.weaken he⟩

end
end Sphere.Proofs.M729Work
