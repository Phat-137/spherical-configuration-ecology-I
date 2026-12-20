import SphereWork.M712.FixedCos
import SphereWork.M712.Polar
namespace Sphere.M712Bridge.Fx
open Real

def cp (i : ℤ) := cosT (mul piBound (point i))
def cosine (I : R) : R := ((cp I.2).1,(cp I.1).2)
def absR (I : R) : R := (max 0 (max I.1 (-I.2)),max (abs I.1) (abs I.2))
def sine (I : R) := cosine (absR (sub (point 549755813888) I))

theorem cp_ok {i : ℤ} (hl : 0 ≤ i) (hu : i ≤ S) :
    Fits (cp i) (cos (π*((i:ℝ)/unit))) := by
  have hi : Fits (point i) ((i:ℝ)/unit) := by
    simp [Fits,point,mul_div_cancel₀ _ pos.ne']
  apply cosT_ok (pi_ok.mul hi)
  constructor
  · exact mul_nonneg pi_pos.le (div_nonneg (by exact_mod_cast hl) pos.le)
  · apply le_trans _ pi_le_four
    exact mul_le_of_le_one_right pi_pos.le ((div_le_one pos).mpr (by unfold unit; exact_mod_cast hu))

theorem cosine_ok {I : R} {x : ℝ} (h : Fits I x) (l : 0 ≤ I.1) (u : I.2 ≤ S) :
    Fits (cosine I) (cos (π*x)) := by
  have valid : I.1 ≤ I.2 := by exact_mod_cast h.1.trans h.2
  have hx : (I.1:ℝ)/unit ≤ x := (div_le_iff₀ pos).mpr (by rw [mul_comm]; exact h.1)
  have hy : x ≤ (I.2:ℝ)/unit := (le_div_iff₀ pos).mpr (by rw [mul_comm]; exact h.2)
  have hp := mul_nonneg pi_pos.le (div_nonneg (show (0:ℝ) ≤ I.1 by exact_mod_cast l) pos.le)
  have hq := mul_le_of_le_one_right pi_pos.le
    (show (I.2:ℝ)/unit ≤ 1 from (div_le_one pos).mpr (by unfold unit; exact_mod_cast u))
  have hm := mul_le_mul_of_nonneg_left hx pi_pos.le
  have hn := mul_le_mul_of_nonneg_left hy pi_pos.le
  exact ⟨(cp_ok (l.trans valid) u).1.trans (mul_le_mul_of_nonneg_left
    (cos_le_cos_of_nonneg_of_le_pi (hp.trans hm) hq hn) pos.le),
    (mul_le_mul_of_nonneg_left (cos_le_cos_of_nonneg_of_le_pi hp (hn.trans hq) hm) pos.le).trans
      (cp_ok l (valid.trans u)).2⟩

theorem abs_ok {I : R} {x : ℝ} (h : Fits I x) : Fits (absR I) |x| := by
  simp only [Fits,absR,Int.cast_zero,Int.cast_max,Int.cast_neg,Int.cast_abs]
  rw [← abs_of_pos pos,← abs_mul]
  have l := h.1
  have u := h.2
  refine ⟨max_le (abs_nonneg _) (max_le (l.trans (le_abs_self _))
    ((neg_le_neg u).trans (neg_le_abs _))),?_⟩
  exact abs_le.mpr ⟨by linarith [neg_le_abs (I.1:ℝ),le_max_left |(I.1:ℝ)| |(I.2:ℝ)|],
    u.trans ((le_abs_self _).trans (le_max_right _ _))⟩

theorem sine_ok {I : R} {x : ℝ} (h : Fits I x) (l : 0 ≤ I.1) (u : I.2 ≤ S) :
    Fits (sine I) (sin (π*x)) := by
  have hp : Fits (point 549755813888) (1/2) := by norm_num [Fits,point,unit]
  have hv : I.1 ≤ I.2 := by exact_mod_cast h.1.trans h.2
  have hu : (absR (sub (point 549755813888) I)).2 ≤ S := by
    simp only [absR,sub,add,neg,point,max_le_iff,abs_le,S] at *
    omega
  rw [show π*x = π/2-π*(1/2-x) by ring,sin_pi_div_two_sub]
  rw [show cos (π*(1/2-x)) = cos (π*|1/2-x|) by
    rcases le_total 0 (1/2-x) with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,mul_neg,cos_neg]]
  exact cosine_ok (abs_ok (hp.sub h)) (le_max_left _ _) hu

def selected (B : Box) (tag : ℕ) : Bool :=
  if tag = 1 then decide (S < (B 4).1 + (B 3).1 ∨ (B 5).2 < (B 3).1)
  else decide (∀ i, 0 ≤ (B i).1 ∧ (B i).2 ≤ S) &&
    test tag ⟨cosine (B 0),sine (B 0),neg (cosine (B 3)),sine (B 3)⟩
      ⟨cosine (B 1),sine (B 1),cosine (B 4),sine (B 4)⟩
      ⟨cosine (B 2),sine (B 2),cosine (B 5),neg (sine (B 5))⟩

theorem selected_ok {a b m h k d : ℝ} {p : Fin 6 → ℝ} {B : Box} {tag : ℕ}
    (hc : chart p a b m h k d) (hr : contains initial p) (hm : contains B p)
    (ok : selected B tag = true) : Leaf a b m h k d B := by
  unfold selected at ok
  split at ok
  next => exact Or.inl (of_decide_eq_true ok)
  next =>
    obtain ⟨hb,hval⟩ := Bool.and_eq_true_iff.mp ok
    have hv := of_decide_eq_true hb
    have fit (i : Fin 6) : Fits (B i) (p i/unit) := by
      unfold Fits; rw [mul_div_cancel₀ _ pos.ne']; exact hm i
    have co (i : Fin 6) : Fits (cosine (B i)) (cos (angle p i)) :=
      cosine_ok (fit i) (hv i).1 (hv i).2
    have si (i : Fin 6) : Fits (sine (B i)) (sin (angle p i)) :=
      sine_ok (fit i) (hv i).1 (hv i).2
    refine test_ok hc hr ?_ ?_ ?_ tag hval
    · rw [Polar.Good,cos_pi_sub,sin_pi_sub]
      exact ⟨co 0,si 0,(co 3).neg,si 3⟩
    · exact ⟨co 1,si 1,co 4,si 4⟩
    · rw [Polar.Good,cos_neg,sin_neg]
      exact ⟨co 2,si 2,co 5,(si 5).neg⟩

end Sphere.M712Bridge.Fx

