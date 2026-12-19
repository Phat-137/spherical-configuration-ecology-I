import SphereWork.M733.Coefficients
noncomputable section
namespace Sphere.M733Proof.Mid
open Sphere.Proofs.M732Work
def remP (x c : ℝ) (k : ℕ) := x^(k+2)-c^(k+2)-((k:ℝ)+2)*c^(k+1)*(x-c)
def capP (m d : ℝ) (k : ℕ) := ((k:ℝ)+2)*((k:ℝ)+1)/2*d^2*m^k
lemma rem_bound {x c m d : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c)
    (xm : x ≤ m) (cm : c ≤ m) (hd : |x-c| ≤ d) (k : ℕ) :
    0 ≤ remP x c k ∧ remP x c k ≤ capP m d k := by
  have sq : (x-c)^2 ≤ d^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hd 2
  have hm := hc.trans cm
  induction k with
  | zero =>
    unfold remP capP
    norm_num
    constructor <;> nlinarith [sq_nonneg (x-c)]
  | succ k ih =>
    have e : remP x c (k+1) = x*remP x c k + ((k:ℝ)+2)*c^(k+1)*(x-c)^2 := by
      unfold remP
      push_cast
      ring
    rw [e]
    refine ⟨add_nonneg (mul_nonneg hx ih.1) (by positivity),?_⟩
    have a := mul_le_mul xm ih.2 ih.1 hm
    have b := mul_le_mul (pow_le_pow_left₀ hc cm (k+1)) sq (sq_nonneg _) (pow_nonneg hm _)
    refine (add_le_add a (show ((k:ℝ)+2)*c^(k+1)*(x-c)^2 ≤ ((k:ℝ)+2)*(m^(k+1)*d^2) by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left b (by positivity))).trans ?_
    unfold capP
    push_cast
    exact le_of_eq (by ring)
lemma pair_rem {p : Pulse} (hp : p.Sound) {c m d y : ℝ} (hc : 0 ≤ c) (cm : c ≤ m)
    (hm : p.v ≤ m) (hd : |p.v-c| ≤ d) (hy : |p.w| ≤ y) (k : ℕ) :
    let u := p.A (k+2)-c^(k+2)-((k:ℝ)+2)*c^(k+1)*(p.v-c)
    0 ≤ u ∧ u ≤ capP m d k + capP (m+y) y k := by
  have pos := hp.v0
  have hy0 := (abs_nonneg _).trans hy
  have e := rem_bound pos hc hm cm hd k
  have a := rem_bound (show 0 ≤ p.v+p.w by linarith [(abs_le.mp hp).1]) pos
    (add_le_add hm (abs_le.mp hy).2) (by linarith : p.v ≤ m+y) (by simpa using hy : |p.v+p.w-p.v| ≤ y) k
  have b := rem_bound (show 0 ≤ p.v-p.w by linarith [(abs_le.mp hp).2]) pos
    (by linarith [(abs_le.mp hy).1] : p.v-p.w ≤ m+y) (by linarith : p.v ≤ m+y)
    (by simpa [sub_eq_add_neg] using hy : |p.v-p.w-p.v| ≤ y) k
  unfold remP at e a b
  dsimp [Pulse.A]
  constructor <;> linarith only [a.1,a.2,b.1,b.2,e.1,e.2]
#print axioms pair_rem
end Sphere.M733Proof.Mid
