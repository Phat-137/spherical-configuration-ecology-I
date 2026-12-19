import SphereWork.M733.Bridge
import ReplayCore

noncomputable section
namespace Sphere.M733Proof
open Sphere.Tasks Sphere.Numerics

def lin (p q r : ℝ) (x z u : ℤ) : ℝ := p*x+q*z+r*u

private lemma negSum {p q r x z u : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : 0 < p+q+r) (hx : x < 0) (hz : z < 0) (hu : u < 0) :
    p*x+q*z+r*u < 0 := by
  have a := mul_nonpos_of_nonneg_of_nonpos hp hx.le
  have b := mul_nonpos_of_nonneg_of_nonpos hq hz.le
  have c := mul_nonpos_of_nonneg_of_nonpos hr hu.le
  rcases hp.eq_or_lt with e|e
  · rcases hq.eq_or_lt with f|f
    · linarith [mul_neg_of_pos_of_neg (show 0 < r by linarith) hu]
    · linarith [mul_neg_of_pos_of_neg f hz]
  · linarith [mul_neg_of_pos_of_neg e hx]

/-- The three weights include the positive scale of the direction. -/
theorem cut_excludes {a b x y z w u v : ℤ} (ok : cut a b x y z w u v = true)
    {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (h : 0 < p+q+r)
    (ha : (a : ℝ) ≤ lin p q r x z u)
    (hb : b ≠ 0 → (b : ℝ) ≤ lin p q r y w v) : False := by
  unfold cut at ok
  split at ok
  · rw [decide_eq_true_eq] at ok
    obtain ⟨h1,h2,h3,h4⟩ := ok
    exact (negSum hp hq hr h (show (x:ℝ) < 0 by exact_mod_cast h2)
      (show (z:ℝ) < 0 by exact_mod_cast h3)
      (show (u:ℝ) < 0 by exact_mod_cast h4)).not_ge
      (le_trans (by exact_mod_cast h1 : (0:ℝ) ≤ a) ha)
  · rw [decide_eq_true_eq] at ok
    obtain ⟨h1,h2,h3,h4,h5⟩ := ok
    have h₁ : (0:ℝ) < a := by exact_mod_cast h1
    have h₂ : (b:ℝ) < 0 := by exact_mod_cast h2
    have hn := negSum hp hq hr h
      (sub_neg.mpr (show (a:ℝ)*y < b*(x:ℝ) by exact_mod_cast h3))
      (sub_neg.mpr (show (a:ℝ)*w < b*(z:ℝ) by exact_mod_cast h4))
      (sub_neg.mpr (show (a:ℝ)*v < b*(u:ℝ) by exact_mod_cast h5))
    have hA := mul_le_mul_of_nonpos_left ha h₂.le
    have hB := mul_le_mul_of_nonneg_left (hb h2.ne) h₁.le
    unfold lin at hA hB
    linarith only [hn,hA,hB]

/-- The three diagonal floors are squares. The off-diagonal floors are
negative half-products, so their combined lower bound is a sum of squares. -/
theorem triangle_pos {p q r a b c xx yy zz xy yz zx : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (h : 0 < p+q+r)
    (hxx : a*a < xx) (hyy : b*b < yy) (hzz : c*c < zz)
    (hxy : -(a*b)/2 < xy) (hyz : -(b*c)/2 < yz) (hzx : -(c*a)/2 < zx) :
    0 < p^2*xx+q^2*yy+r^2*zz+2*(p*q*xy+q*r*yz+r*p*zx) := by
  have hn := negSum (sq_nonneg p) (sq_nonneg q) (sq_nonneg r)
    (by nlinarith [sq_nonneg (p-q),sq_nonneg (q-r),sq_nonneg (r-p),
      pow_pos h 2]) (sub_neg.mpr hxx) (sub_neg.mpr hyy) (sub_neg.mpr hzz)
  linarith only [hn, mul_le_mul_of_nonneg_left hxy.le (mul_nonneg hp hq),
    mul_le_mul_of_nonneg_left hyz.le (mul_nonneg hq hr),
    mul_le_mul_of_nonneg_left hzx.le (mul_nonneg hr hp),
    sq_nonneg (p*a-q*b),sq_nonneg (q*b-r*c),sq_nonneg (r*c-p*a)]

end Sphere.M733Proof
