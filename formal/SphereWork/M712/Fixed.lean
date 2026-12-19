import SphereWork.M712.Angles

namespace Sphere.M712Bridge.Fx
abbrev R := ℤ × ℤ
abbrev S : ℤ := 1099511627776
def Fits (I : R) (x : ℝ) := (I.1:ℝ) ≤ unit*x ∧ unit*x ≤ I.2

def add (a b : R) : R := (a.1+b.1,a.2+b.2)
def neg (a : R) : R := (-a.2,-a.1)
def sub (a b : R) : R := add a (neg b)
def point (n : ℤ) : R := (n,n)
def divN (a : R) (q : ℤ) : R := (a.1/q,-((-a.2)/q))
def prod (a b : R) : R :=
  (min (min (a.1*b.1) (a.1*b.2)) (min (a.2*b.1) (a.2*b.2)),
   max (max (a.1*b.1) (a.1*b.2)) (max (a.2*b.1) (a.2*b.2)))
def mul (a b : R) : R := divN (prod a b) S
def cap (I : R) : R := (max (-S) I.1,min S I.2)
theorem pos : 0 < unit := by unfold unit; norm_num
variable {a b : R} {x y : ℝ}
theorem Fits.add (hx : Fits a x) (hy : Fits b y) : Fits (Fx.add a b) (x+y) := by
  simp only [Fits,Fx.add,Int.cast_add,mul_add]
  exact ⟨add_le_add hx.1 hy.1,add_le_add hx.2 hy.2⟩
theorem Fits.neg (hx : Fits a x) : Fits (Fx.neg a) (-x) := by
  simp only [Fits,Fx.neg,Int.cast_neg,mul_neg]
  exact ⟨neg_le_neg hx.2,neg_le_neg hx.1⟩
theorem Fits.sub (hx : Fits a x) (hy : Fits b y) : Fits (Fx.sub a b) (x-y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg
theorem Fits.divN (hx : Fits a x) (q : ℤ) (hq : 0 < q) : Fits (Fx.divN a q) (x/q) := by
  have lo (n : ℤ) : ((n/q:ℤ):ℝ)*q ≤ n := by
    exact_mod_cast Int.ediv_mul_le n hq.ne'
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  simp only [Fits,Fx.divN,Int.cast_neg,← mul_div_assoc,le_div_iff₀ hp,div_le_iff₀ hp]
  refine ⟨(lo _).trans hx.1,?_⟩
  have h := lo (-a.2)
  rw [Int.cast_neg] at h
  linarith [hx.2]

private theorem lowerProd {l u m n x y : ℝ} (hx : l ≤ x ∧ x ≤ u) (hy : m ≤ y ∧ y ≤ n) :
    min (min (l*m) (l*n)) (min (u*m) (u*n)) ≤ x*y := by
  have row (z : ℝ) : min (z*m) (z*n) ≤ z*y := by
    rcases le_total 0 z with h|h
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hy.1 h)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hy.2 h)
  rcases le_total 0 y with h|h
  · exact (min_le_left _ _).trans ((row _).trans (mul_le_mul_of_nonneg_right hx.1 h))
  · exact (min_le_right _ _).trans ((row _).trans (mul_le_mul_of_nonpos_right hx.2 h))

theorem Fits.mul (hx : Fits a x) (hy : Fits b y) : Fits (Fx.mul a b) (x*y) := by
  have h : Fits (prod a b) (unit*(x*y)) := by
    have l := lowerProd hx hy
    have u := lowerProd (show -(a.2:ℝ) ≤ -(unit*x) ∧ -(unit*x) ≤ -(a.1:ℝ) from
      ⟨neg_le_neg hx.2,neg_le_neg hx.1⟩) hy
    have m (i j : ℝ) : min (-i) (-j) = -max i j := by
      rcases le_total i j with h|h
      · rw [min_eq_right (neg_le_neg h),max_eq_right h]
      · rw [min_eq_left (neg_le_neg h),max_eq_left h]
    simp only [neg_mul,m,neg_le_neg_iff] at u
    simp only [Fits,prod,Int.cast_min,Int.cast_max,Int.cast_mul]
    rw [show unit*(unit*(x*y))=unit*x*(unit*y) by ring]
    exact ⟨l,by rw [max_comm]; exact u⟩
  have r := h.divN S (by decide)
  rw [show (S:ℝ)=unit by norm_num [unit,S],mul_div_cancel_left₀ _ pos.ne'] at r
  exact r

theorem Fits.cap (hx : Fits a x) (h : |x| ≤ 1) : Fits (Fx.cap a) x := by
  simp only [Fits,Fx.cap,Int.cast_min,Int.cast_max,Int.cast_neg,max_le_iff,le_min_iff]
  rw [show (S:ℝ)=unit by norm_num [unit,S]]
  exact ⟨⟨by linarith [mul_le_mul_of_nonneg_left (abs_le.mp h).1 pos.le],hx.1⟩,
    mul_le_of_le_one_right pos.le (abs_le.mp h).2,hx.2⟩
end Sphere.M712Bridge.Fx

