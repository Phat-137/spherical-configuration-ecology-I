import SphereWork.M715.Prune
namespace Sphere.M715

structure R where
  lo : Int
  hi : Int
deriving Repr, DecidableEq
namespace R
set_option maxHeartbeats 1500000
abbrev S : Int := 68719476736
def Has (a : R) (x : ℝ) := (a.lo : ℝ) ≤ x*68719476736 ∧ x*68719476736 ≤ (a.hi : ℝ)

def up (a b : Int) : Int := -((-a)/b)
def rat (a b : Int) : R := ⟨a*S/b, up (a*S) b⟩
def add (a b : R) : R := ⟨a.lo+b.lo,a.hi+b.hi⟩
def neg (a : R) : R := ⟨-a.hi,-a.lo⟩
def sub (a b : R) := add a (neg b)
def pos (a : R) : R := ⟨max 0 a.lo,max 0 a.hi⟩
def cut (a b : R) : R := ⟨max a.lo b.lo,min a.hi b.hi⟩
def mul (a b : R) : R :=
  let p := a.lo*b.lo
  let q := a.lo*b.hi
  let r := a.hi*b.lo
  let t := a.hi*b.hi
  ⟨min (min p q) (min r t)/S,up (max (max p q) (max r t)) S⟩
def inv (a : R) : R := ⟨S*S/a.hi,up (S*S) a.lo⟩
def div (a b : R) : R := mul a (inv b)
def square (a : R) : R :=
  let m := max 0 (max a.lo (-a.hi))
  let n := max |a.lo| |a.hi|
  ⟨m*m/S,up (n*n) S⟩

private theorem down {a b : Int} (hb : 0 < b) : ((a/b:Int):ℝ)*b ≤ (a:ℝ) := by
  exact_mod_cast Int.ediv_mul_le a (Int.ne_of_gt hb)

private theorem ceil {a b : Int} (hb : 0 < b) : (a:ℝ) ≤ (up a b:ℝ)*b := by
  unfold up
  push_cast
  have h := down (a := -a) hb
  push_cast at h
  linarith

theorem rat_ok {a b : Int} (hb : 0 < b) : Has (rat a b) ((a:ℝ)/b) := by
  have h : 0 < (b:ℝ) := by exact_mod_cast hb
  unfold Has rat
  dsimp only
  rw [div_mul_eq_mul_div,le_div_iff₀ h,div_le_iff₀ h]
  exact ⟨by simpa [S] using down (a:=a*S) hb,by simpa [S] using ceil (a:=a*S) hb⟩

variable {a b : R} {x y : ℝ}
theorem Has.add (h : a.Has x) (g : b.Has y) : (a.add b).Has (x+y) := by
  simp only [Has,R.add,Int.cast_add] at *
  constructor <;> linarith
theorem Has.neg (h : a.Has x) : a.neg.Has (-x) := by
  simp only [Has,R.neg,Int.cast_neg] at *
  constructor <;> linarith
theorem Has.sub (h : a.Has x) (g : b.Has y) : (a.sub b).Has (x-y) := by
  rw [sub_eq_add_neg]; exact h.add g.neg
theorem Has.pos (h : a.Has x) : a.pos.Has (max 0 x) := by
  simp only [Has,R.pos,Int.cast_max,Int.cast_zero] at *
  rw [max_mul_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 68719476736),zero_mul]
  exact ⟨max_le_max le_rfl h.1,max_le_max le_rfl h.2⟩
theorem Has.cut (h : a.Has x) (g : b.Has x) : (a.cut b).Has x := by
  simp only [Has,R.cut,Int.cast_max,Int.cast_min] at *
  exact ⟨max_le h.1 g.1,le_min h.2 g.2⟩
theorem Has.ordered (h : a.Has x) : a.lo ≤ a.hi := by exact_mod_cast h.1.trans h.2

private theorem stripe {l r t v lo hi : ℝ} (hl : l ≤ t) (hr : t ≤ r)
    (a : lo ≤ l*v ∧ l*v ≤ hi) (b : lo ≤ r*v ∧ r*v ≤ hi) : lo ≤ t*v ∧ t*v ≤ hi := by
  rcases le_total 0 v with h|h
  · exact ⟨a.1.trans (mul_le_mul_of_nonneg_right hl h),(mul_le_mul_of_nonneg_right hr h).trans b.2⟩
  · exact ⟨b.1.trans (mul_le_mul_of_nonpos_right hr h),(mul_le_mul_of_nonpos_right hl h).trans a.2⟩

theorem Has.mul (h : a.Has x) (g : b.Has y) : (a.mul b).Has (x*y) := by
  let l := min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi))
  let r := max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))
  have box : (l:ℝ) ≤ (x*68719476736)*(y*68719476736) ∧ (x*68719476736)*(y*68719476736) ≤ (r:ℝ) := by
    apply stripe h.1 h.2
    all_goals
      rw [mul_comm _ (y*68719476736)]
      apply stripe g.1 g.2
      all_goals
        rw [mul_comm]
        simp only [l,r,Int.cast_min,Int.cast_max,Int.cast_mul]
        constructor <;> first | exact (min_le_left _ _).trans (min_le_left _ _) |
          exact (min_le_left _ _).trans (min_le_right _ _) |
          exact (min_le_right _ _).trans (min_le_left _ _) |
          exact (min_le_right _ _).trans (min_le_right _ _) |
          exact (le_max_left _ _).trans (le_max_left _ _) |
          exact (le_max_left _ _).trans (le_max_right _ _) |
          exact (le_max_right _ _).trans (le_max_left _ _) |
          exact (le_max_right _ _).trans (le_max_right _ _)
  have d := down (a:=l) (b:=S) (by decide)
  have u := ceil (a:=r) (b:=S) (by decide)
  change ((l/S:Int):ℝ) ≤ x*y*68719476736 ∧ x*y*68719476736 ≤ (up r S:ℝ)
  norm_num only [S,Int.cast_ofNat] at *
  constructor <;> linarith

theorem Has.square (h : a.Has x) : a.square.Has (x^2) := by
  let m := max 0 (max a.lo (-a.hi))
  let n := max |a.lo| |a.hi|
  have low : (m:ℝ) ≤ |x*68719476736| := by
    simp only [m,Int.cast_max,Int.cast_zero,Int.cast_neg]
    exact max_le (abs_nonneg _) (max_le (h.1.trans (le_abs_self _))
      ((neg_le_neg h.2).trans (neg_le_abs _)))
  have high : |x*68719476736| ≤ (n:ℝ) := by
    simp only [n,Int.cast_max,Int.cast_abs]
    exact abs_le.mpr ⟨(neg_le.mpr ((neg_le_abs _).trans (le_max_left _ _))).trans h.1,
      h.2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  have mp : 0 ≤ (m:ℝ) := by exact_mod_cast (le_max_left (0:Int) (max a.lo (-a.hi)))
  have p := pow_le_pow_left₀ mp low 2
  have q := pow_le_pow_left₀ (abs_nonneg _) high 2
  rw [sq_abs] at p q
  have d := down (a:=m*m) (b:=S) (by decide)
  have u := ceil (a:=n*n) (b:=S) (by decide)
  change ((m*m/S:Int):ℝ) ≤ x^2*68719476736 ∧ x^2*68719476736 ≤ (up (n*n) S:ℝ)
  norm_num only [S,Int.cast_ofNat,Int.cast_mul] at *
  constructor <;> linarith only [p,q,d,u]

theorem Has.inv (h : a.Has x) (hp : 0 < a.lo) : a.inv.Has (1/x) := by
  have lx : 0 < (a.lo:ℝ) := by exact_mod_cast hp
  have px : 0 < x := by linarith only [h.1,lx]
  have d := down (a:=S*S) (hp.trans_le h.ordered)
  have u := ceil (a:=S*S) hp
  have dn : (0:ℝ) ≤ ((S*S/a.hi:Int):ℝ) := by
    exact_mod_cast (Int.ediv_nonneg (show 0 ≤ S*S by decide) (hp.trans_le h.ordered).le)
  have upn : 0 ≤ (up (S*S) a.lo:ℝ) := by
    by_contra! neg
    have y := mul_neg_of_neg_of_pos neg lx
    norm_num [S] at u y
    linarith
  unfold Has R.inv
  dsimp only
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ px,div_le_iff₀ px]
  have l := mul_le_mul_of_nonneg_left h.2 dn
  have r := mul_le_mul_of_nonneg_left h.1 upn
  norm_num only [S,Int.cast_ofNat,Int.cast_mul] at *
  constructor <;> linarith only [l,r,d,u]

theorem Has.div (h : a.Has x) (g : b.Has y) (hp : 0 < b.lo) :
    (a.div b).Has (x/y) := by
  rw [div_eq_mul_one_div]
  exact h.mul (g.inv hp)

def root (x : Int) : Int := (Nat.sqrt (x*S).toNat : Int)
def sqrt (a : R) : R := ⟨root a.lo,root a.hi+1⟩

theorem Has.sqrt (h : a.Has x) (hp : 0 ≤ a.lo) : a.sqrt.Has (Real.sqrt x) := by
  have hx : 0 ≤ x := by
    have : (0:ℝ) ≤ a.lo := by exact_mod_cast hp
    linarith only [this,h.1]
  have t := Real.sq_sqrt hx
  have lo : root a.lo ^ 2 ≤ a.lo*S := by
    have hh : 0 ≤ a.lo*S := mul_nonneg hp (by decide)
    have t := Nat.sqrt_le (a.lo*S).toNat
    unfold root
    rw [sq,← Nat.cast_mul]
    exact (Int.ofNat_le.mpr t).trans (by rw [Int.toNat_of_nonneg hh])
  have hi : a.hi*S < (root a.hi + 1)^2 := by
    have t := Nat.lt_succ_sqrt (a.hi*S).toNat
    unfold root
    rw [sq]
    exact lt_of_le_of_lt (Int.self_le_toNat _) (by exact_mod_cast t)
  have l : (root a.lo:ℝ)^2 ≤ a.lo*68719476736 := by exact_mod_cast lo
  have r : (a.hi:ℝ)*68719476736 < ((root a.hi:ℝ)+1)^2 := by exact_mod_cast hi
  have pp : 0 ≤ (root a.hi:ℝ) := by unfold root; positivity
  simp only [Has,R.sqrt,Int.cast_add,Int.cast_one]
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    linarith only [l,h.1,t]
  · apply le_of_sq_le_sq _ (by positivity)
    linarith only [r,h.2,t]

end R
end Sphere.M715

