import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace Sphere.Proofs.M728Work

/-- Integer grid used by the finite angular boxes, with unit one over two to the fortieth. -/
def grid : Int := 1099511627776

theorem grid_pos : 0 < grid := by norm_num [grid]
theorem cast_grid_pos : 0 < (grid : ℝ) := by exact_mod_cast grid_pos

structure DInterval where
  lo : Int
  hi : Int
  deriving DecidableEq

/-- Both endpoints are included. An inverted interval contains no real number. -/
def Contains (A : DInterval) (x : ℝ) : Prop :=
  (A.lo : ℝ) ≤ (grid : ℝ) * x ∧ (grid : ℝ) * x ≤ (A.hi : ℝ)

namespace DInterval

def down (n d : Int) : Int := n / d

def up (n d : Int) : Int := -down (-n) d

theorem down_mul_le (n : Int) {d : Int} (hd : 0 < d) : down n d * d ≤ n :=
  Int.ediv_mul_le n hd.ne'

theorem le_up_mul (n : Int) {d : Int} (hd : 0 < d) : n ≤ up n d * d := by
  have h := neg_le_neg (down_mul_le (-n) hd)
  simpa only [neg_neg, neg_mul, up] using h

def singleton (n : Int) : DInterval := ⟨n,n⟩

def ofRat (n d : Int) : DInterval := ⟨down (n*grid) d, up (n*grid) d⟩

def add (A B : DInterval) : DInterval := ⟨A.lo+B.lo,A.hi+B.hi⟩

def neg (A : DInterval) : DInterval := ⟨-A.hi,-A.lo⟩

def sub (A B : DInterval) : DInterval := add A (neg B)

def clip (A B : DInterval) : DInterval := ⟨max A.lo B.lo,min A.hi B.hi⟩

def lowCorner (A B : DInterval) : Int :=
  min (min (A.lo * B.lo) (A.lo * B.hi)) (min (A.hi * B.lo) (A.hi * B.hi))

def highCorner (A B : DInterval) : Int :=
  max (max (A.lo * B.lo) (A.lo * B.hi)) (max (A.hi * B.lo) (A.hi * B.hi))

def mul (A B : DInterval) : DInterval :=
  ⟨down (lowCorner A B) grid,up (highCorner A B) grid⟩

theorem contains_singleton (n : Int) : Contains (singleton n) ((n : ℝ)/(grid : ℝ)) := by
  unfold Contains singleton
  have he : (grid : ℝ) * ((n : ℝ)/(grid : ℝ)) = (n : ℝ) := by field_simp [cast_grid_pos.ne']
  rw [he]
  exact ⟨le_rfl,le_rfl⟩

theorem contains_ofRat (n d : Int) (hd : 0 < d) :
    Contains (ofRat n d) ((n : ℝ)/(d : ℝ)) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hl : (down (n*grid) d : ℝ)*(d : ℝ) ≤ (n : ℝ)*(grid : ℝ) := by
    exact_mod_cast down_mul_le (n*grid) hd
  have hu : (n : ℝ)*(grid : ℝ) ≤ (up (n*grid) d : ℝ)*(d : ℝ) := by
    exact_mod_cast le_up_mul (n*grid) hd
  change (down (n*grid) d : ℝ) ≤ (grid : ℝ)*((n : ℝ)/(d : ℝ)) ∧
    (grid : ℝ)*((n : ℝ)/(d : ℝ)) ≤ (up (n*grid) d : ℝ)
  rw [← mul_div_assoc,mul_comm (grid : ℝ)]
  exact ⟨(le_div_iff₀ hd').mpr hl,(div_le_iff₀ hd').mpr hu⟩

theorem contains_add {A B : DInterval} {x y : ℝ} (hx : Contains A x) (hy : Contains B y) :
    Contains (add A B) (x+y) := by
  rcases hx with ⟨ha,hb⟩
  rcases hy with ⟨hc,hd⟩
  simp only [Contains,add,Int.cast_add,mul_add]
  exact ⟨add_le_add ha hc,add_le_add hb hd⟩

theorem contains_neg {A : DInterval} {x : ℝ} (hx : Contains A x) :
    Contains (neg A) (-x) := by
  rcases hx with ⟨ha,hb⟩
  simpa only [Contains,neg,Int.cast_neg,mul_neg] using (And.intro (neg_le_neg hb) (neg_le_neg ha))

theorem contains_sub {A B : DInterval} {x y : ℝ} (hx : Contains A x) (hy : Contains B y) :
    Contains (sub A B) (x-y) := by
  simpa only [sub,sub_eq_add_neg] using contains_add hx (contains_neg hy)

theorem contains_clip {A B : DInterval} {x : ℝ} (hx : Contains A x) (hy : Contains B x) :
    Contains (clip A B) x := by
  rcases hx with ⟨ha,hb⟩
  rcases hy with ⟨hc,hd⟩
  change ((max A.lo B.lo : Int) : ℝ) ≤ (grid : ℝ)*x ∧
    (grid : ℝ)*x ≤ ((min A.hi B.hi : Int) : ℝ)
  exact ⟨by rcases le_total A.lo B.lo with h|h <;> simp [max_eq_right,max_eq_left,h,ha,hc],
    by rcases le_total A.hi B.hi with h|h <;> simp [min_eq_left,min_eq_right,h,hb,hd]⟩

private theorem between_scaled {a b t s L H : ℝ} (ht₀ : a ≤ t) (ht₁ : t ≤ b)
    (ha₀ : L ≤ s*a) (hb₀ : L ≤ s*b) (ha₁ : s*a ≤ H) (hb₁ : s*b ≤ H) :
    L ≤ s*t ∧ s*t ≤ H := by
  by_cases hs : 0 ≤ s
  · exact ⟨ha₀.trans (mul_le_mul_of_nonneg_left ht₀ hs),
      (mul_le_mul_of_nonneg_left ht₁ hs).trans hb₁⟩
  · have hs' : s ≤ 0 := le_of_not_ge hs
    exact ⟨hb₀.trans (mul_le_mul_of_nonpos_left ht₁ hs'),
      (mul_le_mul_of_nonpos_left ht₀ hs').trans ha₁⟩

private theorem corners {A B : DInterval} {x y : ℝ} (hx : Contains A x) (hy : Contains B y) :
    (lowCorner A B : ℝ) ≤ ((grid : ℝ)*x)*((grid : ℝ)*y) ∧
    ((grid : ℝ)*x)*((grid : ℝ)*y) ≤ (highCorner A B : ℝ) := by
  have h₀₀ : lowCorner A B ≤ A.lo*B.lo := (min_le_left _ _).trans (min_le_left _ _)
  have h₀₁ : lowCorner A B ≤ A.lo*B.hi := (min_le_left _ _).trans (min_le_right _ _)
  have h₁₀ : lowCorner A B ≤ A.hi*B.lo := (min_le_right _ _).trans (min_le_left _ _)
  have h₁₁ : lowCorner A B ≤ A.hi*B.hi := (min_le_right _ _).trans (min_le_right _ _)
  have h₀₀' : A.lo*B.lo ≤ highCorner A B := (le_max_left _ _).trans (le_max_left _ _)
  have h₀₁' : A.lo*B.hi ≤ highCorner A B := (le_max_right _ _).trans (le_max_left _ _)
  have h₁₀' : A.hi*B.lo ≤ highCorner A B := (le_max_left _ _).trans (le_max_right _ _)
  have h₁₁' : A.hi*B.hi ≤ highCorner A B := (le_max_right _ _).trans (le_max_right _ _)
  have hL := between_scaled hy.1 hy.2
    (by exact_mod_cast h₀₀ : (lowCorner A B : ℝ) ≤ (A.lo : ℝ)*(B.lo : ℝ))
    (by exact_mod_cast h₀₁ : (lowCorner A B : ℝ) ≤ (A.lo : ℝ)*(B.hi : ℝ))
    (by exact_mod_cast h₀₀' : (A.lo : ℝ)*(B.lo : ℝ) ≤ (highCorner A B : ℝ))
    (by exact_mod_cast h₀₁' : (A.lo : ℝ)*(B.hi : ℝ) ≤ (highCorner A B : ℝ))
  have hH := between_scaled hy.1 hy.2
    (by exact_mod_cast h₁₀ : (lowCorner A B : ℝ) ≤ (A.hi : ℝ)*(B.lo : ℝ))
    (by exact_mod_cast h₁₁ : (lowCorner A B : ℝ) ≤ (A.hi : ℝ)*(B.hi : ℝ))
    (by exact_mod_cast h₁₀' : (A.hi : ℝ)*(B.lo : ℝ) ≤ (highCorner A B : ℝ))
    (by exact_mod_cast h₁₁' : (A.hi : ℝ)*(B.hi : ℝ) ≤ (highCorner A B : ℝ))
  have h := between_scaled (L := (lowCorner A B : ℝ)) (H := (highCorner A B : ℝ)) (s := (grid : ℝ)*y) hx.1 hx.2
    (by rw [mul_comm ((grid : ℝ)*y) (A.lo : ℝ)]; exact hL.1)
    (by rw [mul_comm ((grid : ℝ)*y) (A.hi : ℝ)]; exact hH.1)
    (by rw [mul_comm ((grid : ℝ)*y) (A.lo : ℝ)]; exact hL.2)
    (by rw [mul_comm ((grid : ℝ)*y) (A.hi : ℝ)]; exact hH.2)
  rwa [mul_comm ((grid : ℝ)*y)] at h

theorem contains_mul {A B : DInterval} {x y : ℝ} (hx : Contains A x) (hy : Contains B y) :
    Contains (mul A B) (x*y) := by
  have h := corners hx hy
  have hl : (down (lowCorner A B) grid : ℝ)*(grid : ℝ) ≤ (lowCorner A B : ℝ) := by
    exact_mod_cast down_mul_le (lowCorner A B) grid_pos
  have hh : (highCorner A B : ℝ) ≤ (up (highCorner A B) grid : ℝ)*(grid : ℝ) := by
    exact_mod_cast le_up_mul (highCorner A B) grid_pos
  have he : ((grid : ℝ)*x)*((grid : ℝ)*y) = ((grid : ℝ)*(x*y))*(grid : ℝ) := by ring
  rw [he] at h
  exact ⟨(mul_le_mul_iff_left₀ cast_grid_pos).mp (hl.trans h.1),
    (mul_le_mul_iff_left₀ cast_grid_pos).mp (h.2.trans hh)⟩

end DInterval
end Sphere.Proofs.M728Work
