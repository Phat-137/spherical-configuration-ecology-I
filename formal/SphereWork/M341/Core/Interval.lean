-- Adapted by inertia42 from rofmulc18k, #875, CC BY-NC 4.0.
-- Source at c252f461427af084ff1fab56f4d4961810c2d68f
-- formal/SphereWork/M342/Canon/Interval.lean
-- Far-domain version with independent modules and declarations. See LICENSE and NOTICE.md.
import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-!
# M341 fixed-point interval kernel (denominator `2^26`)

This file mirrors the signed fixed-point interval arithmetic of
`论文全文/cert/mirror/design/cover.cpp` (`D0 = 1 << 26`) and proves
soundness of every arithmetic operation used by `Lay::check`, `chk`,
`block`, `cmom` and `phase`.

An interval `A : I` stores integer endpoints `A.l`, `A.r`; it denotes the
closed real interval `[A.l / D0, A.r / D0]`.  We use the scaled membership
predicate `Mem A x := A.l ≤ D0 * x ∧ D0 * x ≤ A.r`.

All operations are outward rounded: lower endpoints use integer floor
division and upper endpoints use integer ceiling division.  Division by an
interval is only available under the strict positivity hypothesis
`0 < B.l`; no unproved denominator positivity is built in anywhere.
-/

noncomputable section

namespace Sphere.Work.M341.Far.Interval

/-- Fixed point denominator `2^26`, matching `cover.cpp`. -/
def D0 : ℤ := 67108864

/-- Real version of the fixed-point denominator, as a reducible numeral so
`linarith`/`nlinarith` see it as a literal constant. -/
abbrev D0R : ℝ := 67108864

@[simp] lemma D0_cast : (D0 : ℝ) = D0R := by norm_num [D0, D0R]

lemma cast_mul_D0 (a : ℤ) : ((a * D0 : ℤ) : ℝ) = (a : ℝ) * D0R := by
  rw [Int.cast_mul, D0_cast]

lemma D0_eq_shift : D0 = 1 <<< 26 := by decide
lemma D0_posZ : 0 < D0 := by decide
lemma D0_neZ : D0 ≠ 0 := ne_of_gt D0_posZ
lemma D0_posR : (0 : ℝ) < D0R := by norm_num [D0R]
lemma D0_neR : D0R ≠ 0 := ne_of_gt D0_posR

/-- Integer fixed-point interval; real meaning `[l / D0, r / D0]`. -/
structure I where
  l : ℤ
  r : ℤ
  deriving DecidableEq, Repr, Inhabited

/-- `x` lies in the real interval represented by `A`. -/
def Mem (A : I) (x : ℝ) : Prop :=
  (A.l : ℝ) ≤ D0R * x ∧ D0R * x ≤ (A.r : ℝ)

/-- The real closed interval represented by `A`. -/
def I.realSet (A : I) : Set ℝ :=
  Set.Icc ((A.l : ℝ) / D0R) ((A.r : ℝ) / D0R)

lemma mem_iff_realSet (A : I) (x : ℝ) : Mem A x ↔ x ∈ I.realSet A := by
  unfold Mem I.realSet
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · exact (div_le_iff₀ D0_posR).2 (by linarith)
    · exact (le_div_iff₀ D0_posR).2 (by linarith)
  · rintro ⟨h1, h2⟩
    constructor
    · have := (div_le_iff₀ D0_posR).1 h1
      linarith
    · have := (le_div_iff₀ D0_posR).1 h2
      linarith

/-- Raw endpoints (as in the `I(a,b)` constructor of `cover.cpp`). -/
def raw (a b : ℤ) : I := ⟨a, b⟩

/-- Point interval `I(a)` from `cover.cpp`: represents the integer `a`. -/
def point (a : ℤ) : I := ⟨a * D0, a * D0⟩

/-- Rational point interval `[p/q, p/q]` rounded outward, for `q > 0`. -/
def ratPoint (p q : ℤ) : I := ⟨p * D0 / q, -((-(p * D0)) / q)⟩

lemma point_mem (a : ℤ) : Mem (point a) (a : ℝ) := by
  unfold Mem point
  simp only [Int.cast_mul, D0_cast]
  constructor <;> simp [mul_comm]

/-- Raw point `pt(z)` from `cover.cpp`: represents `z / D0`. -/
def pt (z : ℤ) : I := ⟨z, z⟩

lemma pt_mem {z : ℤ} {x : ℝ} (h : D0R * x = (z : ℝ)) : Mem (pt z) x := by
  unfold Mem pt
  dsimp only
  constructor <;> linarith

lemma pt_mem_iff {z : ℤ} {x : ℝ} : Mem (pt z) x ↔ D0R * x = (z : ℝ) := by
  unfold Mem pt
  dsimp only
  constructor
  · intro ⟨h1, h2⟩; linarith
  · intro h; constructor <;> linarith

/-- The constants `half`, `quarter`, `eighth` of `cover.cpp`. -/
def halfI : I := pt (D0 / 2)
def quarterI : I := pt (D0 / 4)
def eighthI : I := pt (D0 / 8)

lemma halfI_mem : Mem halfI (1 / 2 : ℝ) := by
  apply pt_mem; unfold D0; norm_num

lemma quarterI_mem : Mem quarterI (1 / 4 : ℝ) := by
  apply pt_mem; unfold D0; norm_num

lemma eighthI_mem : Mem eighthI (1 / 8 : ℝ) := by
  apply pt_mem; unfold D0; norm_num

/-- Exact point interval `I(a)` from an integer numerator: represents `a`. -/
lemma point_mem' (a : ℤ) : Mem (point a) (a : ℝ) := point_mem a

/-- Exact floor division (Lean's `Int.ediv` is floor division for positive
divisors). -/
def fdiv (a b : ℤ) : ℤ := a / b

/-- Exact ceiling division for positive divisors. -/
def cdiv (a b : ℤ) : ℤ := - ((-a) / b)

lemma fdiv_mul_le (a : ℤ) {b : ℤ} (hb : 0 < b) :
    ((fdiv a b : ℤ) : ℝ) * (b : ℝ) ≤ (a : ℝ) := by
  unfold fdiv
  exact_mod_cast Int.ediv_mul_le a hb.ne'

lemma le_cdiv_mul (a : ℤ) {b : ℤ} (hb : 0 < b) :
    (a : ℝ) ≤ ((cdiv a b : ℤ) : ℝ) * (b : ℝ) := by
  unfold cdiv
  have h : ((-a) / b) * b ≤ -a := Int.ediv_mul_le (-a) hb.ne'
  have hZ : a ≤ (-((-a) / b)) * b := by linarith
  have hR : (a : ℝ) ≤ (((-((-a) / b)) * b : ℤ) : ℝ) := by exact_mod_cast hZ
  push_cast at hR
  exact hR

lemma ceil_div_eq (a : ℤ) {b : ℤ} (hb : 0 < b) :
    cdiv a b = (a + b - 1) / b := by
  unfold cdiv
  set q := (a + b - 1) / b
  have h1 : (a + b - 1) / b * b ≤ a + b - 1 := Int.ediv_mul_le (a + b - 1) hb.ne'
  have h2 : a + b - 1 < (q + 1) * b := Int.lt_ediv_add_one_mul_self (a + b - 1) hb
  have hqb_le : q * b ≤ a + b - 1 := by nlinarith
  have ha_le : a ≤ q * b := by nlinarith
  have hlt : b * q < a + b := by nlinarith
  have hle1 : -q ≤ (-a) / b := (Int.le_ediv_iff_mul_le hb).2 (by nlinarith)
  have hle2 : (-a) / b ≤ -q := (Int.ediv_le_iff_le_mul hb).2 (by nlinarith)
  have heq : (-a) / b = -q := le_antisymm hle2 hle1
  rw [heq]
  ring

/-- `down(a) = floor(a / D0)`. -/
def down (a : ℤ) : ℤ := a / D0

/-- `up(a) = ceil(a / D0) = -down(-a)`. -/
def up (a : ℤ) : ℤ := - ((-a) / D0)

lemma down_mul_le (a : ℤ) : ((down a : ℤ) : ℝ) * D0R ≤ (a : ℝ) :=
  fdiv_mul_le a D0_posZ

lemma le_up_mul (a : ℤ) : (a : ℝ) ≤ ((up a : ℤ) : ℝ) * D0R :=
  le_cdiv_mul a D0_posZ

/-- Negation is exact. -/
def neg (A : I) : I := ⟨-A.r, -A.l⟩

/-- Addition is exact at the endpoints. -/
def add (A B : I) : I := ⟨A.l + B.l, A.r + B.r⟩

/-- Subtraction is exact at the endpoints. -/
def sub (A B : I) : I := ⟨A.l - B.r, A.r - B.l⟩

/-- Interval multiplication with outward rounding; exact counterpart of
`operator*(I,I)` in `cover.cpp`. -/
def mul (A B : I) : I :=
  let p1 := A.l * B.l
  let p2 := A.l * B.r
  let p3 := A.r * B.l
  let p4 := A.r * B.r
  ⟨down (min (min p1 p2) (min p3 p4)),
   up (max (max p1 p2) (max p3 p4))⟩

/-- `ma` from `cover.cpp`: lower bound on the absolute value of any point
in a nonempty interval (zero when the interval crosses zero). -/
def ma (A : I) : ℤ := max (max A.l (-A.r)) 0

/-- `ab` from `cover.cpp`: upper bound on the absolute value. -/
def ab (A : I) : ℤ := max (-A.l) A.r

/-- Squaring with outward rounding; exact counterpart of `sq(I)` in
`cover.cpp`, using `ma`/`ab`. -/
def sq (A : I) : I :=
  ⟨down (ma A * ma A), up (ab A * ab A)⟩

/-- Least nonnegative integer whose square is at most `n * D0`, i.e.
`floor(sqrt(max 0 n * D0))`.  This is the `isq` of `cover.cpp`; for
negative `n`, `Int.toNat n = 0` reproduces `max 0 n`. -/
def D0N : ℕ := 67108864

lemma D0_eq_nat : D0 = (D0N : ℤ) := rfl

def isq (n : ℤ) : ℤ :=
  if n ≤ 0 then 0 else (Nat.sqrt (n.toNat * D0N) : ℤ)

lemma isq_nonneg (n : ℤ) : 0 ≤ isq n := by
  unfold isq
  split_ifs
  · norm_num
  · exact Nat.cast_nonneg _

lemma isq_sq_le (n : ℤ) (hn : 0 ≤ n) : (isq n : ℤ) ^ 2 ≤ n * D0 := by
  unfold isq
  by_cases h0 : n ≤ 0
  · rw [if_pos h0]
    have hn0 : n = 0 := le_antisymm h0 hn
    rw [hn0]; norm_num
  · rw [if_neg h0]
    have hN := Nat.sqrt_le (n.toNat * D0N)
    have hN2 : Nat.sqrt (n.toNat * D0N) ^ 2 ≤ n.toNat * D0N := by
      simpa [pow_two] using hN
    have hcast : (((Nat.sqrt (n.toNat * D0N) : ℕ) : ℤ) ^ 2) ≤
        ((n.toNat * D0N : ℕ) : ℤ) := by exact_mod_cast hN2
    have hto : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn
    have hD : ((D0N : ℕ) : ℤ) = D0 := rfl
    push_cast at hcast
    rw [hto, hD] at hcast
    exact hcast

lemma isq_lt_succ_sq (n : ℤ) (hn : 0 ≤ n) : n * D0 < (isq n + 1) ^ 2 := by
  unfold isq
  by_cases h0 : n ≤ 0
  · rw [if_pos h0]
    have hn0 : n = 0 := le_antisymm h0 hn
    rw [hn0]; norm_num
  · rw [if_neg h0]
    have hN := Nat.lt_succ_sqrt (n.toNat * D0N)
    have hN2 : n.toNat * D0N < (Nat.sqrt (n.toNat * D0N) + 1) ^ 2 := by
      simpa [pow_two, Nat.succ_eq_add_one] using hN
    have hcast : ((n.toNat * D0N : ℕ) : ℤ) <
        (((Nat.sqrt (n.toNat * D0N) : ℕ) : ℤ) + 1) ^ 2 := by
      exact_mod_cast hN2
    have hto : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn
    have hD : ((D0N : ℕ) : ℤ) = D0 := rfl
    push_cast at hcast
    rw [hto, hD] at hcast
    exact hcast

/-- Interval square root with outward rounding; exact counterpart of
`rt(I)` in `cover.cpp`. -/
def rt (A : I) : I :=
  let b := isq A.r
  ⟨isq A.l, if b * b < A.r * D0 then b + 1 else b⟩

/-- Interval reciprocal: requires the caller to prove `0 < B.l`
(strictly positive lower endpoint). -/
def recip (B : I) : I :=
  ⟨(D0 * D0) / B.r, (D0 * D0 + B.l - 1) / B.l⟩

/-- Interval division.  The caller must supply `0 < B.l`; the Lemma
`div_mem` takes this as an explicit argument. -/
def div (A B : I) : I := mul A (recip B)

/-- Exact intersection: returns `none` when the two closed intervals are
disjoint. -/
def cutOpt (A B : I) : Option I :=
  let l := max A.l B.l
  let r := min A.r B.r
  if l ≤ r then some ⟨l, r⟩ else none

/-- `restrictTo(a,b)` from `cover.cpp`: intersection with raw `I(a,b)`. -/
def restrictTo (A : I) (a b : ℤ) : Option I :=
  if a ≤ b then cutOpt A ⟨a, b⟩ else none

/-- The predicate `zero()` of `cover.cpp`: interval contains zero. -/
def containsZero (A : I) : Bool := decide (A.l ≤ 0) && decide (0 ≤ A.r)

/-- Interval width in fixed-point units. -/
def wid (A : I) : ℤ := A.r - A.l

/-- Midpoint numerator `q.l + (q.r - q.l) / 2` from `cover.cpp`. -/
def midZ (A : I) : ℤ := A.l + (A.r - A.l) / 2

/-- Split a closed interval at `m`; both children are closed and overlap
at `m`. -/
def splitAt (A : I) (m : ℤ) : I × I := (⟨A.l, m⟩, ⟨m, A.r⟩)

/-! ### Soundness of exact operations -/

lemma neg_mem {A : I} {x : ℝ} (hx : Mem A x) : Mem (neg A) (-x) := by
  unfold Mem neg at *
  dsimp only
  constructor <;> push_cast <;> linarith [hx.1, hx.2]

lemma add_mem {A B : I} {x y : ℝ} (hx : Mem A x) (hy : Mem B y) :
    Mem (add A B) (x + y) := by
  unfold Mem add at *
  dsimp only
  constructor <;> push_cast <;> linarith [hx.1, hx.2, hy.1, hy.2]

lemma sub_mem {A B : I} {x y : ℝ} (hx : Mem A x) (hy : Mem B y) :
    Mem (sub A B) (x - y) := by
  unfold Mem sub at *
  dsimp only
  constructor <;> push_cast <;> linarith [hx.1, hx.2, hy.1, hy.2]

lemma mem_of_le {A B : I} {x : ℝ} (hBA : B.l ≤ A.l) (hAB : A.r ≤ B.r)
    (hx : Mem A x) : Mem B x := by
  unfold Mem at *
  constructor
  · have : (B.l : ℝ) ≤ (A.l : ℝ) := by exact_mod_cast hBA
    linarith [hx.1]
  · have : (A.r : ℝ) ≤ (B.r : ℝ) := by exact_mod_cast hAB
    linarith [hx.2]

/-! ### Multiplication -/

private lemma prod_bounds {al ah bl bh u v : ℝ} (hu1 : al ≤ u) (hu2 : u ≤ ah)
    (hv1 : bl ≤ v) (hv2 : v ≤ bh) :
    min (min (al * bl) (al * bh)) (min (ah * bl) (ah * bh)) ≤ u * v ∧
    u * v ≤ max (max (al * bl) (al * bh)) (max (ah * bl) (ah * bh)) := by
  by_cases hv : 0 ≤ v
  · have h1 : al * v ≤ u * v := mul_le_mul_of_nonneg_right hu1 hv
    have h2 : u * v ≤ ah * v := mul_le_mul_of_nonneg_right hu2 hv
    constructor
    · by_cases ha : 0 ≤ al
      · exact le_trans (min_le_of_left_le (min_le_left _ _))
          (le_trans (mul_le_mul_of_nonneg_left hv1 ha) h1)
      · push Not at ha
        exact le_trans (min_le_of_left_le (min_le_right _ _))
          (le_trans (mul_le_mul_of_nonpos_left hv2 (le_of_lt ha)) h1)
    · by_cases ha : 0 ≤ ah
      · exact le_trans h2 (le_trans (mul_le_mul_of_nonneg_left hv2 ha)
          (le_max_of_le_right (le_max_right _ _)))
      · push Not at ha
        exact le_trans h2 (le_trans (mul_le_mul_of_nonpos_left hv1 (le_of_lt ha))
          (le_max_of_le_right (le_max_left _ _)))
  · push Not at hv
    have hv' := le_of_lt hv
    have h1 : ah * v ≤ u * v := mul_le_mul_of_nonpos_right hu2 hv'
    have h2 : u * v ≤ al * v := mul_le_mul_of_nonpos_right hu1 hv'
    constructor
    · by_cases ha : 0 ≤ ah
      · exact le_trans (min_le_of_right_le (min_le_left _ _))
          (le_trans (mul_le_mul_of_nonneg_left hv1 ha) h1)
      · push Not at ha
        exact le_trans (min_le_of_right_le (min_le_right _ _))
          (le_trans (mul_le_mul_of_nonpos_left hv2 (le_of_lt ha)) h1)
    · by_cases ha : 0 ≤ al
      · exact le_trans h2 (le_trans (mul_le_mul_of_nonneg_left hv2 ha)
          (le_max_of_le_left (le_max_right _ _)))
      · push Not at ha
        exact le_trans h2 (le_trans (mul_le_mul_of_nonpos_left hv1 (le_of_lt ha))
          (le_max_of_le_left (le_max_left _ _)))

lemma mul_mem {A B : I} {x y : ℝ} (hx : Mem A x) (hy : Mem B y) :
    Mem (mul A B) (x * y) := by
  have hs := D0_posR
  have hpb := prod_bounds (al := (A.l : ℝ)) (ah := (A.r : ℝ))
    (bl := (B.l : ℝ)) (bh := (B.r : ℝ)) (u := D0R * x) (v := D0R * y)
    hx.1 hx.2 hy.1 hy.2
  have hcast_lo : ((min (min (A.l * B.l) (A.l * B.r)) (min (A.r * B.l) (A.r * B.r)) : ℤ) : ℝ)
      ≤ (D0R * x) * (D0R * y) := by
    push_cast
    exact hpb.1
  have hcast_hi : (D0R * x) * (D0R * y) ≤
      ((max (max (A.l * B.l) (A.l * B.r)) (max (A.r * B.l) (A.r * B.r)) : ℤ) : ℝ) := by
    push_cast
    exact hpb.2
  have hd := down_mul_le (min (min (A.l * B.l) (A.l * B.r)) (min (A.r * B.l) (A.r * B.r)))
  have hu := le_up_mul (max (max (A.l * B.l) (A.l * B.r)) (max (A.r * B.l) (A.r * B.r)))
  unfold Mem mul
  dsimp only
  constructor
  · have h1 : ((down (min (min (A.l * B.l) (A.l * B.r)) (min (A.r * B.l) (A.r * B.r))) : ℤ) : ℝ)
        * D0R ≤ D0R * (D0R * (x * y)) := by
      calc ((down (min (min (A.l * B.l) (A.l * B.r)) (min (A.r * B.l) (A.r * B.r))) : ℤ) : ℝ)
            * D0R
          ≤ ((min (min (A.l * B.l) (A.l * B.r)) (min (A.r * B.l) (A.r * B.r)) : ℤ) : ℝ) := hd
        _ ≤ (D0R * x) * (D0R * y) := hcast_lo
        _ = D0R * (D0R * (x * y)) := by ring
    have h2 : D0R *
        ((down (min (min (A.l * B.l) (A.l * B.r)) (min (A.r * B.l) (A.r * B.r))) : ℤ) : ℝ)
        ≤ D0R * (D0R * (x * y)) := by nlinarith [h1]
    exact le_of_mul_le_mul_left h2 hs
  · have h1 : D0R * (D0R * (x * y)) ≤
        ((up (max (max (A.l * B.l) (A.l * B.r)) (max (A.r * B.l) (A.r * B.r))) : ℤ) : ℝ)
          * D0R := by
      calc D0R * (D0R * (x * y))
          = (D0R * x) * (D0R * y) := by ring
        _ ≤ ((max (max (A.l * B.l) (A.l * B.r)) (max (A.r * B.l) (A.r * B.r)) : ℤ) : ℝ) := hcast_hi
        _ ≤ ((up (max (max (A.l * B.l) (A.l * B.r)) (max (A.r * B.l) (A.r * B.r))) : ℤ) : ℝ)
              * D0R := hu
    have h2 : (D0R * (x * y)) * D0R ≤
        ((up (max (max (A.l * B.l) (A.l * B.r)) (max (A.r * B.l) (A.r * B.r))) : ℤ) : ℝ)
          * D0R := by nlinarith [h1]
    exact le_of_mul_le_mul_right h2 hs

/-! ### Squaring -/

lemma ma_nonneg (A : I) : 0 ≤ ma A := le_max_right _ _

lemma ab_nonneg {A : I} (hA : A.l ≤ A.r) : 0 ≤ ab A := by
  unfold ab
  by_cases h : 0 ≤ A.l
  · exact le_trans h (le_trans hA (le_max_right (-A.l) A.r))
  · have : 0 ≤ -A.l := by omega
    exact le_trans this (le_max_left _ _)

lemma ma_le_abs {A : I} {x : ℝ} (hx : Mem A x) :
    (ma A : ℝ) ≤ |D0R * x| := by
  unfold ma
  have hcast : ((max (max A.l (-A.r)) 0 : ℤ) : ℝ) =
      max (max (A.l : ℝ) ((-(A.r) : ℤ) : ℝ)) 0 := by push_cast; ring
  rw [hcast]
  by_cases hz : 0 ≤ D0R * x
  · rw [abs_of_nonneg hz]
    refine max_le (max_le ?_ ?_) ?_
    · exact hx.1
    · push_cast
      linarith [hx.2, hz]
    · exact hz
  · push Not at hz
    rw [abs_of_neg hz]
    refine max_le (max_le ?_ ?_) ?_
    · linarith [hx.1]
    · push_cast
      linarith [hx.2]
    · linarith

lemma abs_le_ab {A : I} {x : ℝ} (hx : Mem A x) :
    |D0R * x| ≤ (ab A : ℝ) := by
  unfold ab
  have hcast : ((max (-A.l) A.r : ℤ) : ℝ) = max ((-(A.l) : ℤ) : ℝ) (A.r : ℝ) := by
    push_cast; ring
  rw [hcast]
  by_cases hz : 0 ≤ D0R * x
  · rw [abs_of_nonneg hz]
    exact le_max_of_le_right hx.2
  · push Not at hz
    rw [abs_of_neg hz]
    push_cast
    exact le_max_of_le_left (by linarith [hx.1])

lemma sq_mem {A : I} {x : ℝ} (hx : Mem A x) : Mem (sq A) (x * x) := by
  have hs := D0_posR
  have hma := ma_le_abs hx
  have hab := abs_le_ab hx
  have hma0 : (0 : ℝ) ≤ (ma A : ℝ) := by exact_mod_cast ma_nonneg A
  have hA : A.l ≤ A.r := by
    have := hx.1; have := hx.2
    exact_mod_cast (by linarith : (A.l : ℝ) ≤ (A.r : ℝ))
  have hab0 : (0 : ℝ) ≤ (ab A : ℝ) := by exact_mod_cast ab_nonneg hA
  have hlow : (((ma A : ℤ) : ℝ)) ^ 2 ≤ (D0R * x) ^ 2 := by
    have h := pow_le_pow_left₀ hma0 hma 2
    rwa [sq_abs (D0R * x)] at h
  have hupp : (D0R * x) ^ 2 ≤ (((ab A : ℤ) : ℝ)) ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg (D0R * x)) hab 2
    rwa [sq_abs (D0R * x)] at h
  have hd := down_mul_le (ma A * ma A)
  have hu := le_up_mul (ab A * ab A)
  have hdR : (((down (ma A * ma A) : ℤ) : ℝ)) * D0R ≤
      (((ma A : ℤ) : ℝ)) ^ 2 := by
    have := hd
    push_cast at this ⊢
    nlinarith
  have huR : (((ab A : ℤ) : ℝ)) ^ 2 ≤
      (((up (ab A * ab A) : ℤ) : ℝ)) * D0R := by
    have := hu
    push_cast at this ⊢
    nlinarith
  unfold Mem sq
  dsimp only
  constructor
  · have h1 : (((down (ma A * ma A) : ℤ) : ℝ)) * D0R ≤
        D0R * (D0R * (x * x)) := by
      calc (((down (ma A * ma A) : ℤ) : ℝ)) * D0R
          ≤ (((ma A : ℤ) : ℝ)) ^ 2 := hdR
        _ ≤ (D0R * x) ^ 2 := hlow
        _ = D0R * (D0R * (x * x)) := by ring
    have h2 : D0R * (((down (ma A * ma A) : ℤ) : ℝ)) ≤
        D0R * (D0R * (x * x)) := by nlinarith [h1]
    exact le_of_mul_le_mul_left h2 hs
  · have h1 : D0R * (D0R * (x * x)) ≤
        (((up (ab A * ab A) : ℤ) : ℝ)) * D0R := by
      calc D0R * (D0R * (x * x))
          = (D0R * x) ^ 2 := by ring
        _ ≤ (((ab A : ℤ) : ℝ)) ^ 2 := hupp
        _ ≤ (((up (ab A * ab A) : ℤ) : ℝ)) * D0R := huR
    have h2 : (D0R * (x * x)) * D0R ≤
        (((up (ab A * ab A) : ℤ) : ℝ)) * D0R := by
      nlinarith [h1]
    exact le_of_mul_le_mul_right h2 hs

/-! ### Square root -/

lemma rt_mem {A : I} {x : ℝ} (hx : Mem A x) (hx0 : 0 ≤ x) :
    Mem (rt A) (Real.sqrt x) := by
  have hs := D0_posR
  have hAr0 : 0 ≤ A.r := by
    have hxpos : 0 ≤ D0R * x := mul_nonneg hs.le hx0
    have := hx.2
    exact_mod_cast (by linarith : (0 : ℝ) ≤ (A.r : ℝ))
  have hsqrt0 : 0 ≤ D0R * Real.sqrt x := mul_nonneg hs.le (Real.sqrt_nonneg x)
  unfold Mem rt
  dsimp only
  constructor
  · by_cases hAl : A.l ≤ 0
    · have : isq A.l = 0 := by
        unfold isq
        have hto : A.l.toNat = 0 := Int.toNat_eq_zero.mpr hAl
        simp [hto]
      simp [this, hsqrt0]
    · push Not at hAl
      have hlow := isq_sq_le A.l hAl.le
      have hlowR : (((isq A.l : ℤ) : ℝ)) ^ 2 ≤ (A.l : ℝ) * D0R := by
        have h := (Int.cast_le (R := ℝ)).2 hlow
        simpa [Int.cast_pow, cast_mul_D0] using h
      have h1 : (((isq A.l : ℤ) : ℝ)) ^ 2 ≤ (D0R * Real.sqrt x) ^ 2 := by
        calc (((isq A.l : ℤ) : ℝ)) ^ 2
            ≤ (A.l : ℝ) * D0R := hlowR
          _ ≤ (D0R * x) * D0R := mul_le_mul_of_nonneg_right hx.1 hs.le
          _ = (D0R * Real.sqrt x) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt hx0]; ring
      exact le_of_sq_le_sq h1 hsqrt0
  · set b : ℤ := isq A.r
    have hb0 : (0 : ℝ) ≤ (b : ℤ) := by exact_mod_cast isq_nonneg A.r
    have hb_sq_hi : (A.r : ℝ) * D0R ≤
        ((if b * b < A.r * D0 then b + 1 else b : ℤ) : ℝ) ^ 2 := by
      have hb_le := isq_sq_le A.r hAr0
      have hb_lt := isq_lt_succ_sq A.r hAr0
      by_cases hlt : b * b < A.r * D0
      · rw [if_pos hlt]
        have hlt2 : (A.r : ℝ) * D0R < ((b + 1 : ℤ) : ℝ) ^ 2 := by
          have hlt3 : (A.r : ℝ) * D0R < (((isq A.r + 1 : ℤ) : ℝ)) ^ 2 := by
            have h := (Int.cast_lt (R := ℝ)).2 hb_lt
            simpa [Int.cast_pow, cast_mul_D0] using h
          simpa [b] using hlt3
        exact le_of_lt hlt2
      · rw [if_neg hlt]
        have hgeZ : A.r * D0 ≤ b * b := by omega
        have hge : (A.r : ℝ) * D0R ≤ ((b : ℤ) : ℝ) ^ 2 := by
          have hge1 : ((A.r * D0 : ℤ) : ℝ) ≤ ((b * b : ℤ) : ℝ) := by
            exact (Int.cast_le (R := ℝ)).2 hgeZ
          rw [cast_mul_D0] at hge1
          simpa [pow_two] using hge1
        exact hge
    have h2 : (D0R * Real.sqrt x) ^ 2 ≤
        ((if b * b < A.r * D0 then b + 1 else b : ℤ) : ℝ) ^ 2 := by
      calc (D0R * Real.sqrt x) ^ 2
          = (D0R * x) * D0R := by rw [mul_pow, Real.sq_sqrt hx0]; ring
        _ ≤ (A.r : ℝ) * D0R := mul_le_mul_of_nonneg_right hx.2 hs.le
        _ ≤ _ := hb_sq_hi
    have hnonneg2 : (0 : ℝ) ≤ ((if b * b < A.r * D0 then b + 1 else b : ℤ) : ℝ) := by
      by_cases hlt : b * b < A.r * D0
      · rw [if_pos hlt]
        push_cast
        linarith
      · rw [if_neg hlt]
        exact hb0
    exact le_of_sq_le_sq h2 hnonneg2

/-! ### Reciprocal and division -/

lemma recip_low_mul {B : I} (hBr : 0 < B.r) :
    ((((D0 * D0) / B.r : ℤ) : ℝ)) * (B.r : ℝ) ≤ D0R * D0R := by
  have h := fdiv_mul_le (D0 * D0) hBr
  simpa [fdiv] using h

lemma recip_high_mul {B : I} (hB : 0 < B.l) :
    D0R * D0R ≤
      ((((D0 * D0 + B.l - 1) / B.l : ℤ) : ℝ)) * (B.l : ℝ) := by
  have h := le_cdiv_mul (D0 * D0) hB
  rw [ceil_div_eq (D0 * D0) hB] at h
  simpa using h

lemma recip_mem {B : I} {y : ℝ} (hy : Mem B y) (hB : 0 < B.l) :
    Mem (recip B) y⁻¹ := by
  have hs := D0_posR
  have hBlR : (0 : ℝ) < (B.l : ℝ) := by exact_mod_cast hB
  have hBle : B.l ≤ B.r := by
    have := hy.1; have := hy.2
    exact_mod_cast (by linarith : (B.l : ℝ) ≤ (B.r : ℝ))
  have hBr : 0 < B.r := lt_of_lt_of_le hB hBle
  have hypos : 0 < y := by
    have hw : (0 : ℝ) < D0R * y := lt_of_lt_of_le hBlR hy.1
    exact pos_of_mul_pos_right hw hs.le
  unfold Mem recip
  dsimp only
  constructor
  · -- lower endpoint `(D0*D0) / B.r`
    set a : ℤ := (D0 * D0) / B.r
    have ha0 : (0 : ℝ) ≤ (a : ℝ) := by
      have h0 : 0 ≤ a := Int.ediv_nonneg (mul_nonneg D0_posZ.le D0_posZ.le) hBr.le
      exact_mod_cast h0
    have hmul : (a : ℝ) * (D0R * y) ≤ (a : ℝ) * (B.r : ℝ) :=
      mul_le_mul_of_nonneg_left hy.2 ha0
    have h3 : (a : ℝ) * (D0R * y) ≤ D0R * D0R :=
      le_trans hmul (recip_low_mul hBr)
    have h4 : ((a : ℝ) * y) * D0R ≤ D0R * D0R := by
      calc ((a : ℝ) * y) * D0R = (a : ℝ) * (D0R * y) := by ring
        _ ≤ D0R * D0R := h3
    have h2 : (a : ℝ) * y ≤ D0R := le_of_mul_le_mul_right h4 hs
    rw [← div_eq_mul_inv, le_div_iff₀ hypos]
    exact h2
  · -- upper endpoint `(D0*D0 + B.l - 1) / B.l`
    set b : ℤ := (D0 * D0 + B.l - 1) / B.l
    have hb_mul : D0R * D0R ≤ (b : ℝ) * (B.l : ℝ) :=
      recip_high_mul hB
    have hb0 : (0 : ℝ) ≤ (b : ℝ) := by
      nlinarith [hb_mul, hBlR, D0_posR]
    have h1 : D0R * D0R ≤ (b : ℝ) * (D0R * y) := by
      calc D0R * D0R
          ≤ (b : ℝ) * (B.l : ℝ) := hb_mul
        _ ≤ (b : ℝ) * (D0R * y) := mul_le_mul_of_nonneg_left hy.1 hb0
    have h2 : D0R ≤ (b : ℝ) * y := by
      have h4 : D0R * D0R ≤ ((b : ℝ) * y) * D0R := by
        calc D0R * D0R ≤ (b : ℝ) * (D0R * y) := h1
          _ = ((b : ℝ) * y) * D0R := by ring
      exact le_of_mul_le_mul_right h4 hs
    rw [← div_eq_mul_inv, div_le_iff₀ hypos]
    exact h2

/-- The main division soundness lemma.  Strict positivity of the denominator
lower endpoint is an explicit hypothesis, as required by the task card. -/
lemma div_mem {A B : I} {x y : ℝ} (hx : Mem A x) (hy : Mem B y)
    (hB : 0 < B.l) : Mem (div A B) (x / y) := by
  rw [div_eq_mul_inv]
  exact mul_mem hx (recip_mem hy hB)

/-! ### Intersection, restriction, zero test -/

lemma cutOpt_sound {A B C : I} (hc : cutOpt A B = some C)
    {x : ℝ} (hx : Mem A x) (hy : Mem B x) : Mem C x := by
  unfold cutOpt at hc
  dsimp only at hc
  split_ifs at hc with hle
  · simp at hc
    subst hc
    unfold Mem
    constructor
    · have hmax : ((max A.l B.l : ℤ) : ℝ) = max (A.l : ℝ) (B.l : ℝ) := by push_cast; ring
      rw [hmax]
      exact max_le hx.1 hy.1
    · have hmin : ((min A.r B.r : ℤ) : ℝ) = min (A.r : ℝ) (B.r : ℝ) := by push_cast; ring
      rw [hmin]
      exact le_min hx.2 hy.2

/-- If both intervals contain `x`, the intersection succeeds. -/
lemma cutOpt_isSome {A B : I} {x : ℝ} (hx : Mem A x) (hy : Mem B x) :
    ∃ C, cutOpt A B = some C := by
  have hmaxR : ((max A.l B.l : ℤ) : ℝ) ≤ D0R * x := by
    have hmax : ((max A.l B.l : ℤ) : ℝ) = max (A.l : ℝ) (B.l : ℝ) := by push_cast; ring
    rw [hmax]
    exact max_le hx.1 hy.1
  have hminR : D0R * x ≤ ((min A.r B.r : ℤ) : ℝ) := by
    have hmin : ((min A.r B.r : ℤ) : ℝ) = min (A.r : ℝ) (B.r : ℝ) := by push_cast; ring
    rw [hmin]
    exact le_min hx.2 hy.2
  have hmle : max A.l B.l ≤ min A.r B.r := by
    have : ((max A.l B.l : ℤ) : ℝ) ≤ ((min A.r B.r : ℤ) : ℝ) := le_trans hmaxR hminR
    exact_mod_cast this
  refine ⟨⟨max A.l B.l, min A.r B.r⟩, ?_⟩
  unfold cutOpt
  dsimp only
  rw [if_pos hmle]

lemma cutOpt_fail {A B : I} (hc : cutOpt A B = none) : ¬ ∃ x, Mem A x ∧ Mem B x := by
  rintro ⟨x, hx, hy⟩
  obtain ⟨C, hC⟩ := cutOpt_isSome hx hy
  rw [hc] at hC
  cases hC

lemma restrictTo_sound {A : I} {a b : ℤ} {C : I}
    (hc : restrictTo A a b = some C) {x : ℝ} (hx : Mem A x)
    (ha : (a : ℝ) ≤ D0R * x) (hb : D0R * x ≤ (b : ℝ)) :
    Mem C x := by
  unfold restrictTo at hc
  split_ifs at hc with hle
  exact cutOpt_sound hc hx ⟨ha, hb⟩

lemma restrictTo_isSome {A : I} {a b : ℤ} {x : ℝ} (hx : Mem A x)
    (ha : (a : ℝ) ≤ D0R * x) (hb : D0R * x ≤ (b : ℝ)) :
    ∃ C, restrictTo A a b = some C := by
  have hle : a ≤ b := by
    have : (a : ℝ) ≤ (b : ℝ) := le_trans ha hb
    exact_mod_cast this
  unfold restrictTo
  rw [if_pos hle]
  exact cutOpt_isSome hx ⟨ha, hb⟩

/-- If zero belongs to the represented interval, `zero()` accepts. -/
lemma zero_mem_containsZero {A : I} (h : Mem A 0) : containsZero A = true := by
  unfold containsZero
  have h1 : A.l ≤ 0 := by
    have : (A.l : ℝ) ≤ 0 := by simpa using h.1
    exact_mod_cast this
  have h2 : 0 ≤ A.r := by
    have : (0 : ℝ) ≤ (A.r : ℝ) := by simpa using h.2
    exact_mod_cast this
  simp [h1, h2]

/-- Contrapositive: rejection of zero means zero is not in the interval. -/
lemma not_mem_zero_of_containsZero_false {A : I} (h : containsZero A = false) :
    ¬ Mem A 0 := by
  intro hm
  have := zero_mem_containsZero hm
  rw [h] at this
  simp at this

/-! ### Splitting and midpoint -/

lemma mem_splitAt {A : I} {m : ℤ} {x : ℝ} (hx : Mem A x) :
    Mem (splitAt A m).1 x ∨ Mem (splitAt A m).2 x := by
  unfold Mem splitAt at *
  dsimp only
  by_cases h : D0R * x ≤ (m : ℝ)
  · exact Or.inl ⟨hx.1, h⟩
  · push Not at h
    exact Or.inr ⟨le_of_lt h, hx.2⟩

lemma splitAt_covers {A : I} {m : ℤ} {x : ℝ} (hx : Mem A x) :
    x ∈ I.realSet (splitAt A m).1 ∨ x ∈ I.realSet (splitAt A m).2 := by
  rw [← mem_iff_realSet, ← mem_iff_realSet]
  exact mem_splitAt hx

lemma midZ_lt_right {A : I} (h : 2 ≤ A.r - A.l) :
    A.l < midZ A ∧ midZ A < A.r := by
  unfold midZ
  have hw : 0 < A.r - A.l := by omega
  have hge1 : 1 ≤ (A.r - A.l) / 2 := by
    rw [Int.le_ediv_iff_mul_le (by decide : (0 : ℤ) < 2)]
    omega
  have hltw : (A.r - A.l) / 2 < A.r - A.l := by
    have hle : (A.r - A.l) / 2 ≤ A.r - A.l - 1 := by
      rw [Int.ediv_le_iff_le_mul (by decide : (0 : ℤ) < 2)]
      omega
    omega
  constructor <;> omega

lemma splitAt_wid_lt {A : I} {m : ℤ} (h1 : A.l < m) (h2 : m < A.r) :
    wid (splitAt A m).1 < wid A ∧ wid (splitAt A m).2 < wid A := by
  unfold splitAt wid
  dsimp only
  constructor <;> omega


/-! ### Strengthened square-root membership (including negative inputs) -/

lemma rt_mem_any {A : I} {x : ℝ} (hx : Mem A x) :
    Mem (rt A) (Real.sqrt x) := by
  by_cases hx0 : 0 ≤ x
  · exact rt_mem hx hx0
  · push Not at hx0
    have hxle : x ≤ 0 := le_of_lt hx0
    have hsqrt : Real.sqrt x = 0 := Real.sqrt_eq_zero_of_nonpos hxle
    rw [hsqrt]
    have hs := D0_posR
    have hAl_nonpos : A.l ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have hAlR : (0 : ℝ) < (A.l : ℝ) := by exact_mod_cast hpos
      have hxR : D0R * x < 0 := mul_neg_of_pos_of_neg hs hx0
      linarith [hx.1]
    have hlow : isq A.l = 0 := by
      unfold isq
      have hto : A.l.toNat = 0 := Int.toNat_eq_zero.mpr hAl_nonpos
      simp [hto]
    have hup0 : (0 : ℝ) ≤ ((if isq A.r * isq A.r < A.r * D0 then isq A.r + 1 else isq A.r : ℤ) : ℝ) := by
      by_cases hlt : isq A.r * isq A.r < A.r * D0
      · rw [if_pos hlt]; push_cast; have := isq_nonneg A.r; exact_mod_cast (by omega : (0:ℤ) ≤ isq A.r + 1)
      · rw [if_neg hlt]; exact_mod_cast isq_nonneg A.r
    unfold Mem rt
    dsimp only
    rw [hlow]
    constructor
    · simp
    · simpa using hup0

/-! ### Endpoint helpers for rule instantiation -/

lemma mem_lower {A : I} {x : ℝ} (hx : Mem A x) : (A.l : ℝ) ≤ D0R * x := hx.1
lemma mem_upper {A : I} {x : ℝ} (hx : Mem A x) : D0R * x ≤ (A.r : ℝ) := hx.2

lemma mem_of_int_lower {A : I} {k : ℤ} {x : ℝ} (hk : k ≤ A.l) (hx : Mem A x) :
    (k : ℝ) ≤ D0R * x := by
  have : (k : ℝ) ≤ (A.l : ℝ) := by exact_mod_cast hk
  linarith [hx.1]

lemma mem_of_int_upper {A : I} {k : ℤ} {x : ℝ} (hk : A.r ≤ k) (hx : Mem A x) :
    D0R * x ≤ (k : ℝ) := by
  have : (A.r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  linarith [hx.2]

/-- Interval containment: widening the endpoints preserves membership. -/
lemma mem_of_contains {A B : I} {x : ℝ} (hBA : B.l ≤ A.l) (hAB : A.r ≤ B.r)
    (hx : Mem A x) : Mem B x := mem_of_le hBA hAB hx

/-- If a closed real interval `[a/D0,b/D0]` contains a real point `x` already known
in `A` and the integer bounds hold, then `cutOpt` preserves it. -/
lemma cutOpt_mem {A : I} {a b : ℤ} {x : ℝ} (hx : Mem A x)
    (ha : (a : ℝ) ≤ D0R * x) (hb : D0R * x ≤ (b : ℝ)) :
    ∃ C, cutOpt A ⟨a, b⟩ = some C ∧ Mem C x := by
  have hB : Mem (⟨a, b⟩ : I) x := ⟨ha, hb⟩
  obtain ⟨C, hC⟩ := cutOpt_isSome (A := A) (B := ⟨a, b⟩) hx hB
  exact ⟨C, hC, cutOpt_sound hC hx hB⟩

/-- A failed restriction is impossible if the real point satisfies the bounds. -/
lemma restrictTo_ne_none {A : I} {a b : ℤ} {x : ℝ} (hx : Mem A x)
    (ha : (a : ℝ) ≤ D0R * x) (hb : D0R * x ≤ (b : ℝ)) :
    restrictTo A a b ≠ none := by
  obtain ⟨C, hC⟩ := restrictTo_isSome hx ha hb
  rw [hC]
  simp

/-! ### Compatibility aliases (matching `cover.cpp` / `Cert` naming) -/

namespace I

def cut (A B : I) : Option I := cutOpt A B
def restrictTo (A : I) (a b : ℤ) : Option I := Interval.restrictTo A a b
def wid (A : I) : ℤ := Interval.wid A
def zero (A : I) : Bool := containsZero A
def ab (A : I) : ℤ := Interval.ab A
def ma (A : I) : ℤ := Interval.ma A

end I

def cI (z : ℤ) : I := point z
def ipt (z : ℤ) : I := pt z
def ineg (A : I) : I := neg A
def iadd (A B : I) : I := add A B
def isub (A B : I) : I := sub A B
def imul (A B : I) : I := mul A B
def isqI (A : I) : I := sq A
def irt (A : I) : I := rt A
def idiv (A B : I) : I := div A B
def half0 : I := halfI
def quarter0 : I := quarterI
def eighth0 : I := eighthI
def maxI (A B : I) : I := ⟨max A.l B.l, max A.r B.r⟩

end Sphere.Work.M341.Far.Interval
