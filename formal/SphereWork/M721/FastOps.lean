import SphereWork.M721.Dyadic

/-! Kernel-fast Q40 interval operations built solely from `Nat.add`, `Nat.mul`,
`Nat.shiftRight`, `Nat.ble`, and `Nat.div`, avoiding `Min`/`Max` typeclass
dispatch and `Int.ediv` inside `decide +kernel`. Every operation is proved
definitionally equal to the corresponding `Dyadic` operation (or directly sound
for `NN`), so all existing real-semantics lemmas apply unchanged. -/
namespace Sphere.Proofs.M721Work

namespace FastOps

def S40 : Nat := 1099511627776
def M40 : Nat := 1099511627775

lemma S40_eq_pow : S40 = 2 ^ 40 := by decide
lemma S40_int : (S40 : ℤ) = Dyadic.S := rfl

def nmin (a b : Nat) : Nat := if Nat.ble a b then a else b
def nmax (a b : Nat) : Nat := if Nat.ble a b then b else a

def fl40 (x : ℤ) : ℤ :=
  match x with
  | .ofNat n => .ofNat (n >>> 40)
  | .negSucc n => .negSucc (n >>> 40)

def cl40 (x : ℤ) : ℤ :=
  match x with
  | .ofNat n => .ofNat ((n + 1099511627775) >>> 40)
  | .negSucc n =>
    if Nat.ble n 1099511627774 then .ofNat 0
    else .negSucc ((n - 1099511627775) >>> 40)

def imin (a b : ℤ) : ℤ :=
  match a, b with
  | .ofNat m, .ofNat n => if Nat.ble m n then a else b
  | .negSucc _, .ofNat _ => a
  | .ofNat _, .negSucc _ => b
  | .negSucc m, .negSucc n => if Nat.ble m n then b else a

def imax (a b : ℤ) : ℤ :=
  match a, b with
  | .ofNat m, .ofNat n => if Nat.ble m n then b else a
  | .negSucc _, .ofNat _ => b
  | .ofNat _, .negSucc _ => a
  | .negSucc m, .negSucc n => if Nat.ble m n then a else b

def imul (a b : ℤ) : ℤ :=
  match a, b with
  | .ofNat m, .ofNat n => .ofNat (m * n)
  | .ofNat m, .negSucc n => Int.negOfNat (m * (n + 1))
  | .negSucc m, .ofNat n => Int.negOfNat ((m + 1) * n)
  | .negSucc m, .negSucc n => .ofNat ((m + 1) * (n + 1))

def fadd (a b : Dyadic) : Dyadic := ⟨a.lo + b.lo, a.hi + b.hi⟩
def fneg (a : Dyadic) : Dyadic := ⟨-a.hi, -a.lo⟩
def fsub (a b : Dyadic) : Dyadic := ⟨a.lo - b.hi, a.hi - b.lo⟩
def fmeet (a b : Dyadic) : Dyadic := ⟨imax a.lo b.lo, imin a.hi b.hi⟩
def frel (a : Dyadic) : Dyadic := ⟨0, a.hi⟩
def flo (a : Dyadic) : Dyadic := ⟨a.lo, a.lo⟩
def fhi (a : Dyadic) : Dyadic := ⟨a.hi, a.hi⟩
def fclamp0 (a : Dyadic) : Dyadic := ⟨imax a.lo 0, a.hi⟩

def fmul (a b : Dyadic) : Dyadic :=
  let p0 := imul a.lo b.lo
  let p1 := imul a.lo b.hi
  let p2 := imul a.hi b.lo
  let p3 := imul a.hi b.hi
  ⟨fl40 (imin (imin p0 p1) (imin p2 p3)), cl40 (imax (imax p0 p1) (imax p2 p3))⟩

def fmag (a : Dyadic) : Dyadic :=
  let m := match a.lo, a.hi with
    | .ofNat _, .ofNat h => h
    | .negSucc l, .negSucc _ => l + 1
    | .negSucc l, .ofNat h => nmax (l + 1) h
    | .ofNat _, .negSucc _ => 0
  ⟨0, .ofNat m⟩

def fsym (a : Dyadic) : Dyadic :=
  let m := (fmag a).hi
  ⟨-m, m⟩

def fmid (a : Dyadic) : Dyadic :=
  let s := a.lo + a.hi
  let q := match s with
    | .ofNat n => .ofNat (n >>> 1)
    | .negSucc n => Int.negOfNat ((n + 1) >>> 1)
  ⟨q, q⟩

def fdiv (a b : Dyadic) : Dyadic :=
  fmul a (Dyadic.inverse b)

lemma nmin_eq (a b : Nat) : nmin a b = min a b := by
  unfold nmin
  by_cases h : a ≤ b
  · have hb : Nat.ble a b = true := Nat.ble_eq.mpr h
    simp [hb, min_eq_left h]
  · have hb : Nat.ble a b = false := by
      cases hc : Nat.ble a b
      · rfl
      · exact absurd (Nat.ble_eq.mp hc) h
    simp [hb, min_eq_right (le_of_not_ge h)]

lemma nmax_eq (a b : Nat) : nmax a b = max a b := by
  unfold nmax
  by_cases h : a ≤ b
  · have hb : Nat.ble a b = true := Nat.ble_eq.mpr h
    simp [hb, max_eq_right h]
  · have hb : Nat.ble a b = false := by
      cases hc : Nat.ble a b
      · rfl
      · exact absurd (Nat.ble_eq.mp hc) h
    simp [hb, max_eq_left (le_of_not_ge h)]

lemma imin_eq (a b : ℤ) : imin a b = min a b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      unfold imin
      by_cases h : m ≤ n
      · simp [Nat.ble_eq.mpr h, min_eq_left (Int.ofNat_le.mpr h)]
      · have hb : Nat.ble m n = false := by
          cases hc : Nat.ble m n
          · rfl
          · exact absurd (Nat.ble_eq.mp hc) h
        simp [hb, min_eq_right (Int.ofNat_le.mpr (Nat.le_of_not_le h))]
    | negSucc n =>
      exact (min_eq_right (le_trans (Int.negSucc_le_zero n) (Int.natCast_nonneg m))).symm
  | negSucc m =>
    cases b with
    | ofNat n =>
      exact (min_eq_left (le_trans (Int.negSucc_le_zero m) (Int.natCast_nonneg n))).symm
    | negSucc n =>
      unfold imin
      by_cases h : m ≤ n
      · simp [Nat.ble_eq.mpr h, min_eq_right (by simp only [Int.negSucc_eq]; omega : Int.negSucc n ≤ Int.negSucc m)]
      · have hb : Nat.ble m n = false := by
          cases hc : Nat.ble m n
          · rfl
          · exact absurd (Nat.ble_eq.mp hc) h
        simp [hb, min_eq_left (by simp only [Int.negSucc_eq]; omega : Int.negSucc m ≤ Int.negSucc n)]

lemma imax_eq (a b : ℤ) : imax a b = max a b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      unfold imax
      by_cases h : m ≤ n
      · simp [Nat.ble_eq.mpr h, max_eq_right (Int.ofNat_le.mpr h)]
      · have hb : Nat.ble m n = false := by
          cases hc : Nat.ble m n
          · rfl
          · exact absurd (Nat.ble_eq.mp hc) h
        simp [hb, max_eq_left (Int.ofNat_le.mpr (Nat.le_of_not_le h))]
    | negSucc n =>
      exact (max_eq_left (le_trans (Int.negSucc_le_zero n) (Int.natCast_nonneg m))).symm
  | negSucc m =>
    cases b with
    | ofNat n =>
      exact (max_eq_right (le_trans (Int.negSucc_le_zero m) (Int.natCast_nonneg n))).symm
    | negSucc n =>
      unfold imax
      by_cases h : m ≤ n
      · simp [Nat.ble_eq.mpr h, max_eq_left (by simp only [Int.negSucc_eq]; omega : Int.negSucc n ≤ Int.negSucc m)]
      · have hb : Nat.ble m n = false := by
          cases hc : Nat.ble m n
          · rfl
          · exact absurd (Nat.ble_eq.mp hc) h
        simp [hb, max_eq_right (by simp only [Int.negSucc_eq]; omega : Int.negSucc m ≤ Int.negSucc n)]

lemma imul_eq (a b : ℤ) : imul a b = a * b := by
  cases a <;> cases b <;> rfl

lemma fl40_eq (x : ℤ) : fl40 x = Dyadic.floorTick x Dyadic.S := by
  unfold fl40 Dyadic.floorTick
  have hS : Dyadic.S = Int.ofNat S40 := rfl
  rw [hS]
  cases x with
  | ofNat n =>
    dsimp only
    rw [Nat.shiftRight_eq_div_pow, ← S40_eq_pow]
    rfl
  | negSucc n =>
    dsimp only
    rw [Nat.shiftRight_eq_div_pow, ← S40_eq_pow]
    have hq := Nat.div_add_mod n S40
    have hr := Nat.mod_lt n (by decide : 0 < S40)
    have h1 : Int.negSucc n / (S40 : ℤ) * (S40 : ℤ) + Int.negSucc n % (S40 : ℤ) = Int.negSucc n :=
      Int.ediv_mul_add_emod (Int.negSucc n) (S40 : ℤ)
    have h2 : (0 : ℤ) ≤ Int.negSucc n % (S40 : ℤ) := Int.emod_nonneg _ (by norm_num [S40])
    have h3 : Int.negSucc n % (S40 : ℤ) < (S40 : ℤ) := Int.emod_lt_of_pos _ (by norm_num [S40])
    have hm : (S40 : ℤ) * (-(↑(n / S40) + 1)) + ((S40 : ℤ) - 1 - ((n % S40 : Nat) : ℤ)) = -(↑n + 1) := by
      have hd : (S40 : ℤ) * ↑(n / S40) + ↑(n % S40) = ↑n := by exact_mod_cast hq
      rw [mul_neg, mul_add, mul_one]; linarith [hd]
    have hlo : (0 : ℤ) ≤ (S40 : ℤ) - 1 - ((n % S40 : Nat) : ℤ) := by
      have : ((n % S40 : Nat) : ℤ) < (S40 : ℤ) := by exact_mod_cast hr
      linarith
    have hhi : (S40 : ℤ) - 1 - ((n % S40 : Nat) : ℤ) < (S40 : ℤ) := by
      have : (0 : ℤ) ≤ ((n % S40 : Nat) : ℤ) := Nat.cast_nonneg _
      linarith
    have hne : (0 : ℤ) < (S40 : ℤ) := by norm_num [S40]
    have hstep1 : (S40 : ℤ) * (Int.negSucc n / (S40 : ℤ)) + Int.negSucc n % (S40 : ℤ) = -(↑n + 1) := by
      rw [mul_comm]
      have : Int.negSucc n = -(↑n + 1) := Int.negSucc_eq n
      linarith [h1, this]
    have hdiff : (S40 : ℤ) * (-(↑(n / S40) + 1) - Int.negSucc n / (S40 : ℤ)) =
        Int.negSucc n % (S40 : ℤ) - ((S40 : ℤ) - 1 - ((n % S40 : Nat) : ℤ)) := by linarith
    have hlt1 : -(S40 : ℤ) < (S40 : ℤ) * (-(↑(n / S40) + 1) - Int.negSucc n / (S40 : ℤ)) := by linarith
    have hlt2 : (S40 : ℤ) * (-(↑(n / S40) + 1) - Int.negSucc n / (S40 : ℤ)) < (S40 : ℤ) := by linarith
    have hz : -(↑(n / S40) + 1) - Int.negSucc n / (S40 : ℤ) = 0 := by nlinarith
    change Int.negSucc (n / S40) = Int.negSucc n / (S40 : ℤ)
    rw [Int.negSucc_eq]; linarith

private lemma cl40_ofNat (n : Nat) : cl40 (Int.ofNat n) = -fl40 (-Int.ofNat n) := by
  cases n with
  | zero =>
    unfold cl40 fl40; dsimp only
    rw [Nat.shiftRight_eq_div_pow, ← S40_eq_pow, Nat.div_eq_of_lt (by norm_num [S40])]
    change Int.ofNat 0 = -Int.ofNat ((0 : Nat) >>> 40)
    rw [Nat.shiftRight_eq_div_pow, Nat.zero_div]; rfl
  | succ k =>
    unfold cl40 fl40; dsimp only
    rw [Nat.shiftRight_eq_div_pow, ← S40_eq_pow]
    have heq : k + 1 + 1099511627775 = k + S40 := by unfold S40; omega
    rw [heq, Nat.add_div_right k (by norm_num [S40])]
    change Int.ofNat (k / S40 + 1) = -Int.negSucc (k >>> 40)
    rw [Nat.shiftRight_eq_div_pow, ← S40_eq_pow]; rfl

private lemma cl40_negSucc (n : Nat) : cl40 (Int.negSucc n) = -fl40 (-Int.negSucc n) := by
  have hS : 0 < S40 := by norm_num [S40]
  have h1 : (if n.ble 1099511627774 = true then Int.ofNat 0
      else Int.negSucc ((n - 1099511627775) / S40)) = -Int.ofNat ((n + 1) / S40) := by
    cases hb : n.ble 1099511627774 with
    | true =>
      have h : n ≤ 1099511627774 := Nat.ble_eq.mp hb
      change Int.ofNat 0 = -Int.ofNat ((n + 1) / S40)
      rw [Nat.div_eq_of_lt (by unfold S40; omega)]; rfl
    | false =>
      have hn : ¬ n ≤ 1099511627774 := fun h => by
        have := Nat.ble_eq.mpr h; rw [hb] at this; exact Bool.noConfusion this
      have hge : 1099511627775 ≤ n := by omega
      change Int.negSucc ((n - 1099511627775) / S40) = -Int.ofNat ((n + 1) / S40)
      have heq : n + 1 = (n - 1099511627775) + S40 := by unfold S40; omega
      rw [heq, Nat.add_div_right _ hS]
      exact (Int.neg_ofNat_succ _).symm
  have hL : cl40 (Int.negSucc n) = if n.ble 1099511627774 = true then Int.ofNat 0
      else Int.negSucc ((n - 1099511627775) / S40) := by
    unfold cl40; dsimp only; rw [Nat.shiftRight_eq_div_pow, ← S40_eq_pow]
  have hR : -fl40 (-Int.negSucc n) = -Int.ofNat ((n + 1) / S40) := by
    have : -Int.negSucc n = Int.ofNat (n + 1) := by simp [Int.negSucc_eq]
    rw [this]; unfold fl40; dsimp only; rw [Nat.shiftRight_eq_div_pow, ← S40_eq_pow]
  rw [hL, hR]; exact h1

lemma cl40_eq (x : ℤ) : cl40 x = Dyadic.ceilTick x Dyadic.S := by
  have hce : Dyadic.ceilTick x Dyadic.S = -fl40 (-x) := by
    rw [fl40_eq]; rfl
  rw [hce]
  cases x with
  | ofNat n => exact cl40_ofNat n
  | negSucc n => exact cl40_negSucc n

lemma fadd_eq (a b : Dyadic) : fadd a b = Dyadic.add a b := rfl
lemma fneg_eq (a : Dyadic) : fneg a = Dyadic.neg a := rfl
lemma fsub_eq (a b : Dyadic) : fsub a b = Dyadic.sub a b := by
  unfold fsub Dyadic.sub Dyadic.add Dyadic.neg
  simp only [sub_eq_add_neg]
lemma fmeet_eq (a b : Dyadic) : fmeet a b = Dyadic.meet a b := by
  unfold fmeet Dyadic.meet; rw [imax_eq, imin_eq]
lemma fmul_eq (a b : Dyadic) : fmul a b = Dyadic.mul a b := by
  unfold fmul Dyadic.mul
  simp only [imul_eq, imin_eq, imax_eq, fl40_eq, cl40_eq]
lemma fdiv_eq (a b : Dyadic) : fdiv a b = Dyadic.div a b := by
  unfold fdiv Dyadic.div; exact fmul_eq a (Dyadic.inverse b)

lemma fadd_sound {a b : Dyadic} {x y : ℝ} (ha : a.encloses x) (hb : b.encloses y) :
    (fadd a b).encloses (x + y) := by rw [fadd_eq]; exact Dyadic.add_sound ha hb
lemma fneg_sound {a : Dyadic} {x : ℝ} (ha : a.encloses x) :
    (fneg a).encloses (-x) := by rw [fneg_eq]; exact Dyadic.neg_sound ha
lemma fsub_sound {a b : Dyadic} {x y : ℝ} (ha : a.encloses x) (hb : b.encloses y) :
    (fsub a b).encloses (x - y) := by rw [fsub_eq]; exact Dyadic.sub_sound ha hb
lemma fmeet_sound {a b : Dyadic} {x : ℝ} (ha : a.encloses x) (hb : b.encloses x) :
    (fmeet a b).encloses x := by rw [fmeet_eq]; exact Dyadic.meet_sound ha hb
lemma fmul_sound {a b : Dyadic} {x y : ℝ} (ha : a.encloses x) (hb : b.encloses y) :
    (fmul a b).encloses (x * y) := by rw [fmul_eq]; exact Dyadic.mul_sound ha hb
lemma fdiv_sound {a b : Dyadic} {x y : ℝ} (hp : 0 < b.lo) (ha : a.encloses x) (hb : b.encloses y) :
    (fdiv a b).encloses (x / y) := by rw [fdiv_eq]; exact Dyadic.div_sound hp ha hb

lemma fclamp0_sound {a : Dyadic} {x : ℝ} (ha : a.encloses x) (hx : 0 ≤ x) :
    (fclamp0 a).encloses x := by
  unfold fclamp0
  rw [imax_eq]
  exact ⟨by
    change ((max a.lo 0 : ℤ) : ℝ) ≤ Dyadic.scale * x
    rcases le_total a.lo 0 with h | h
    · rw [max_eq_right h, Int.cast_zero]; exact mul_nonneg Dyadic.scale_pos.le hx
    · rw [max_eq_left h]; exact ha.1,
    ha.2⟩

lemma frel_sound {a : Dyadic} {x : ℝ} (ha : a.encloses x) (hx0 : 0 ≤ x) :
    (frel a).encloses x :=
  ⟨by simpa [frel] using mul_nonneg Dyadic.scale_pos.le hx0, ha.2⟩

lemma fmag_encloses {a : Dyadic} {x : ℝ} (ha : a.encloses x) :
    (fmag a).encloses |x| := by
  have h0 : 0 ≤ Dyadic.scale * |x| := mul_nonneg Dyadic.scale_pos.le (abs_nonneg x)
  refine ⟨by simpa [fmag] using h0, ?_⟩
  rw [show Dyadic.scale * |x| = |Dyadic.scale * x| by rw [abs_mul, abs_of_pos Dyadic.scale_pos]]
  have hab : (a.lo : ℝ) ≤ (a.hi : ℝ) := ha.1.trans ha.2
  have hle : a.lo ≤ a.hi := by exact_mod_cast hab
  apply abs_le.mpr
  unfold fmag
  unfold Dyadic.encloses at ha
  cases hl : a.lo with
  | ofNat l =>
    cases hh : a.hi with
    | ofNat h =>
      rw [hl, hh] at ha
      dsimp only
      simp only [Int.ofNat_eq_natCast, Int.cast_natCast] at ha ⊢
      constructor <;> linarith [ha.1, ha.2]
    | negSucc h =>
      rw [hl, hh] at hle
      exact absurd hle (by simp only [Int.negSucc_eq, Int.ofNat_eq_natCast]; omega)
  | negSucc l =>
    cases hh : a.hi with
    | ofNat h =>
      dsimp only
      rw [nmax_eq]
      rw [hl, hh] at ha
      have h1 : ((l + 1 : Nat) : ℝ) ≤ ((max (l + 1) h : Nat) : ℝ) := by exact_mod_cast le_max_left (l + 1) h
      have h2 : (h : ℝ) ≤ ((max (l + 1) h : Nat) : ℝ) := by exact_mod_cast le_max_right (l + 1) h
      simp only [Int.ofNat_eq_natCast, Int.cast_natCast, Int.cast_negSucc] at ha ⊢
      constructor <;> linarith [ha.1, ha.2]
    | negSucc h =>
      dsimp only
      rw [hl, hh] at ha
      simp only [Int.ofNat_eq_natCast, Int.cast_natCast, Int.cast_negSucc] at ha ⊢
      have hnn : (0 : ℝ) ≤ ((l + 1 : Nat) : ℝ) := Nat.cast_nonneg _
      constructor <;> linarith [ha.1, ha.2]

lemma fsym_eq_mag (a : Dyadic) : fsym a = ⟨-(fmag a).hi, (fmag a).hi⟩ := rfl

lemma fsym_sound {a : Dyadic} {x : ℝ} (ha : a.encloses x) :
    (fsym a).encloses x := by
  have hm := fmag_encloses ha
  have h1 : |Dyadic.scale * x| ≤ ((fmag a).hi : ℝ) := by
    rw [abs_mul, abs_of_pos Dyadic.scale_pos]
    exact hm.2
  have ⟨hl, hr⟩ := abs_le.mp h1
  exact ⟨by simpa [fsym, Int.cast_neg] using hl, hr⟩

lemma fmag_sound_abs {a : Dyadic} {x T : ℝ} (ha : a.encloses T) (hx : |x| ≤ T) :
    (fmag a).encloses |x| := by
  have hT0 : 0 ≤ T := (abs_nonneg x).trans hx
  have hm := fmag_encloses ha
  rw [abs_of_nonneg hT0] at hm
  exact ⟨by simpa [fmag] using mul_nonneg Dyadic.scale_pos.le (abs_nonneg x),
    (mul_le_mul_of_nonneg_left hx Dyadic.scale_pos.le).trans hm.2⟩

lemma fsym_sound_abs {a : Dyadic} {x T : ℝ} (ha : a.encloses T) (hx : |x| ≤ T) :
    (fsym a).encloses x := by
  have hT0 : 0 ≤ T := (abs_nonneg x).trans hx
  have hm := fmag_encloses ha
  rw [abs_of_nonneg hT0] at hm
  have h1 : |Dyadic.scale * x| ≤ ((fmag a).hi : ℝ) := by
    rw [abs_mul, abs_of_pos Dyadic.scale_pos]
    exact (mul_le_mul_of_nonneg_left hx Dyadic.scale_pos.le).trans hm.2
  have ⟨hl, hr⟩ := abs_le.mp h1
  exact ⟨by simpa [fsym, Int.cast_neg] using hl, hr⟩

/-- Nonnegative Q40 interval stored as raw `Nat` pair for maximum kernel speed. -/
structure NN where
  lo : Nat
  hi : Nat

def NN.encloses (a : NN) (x : ℝ) : Prop :=
  (a.lo : ℝ) ≤ Dyadic.scale * x ∧ Dyadic.scale * x ≤ (a.hi : ℝ)

def NN.toI (a : NN) : Dyadic := ⟨.ofNat a.lo, .ofNat a.hi⟩

def nzero : NN := ⟨0, 0⟩
def none_ : NN := ⟨1099511627776, 1099511627776⟩
def nadd (a b : NN) : NN := ⟨a.lo + b.lo, a.hi + b.hi⟩
def nmul (a b : NN) : NN := ⟨(a.lo * b.lo) >>> 40, (a.hi * b.hi + 1099511627775) >>> 40⟩
def ndivG (a : NN) : NN := ⟨(a.lo * 785365448411) >>> 40, (a.hi * 785365448412 + 1099511627775) >>> 40⟩
def nrel (a : NN) : NN := ⟨0, a.hi⟩
def nclamp (a : Dyadic) : NN := ⟨a.lo.toNat, a.hi.toNat⟩

def fsqNN (a : Dyadic) : NN :=
  let p := match a.lo, a.hi with
    | .ofNat l, .ofNat h => (l, h)
    | .negSucc l, .negSucc h => (h + 1, l + 1)
    | .negSucc l, .ofNat h => (0, nmax (l + 1) h)
    | .ofNat _, .negSucc _ => (0, 0)
  ⟨(p.1 * p.1) >>> 40, (p.2 * p.2 + 1099511627775) >>> 40⟩

def fsq (a : Dyadic) : Dyadic := (fsqNN a).toI

def nrat (n : Nat) : NN := ⟨n * 1099511627776, n * 1099511627776⟩
def nratioLo (ti : NN) (mri : Nat) (n : Nat) : Option Nat :=
  let den := ti.hi + (n - 1) * mri
  if Nat.ble 1 den then some ((n * 1208925819614629174706176) / den) else none

def npowBin (acc base : NN) : Nat → Nat → NN
  | 0, _ => acc
  | _ + 1, 0 => acc
  | fuel + 1, n =>
    npowBin (if n % 2 == 1 then nmul acc base else acc) (nmul base base) fuel (n >>> 1)

def npow (base : NN) (n : Nat) : NN := npowBin none_ base 8 n

lemma NN.toI_encloses {a : NN} {x : ℝ} (h : a.encloses x) : a.toI.encloses x := h
lemma NN.ofI_encloses {a : Dyadic} {x : ℝ} (ha : a.encloses x) (hx : 0 ≤ x) :
    (nclamp a).encloses x := by
  have hsx : 0 ≤ Dyadic.scale * x := mul_nonneg Dyadic.scale_pos.le hx
  have hhi_nn : 0 ≤ a.hi := by
    have : (0 : ℝ) ≤ (a.hi : ℝ) := hsx.trans ha.2
    exact_mod_cast this
  constructor
  · change ((a.lo.toNat : Nat) : ℝ) ≤ Dyadic.scale * x
    unfold Dyadic.encloses at ha
    cases hl : a.lo with
    | ofNat l =>
      rw [hl] at ha; simpa using ha.1
    | negSucc l =>
      simpa using hsx
  · change Dyadic.scale * x ≤ ((a.hi.toNat : Nat) : ℝ)
    cases hh : a.hi with
    | ofNat h =>
      have h2 := ha.2; rw [hh] at h2; simpa using h2
    | negSucc h =>
      rw [hh] at hhi_nn; omega

lemma nzero_sound : nzero.encloses 0 := by simp [NN.encloses, nzero]
lemma none_sound : none_.encloses 1 := by simp [NN.encloses, none_, Dyadic.scale, Dyadic.S]
lemma nrat_sound (n : Nat) : (nrat n).encloses (n : ℝ) := by
  simp [NN.encloses, nrat, Dyadic.scale, Dyadic.S, mul_comm]

lemma nadd_sound {a b : NN} {x y : ℝ} (ha : a.encloses x) (hb : b.encloses y) :
    (nadd a b).encloses (x + y) := by
  unfold NN.encloses nadd at *
  push_cast; rw [mul_add]
  exact ⟨add_le_add ha.1 hb.1, add_le_add ha.2 hb.2⟩

lemma nmul_sound {a b : NN} {x y : ℝ} (ha : a.encloses x) (hb : b.encloses y) :
    (nmul a b).encloses (x * y) := by
  have hS : (Dyadic.scale : ℝ) = (S40 : ℝ) := by norm_num [Dyadic.scale, Dyadic.S, S40]
  have hSpos : (0 : ℝ) < (S40 : ℝ) := by norm_num [S40]
  have hloN : ((a.lo * b.lo) >>> 40) * S40 ≤ a.lo * b.lo := by
    rw [Nat.shiftRight_eq_div_pow, ← S40_eq_pow]; exact Nat.div_mul_le_self _ _
  have hhiN : a.hi * b.hi ≤ ((a.hi * b.hi + 1099511627775) >>> 40) * S40 := by
    rw [Nat.shiftRight_eq_div_pow, ← S40_eq_pow]; unfold S40; omega
  have h1 : (((a.lo * b.lo) >>> 40 : Nat) : ℝ) * S40 ≤ (a.lo : ℝ) * (b.lo : ℝ) := by exact_mod_cast hloN
  have h2 : (a.hi : ℝ) * (b.hi : ℝ) ≤ (((a.hi * b.hi + 1099511627775) >>> 40 : Nat) : ℝ) * S40 := by exact_mod_cast hhiN
  have hL : (a.lo : ℝ) * (b.lo : ℝ) ≤ (Dyadic.scale * x) * (Dyadic.scale * y) :=
    mul_le_mul ha.1 hb.1 (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans ha.1)
  have hH : (Dyadic.scale * x) * (Dyadic.scale * y) ≤ (a.hi : ℝ) * (b.hi : ℝ) :=
    mul_le_mul ha.2 hb.2 ((Nat.cast_nonneg _).trans hb.1) (Nat.cast_nonneg _)
  have he : (Dyadic.scale * x) * (Dyadic.scale * y) = (Dyadic.scale * (x * y)) * S40 := by rw [hS]; ring
  constructor
  · apply Dyadic.cancelRight hSpos; rw [← he]; exact h1.trans hL
  · apply Dyadic.cancelRight hSpos; rw [← he]; exact hH.trans h2

lemma ndivG_sound {a : NN} {x : ℝ} (ha : a.encloses x) :
    (ndivG a).encloses (x / ((7 : ℝ) / 5)) := by
  have hg : (⟨785365448411, 785365448412⟩ : NN).encloses ((5 : ℝ) / 7) := by
    unfold NN.encloses; norm_num [Dyadic.scale, Dyadic.S]
  have hm := nmul_sound ha hg
  rw [show x * ((5 : ℝ) / 7) = x / ((7 : ℝ) / 5) by ring] at hm
  exact hm

lemma fsqNN_sound {a : Dyadic} {x : ℝ} (ha : a.encloses x) :
    (fsqNN a).encloses (x ^ 2) := by
  have hS : (Dyadic.scale : ℝ) = (S40 : ℝ) := by norm_num [Dyadic.scale, Dyadic.S, S40]
  have hSpos : (0 : ℝ) < (S40 : ℝ) := by norm_num [S40]
  have hab : a.lo ≤ a.hi := by exact_mod_cast (ha.1.trans ha.2)
  have hbounds : ∃ p : Nat × Nat,
      (p.1 : ℝ) ≤ |Dyadic.scale * x| ∧ |Dyadic.scale * x| ≤ (p.2 : ℝ) ∧
      fsqNN a = ⟨(p.1 * p.1) >>> 40, (p.2 * p.2 + 1099511627775) >>> 40⟩ := by
    unfold Dyadic.encloses at ha
    cases hl : a.lo with
    | ofNat l =>
      cases hh : a.hi with
      | ofNat h =>
        refine ⟨(l, h), ?_, ?_, by simp [fsqNN, hl, hh]⟩
        · rw [hl] at ha; simp only [Int.ofNat_eq_natCast, Int.cast_natCast] at ha
          rw [abs_of_nonneg ((Nat.cast_nonneg l).trans ha.1)]; exact ha.1
        · rw [hl, hh] at ha; simp only [Int.ofNat_eq_natCast, Int.cast_natCast] at ha
          rw [abs_of_nonneg ((Nat.cast_nonneg l).trans ha.1)]; exact ha.2
      | negSucc h =>
        rw [hl, hh] at hab
        exact absurd hab (by simp only [Int.negSucc_eq, Int.ofNat_eq_natCast]; omega)
    | negSucc l =>
      cases hh : a.hi with
      | ofNat h =>
        refine ⟨(0, max (l + 1) h), by dsimp only; exact (by simp only [Nat.cast_zero]; exact abs_nonneg _), ?_, by simp [fsqNN, hl, hh, nmax_eq]⟩
        rw [hl, hh] at ha
        dsimp only
        have h1 : ((l + 1 : Nat) : ℝ) ≤ ((max (l + 1) h : Nat) : ℝ) := by exact_mod_cast le_max_left (l + 1) h
        have h2 : (h : ℝ) ≤ ((max (l + 1) h : Nat) : ℝ) := by exact_mod_cast le_max_right (l + 1) h
        simp only [Int.ofNat_eq_natCast, Int.cast_natCast, Int.cast_negSucc] at ha ⊢
        apply abs_le.mpr
        constructor <;> linarith [ha.1, ha.2]
      | negSucc h =>
        refine ⟨(h + 1, l + 1), ?_, ?_, by simp [fsqNN, hl, hh]⟩
        · rw [hl, hh] at ha; dsimp only
          simp only [Int.cast_negSucc] at ha
          rw [abs_of_nonpos (by linarith [ha.2, (Nat.cast_nonneg (h + 1) : (0 : ℝ) ≤ ((h + 1 : Nat) : ℝ))])]; linarith [ha.2]
        · rw [hl, hh] at ha; dsimp only
          simp only [Int.cast_negSucc] at ha
          rw [abs_of_nonpos (by linarith [ha.2, (Nat.cast_nonneg (h + 1) : (0 : ℝ) ≤ ((h + 1 : Nat) : ℝ))])]; linarith [ha.1]
  obtain ⟨p, hp1, hp2, hEq⟩ := hbounds
  rw [hEq]
  have h1 := pow_le_pow_left₀ (Nat.cast_nonneg p.1) hp1 2
  have h2 := pow_le_pow_left₀ (abs_nonneg _) hp2 2
  rw [sq_abs] at h1 h2
  have hloN : ((p.1 * p.1) >>> 40) * S40 ≤ p.1 * p.1 := by
    rw [Nat.shiftRight_eq_div_pow, ← S40_eq_pow]; exact Nat.div_mul_le_self _ _
  have hhiN : p.2 * p.2 ≤ ((p.2 * p.2 + 1099511627775) >>> 40) * S40 := by
    rw [Nat.shiftRight_eq_div_pow, ← S40_eq_pow]; unfold S40; omega
  have hloR : (((p.1 * p.1) >>> 40 : Nat) : ℝ) * S40 ≤ (p.1 : ℝ) ^ 2 := by
    rw [sq]; exact_mod_cast hloN
  have hhiR : (p.2 : ℝ) ^ 2 ≤ (((p.2 * p.2 + 1099511627775) >>> 40 : Nat) : ℝ) * S40 := by
    rw [sq]; exact_mod_cast hhiN
  have he : (Dyadic.scale * x) ^ 2 = (Dyadic.scale * x ^ 2) * S40 := by rw [hS]; ring
  constructor
  · apply Dyadic.cancelRight hSpos; rw [← he]; exact hloR.trans h1
  · apply Dyadic.cancelRight hSpos; rw [← he]; exact h2.trans hhiR

lemma fsq_sound {a : Dyadic} {x : ℝ} (ha : a.encloses x) : (fsq a).encloses (x ^ 2) :=
  fsqNN_sound ha

lemma npowBin_sound (fuel : Nat) (n : Nat) (hn : n < 2 ^ fuel)
    {acc base : NN} {u v : ℝ} (hu : acc.encloses u) (hv : base.encloses v) :
    (npowBin acc base fuel n).encloses (u * v ^ n) := by
  induction fuel generalizing n acc base u v with
  | zero =>
    have : n = 0 := by omega
    subst this; simpa [npowBin] using hu
  | succ f ih =>
    cases n with
    | zero => simpa [npowBin] using hu
    | succ k =>
      have hk : (k + 1) >>> 1 < 2 ^ f := by
        rw [Nat.shiftRight_eq_div_pow, pow_one]
        have : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
        omega
      have hdiv : (k + 1) % 2 + 2 * ((k + 1) >>> 1) = k + 1 := by
        rw [Nat.shiftRight_eq_div_pow, pow_one]; omega
      have hdec : v ^ (k + 1) = v ^ ((k + 1) % 2) * (v * v) ^ ((k + 1) >>> 1) := by
        conv_lhs => rw [← hdiv]
        rw [pow_add, pow_mul, pow_two]
      unfold npowBin
      by_cases ho : (k + 1) % 2 == 1
      · simp only [ho]
        have hmod : (k + 1) % 2 = 1 := beq_iff_eq.mp ho
        rw [hdec, hmod, pow_one, ← mul_assoc]
        exact ih _ hk (nmul_sound hu hv) (nmul_sound hv hv)
      · simp only [ho]
        have hmod : (k + 1) % 2 = 0 := by
          have : (k + 1) % 2 ≠ 1 := fun h => ho (beq_iff_eq.mpr h)
          omega
        rw [hdec, hmod, pow_zero, one_mul]
        exact ih _ hk hu (nmul_sound hv hv)

lemma npow_sound {base : NN} {v : ℝ} (hv : base.encloses v) {n : Nat} (hn : n < 256) :
    (npow base n).encloses (v ^ n) := by
  have := npowBin_sound 8 n (by simpa using hn) none_sound hv
  simpa [npow, one_mul] using this

lemma nratioLo_sound {ti : NN} {mri n q : Nat} {t mr : ℝ}
    (ht : ti.encloses t) (ht0 : 0 < t) (hm : Dyadic.scale * mr ≤ (mri : ℝ)) (hm0 : 0 ≤ mr)
    (hr : nratioLo ti mri n = some q) :
    (q : ℝ) ≤ Dyadic.scale * ((n : ℝ) / (t + ((n - 1 : Nat) : ℝ) * mr)) := by
  unfold nratioLo at hr
  dsimp only at hr
  split_ifs at hr with hd
  simp only [Option.some.injEq] at hr
  subst hr
  have hden_pos : 0 < ti.hi + (n - 1) * mri := by
    have := Nat.ble_eq.mp hd; omega
  have hdenR : (0 : ℝ) < ((ti.hi + (n - 1) * mri : Nat) : ℝ) := by exact_mod_cast hden_pos
  have hden_real_pos : 0 < t + ((n - 1 : Nat) : ℝ) * mr :=
    add_pos_of_pos_of_nonneg ht0 (mul_nonneg (Nat.cast_nonneg _) hm0)
  have hS : (Dyadic.scale : ℝ) = (S40 : ℝ) := by norm_num [Dyadic.scale, Dyadic.S, S40]
  have hscale_le : Dyadic.scale * (t + ((n - 1 : Nat) : ℝ) * mr) ≤ ((ti.hi + (n - 1) * mri : Nat) : ℝ) := by
    push_cast
    rw [mul_add]
    have hmul := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (n - 1))
    linarith [ht.2]
  have hqN : ((n * 1208925819614629174706176) / (ti.hi + (n - 1) * mri)) * (ti.hi + (n - 1) * mri) ≤
      n * 1208925819614629174706176 := Nat.div_mul_le_self _ _
  have hqR : (((n * 1208925819614629174706176) / (ti.hi + (n - 1) * mri) : Nat) : ℝ) *
      ((ti.hi + (n - 1) * mri : Nat) : ℝ) ≤ Dyadic.scale * (Dyadic.scale * (n : ℝ)) := by
    have hSS : (1208925819614629174706176 : ℝ) = Dyadic.scale * Dyadic.scale := by
      rw [hS]; norm_num [S40]
    have hc : (((n * 1208925819614629174706176) / (ti.hi + (n - 1) * mri) : Nat) : ℝ) *
        ((ti.hi + (n - 1) * mri : Nat) : ℝ) ≤ (n : ℝ) * (1208925819614629174706176 : ℝ) := by
      exact_mod_cast hqN
    nlinarith [hc, hSS, (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]
  have h1 : (((n * 1208925819614629174706176) / (ti.hi + (n - 1) * mri) : Nat) : ℝ) ≤
      Dyadic.scale * (Dyadic.scale * (n : ℝ)) / ((ti.hi + (n - 1) * mri : Nat) : ℝ) := by
    exact (le_div_iff₀ hdenR).mpr hqR
  have h2 : Dyadic.scale * (Dyadic.scale * (n : ℝ)) / ((ti.hi + (n - 1) * mri : Nat) : ℝ) ≤
      Dyadic.scale * (Dyadic.scale * (n : ℝ)) / (Dyadic.scale * (t + ((n - 1 : Nat) : ℝ) * mr)) :=
    div_le_div_of_nonneg_left (mul_nonneg Dyadic.scale_pos.le (mul_nonneg Dyadic.scale_pos.le (Nat.cast_nonneg n)))
      (mul_pos Dyadic.scale_pos hden_real_pos) hscale_le
  have h3 : Dyadic.scale * (Dyadic.scale * (n : ℝ)) / (Dyadic.scale * (t + ((n - 1 : Nat) : ℝ) * mr)) =
      Dyadic.scale * ((n : ℝ) / (t + ((n - 1 : Nat) : ℝ) * mr)) := by
    rw [mul_div_mul_left _ _ Dyadic.scale_pos.ne', mul_div_assoc]
  exact h1.trans (h2.trans_eq h3)

lemma fmid_singleton (a : Dyadic) : (fmid a).encloses (((fmid a).lo : ℝ) / Dyadic.scale) := by
  have he : Dyadic.scale * (((fmid a).lo : ℝ) / Dyadic.scale) = ((fmid a).lo : ℝ) := by
    field_simp [Dyadic.scale_pos.ne']
  unfold Dyadic.encloses
  change ((fmid a).lo : ℝ) ≤ Dyadic.scale * (((fmid a).lo : ℝ) / Dyadic.scale) ∧
    Dyadic.scale * (((fmid a).lo : ℝ) / Dyadic.scale) ≤ ((fmid a).lo : ℝ)
  rw [he]; exact ⟨le_rfl, le_rfl⟩

def fposDiv (a b : Dyadic) : Option Dyadic :=
  if 0 < b.lo then some (fdiv a b) else none

def ftighten (raw tight : Dyadic) : Option Dyadic :=
  let lo := imax raw.lo tight.lo
  let hi := imin raw.hi tight.hi
  if lo ≤ hi then some ⟨lo, hi⟩ else none

lemma ftighten_sound {raw tight out : Dyadic} {x : ℝ}
    (hr : raw.encloses x) (ht : tight.encloses x) (he : ftighten raw tight = some out) :
    out.encloses x := by
  unfold ftighten at he
  dsimp only at he
  split_ifs at he with hle
  simp only [Option.some.injEq] at he
  subst he
  rw [imax_eq, imin_eq]
  exact ⟨by
    change ((max raw.lo tight.lo : ℤ) : ℝ) ≤ Dyadic.scale * x
    rcases le_total raw.lo tight.lo with h | h
    · rw [max_eq_right h]; exact ht.1
    · rw [max_eq_left h]; exact hr.1,
    by
    change Dyadic.scale * x ≤ ((min raw.hi tight.hi : ℤ) : ℝ)
    rcases le_total raw.hi tight.hi with h | h
    · rw [min_eq_left h]; exact hr.2
    · rw [min_eq_right h]; exact ht.2⟩

lemma ftighten_lo_sound {raw tight out : Dyadic} {x : ℝ}
    (hr : raw.encloses x) (ht : (tight.lo : ℝ) ≤ Dyadic.scale * x)
    (he : ftighten raw tight = some out) :
    (out.lo : ℝ) ≤ Dyadic.scale * x := by
  unfold ftighten at he
  dsimp only at he
  split_ifs at he with hle
  simp only [Option.some.injEq] at he
  subst he
  rw [imax_eq]
  change ((max raw.lo tight.lo : ℤ) : ℝ) ≤ Dyadic.scale * x
  rcases le_total raw.lo tight.lo with h | h
  · rw [max_eq_right h]; exact ht
  · rw [max_eq_left h]; exact hr.1

/-- Fast nonnegative-times-signed Q40 interval product (avoids 4-corner `Int` `min`/`max`). -/
def mulNI (a : NN) (b : Dyadic) : Dyadic :=
  match b.lo, b.hi with
  | .ofNat bl, .ofNat bh => ⟨.ofNat ((a.lo * bl) >>> 40), .ofNat ((a.hi * bh + 1099511627775) >>> 40)⟩
  | .negSucc bl, .negSucc bh =>
    ⟨Int.negOfNat ((a.hi * (bl + 1) + 1099511627775) >>> 40),
     Int.negOfNat ((a.lo * (bh + 1)) >>> 40)⟩
  | .negSucc bl, .ofNat bh =>
    ⟨Int.negOfNat ((a.hi * (bl + 1) + 1099511627775) >>> 40),
     .ofNat ((a.hi * bh + 1099511627775) >>> 40)⟩
  | .ofNat _, .negSucc _ => ⟨0, 0⟩

/-- Pure-`Nat` reciprocal for strictly positive `NN` intervals (`0 < a.lo`). -/
def ninv (a : NN) : NN :=
  ⟨1208925819614629174706176 / a.hi, (1208925819614629174706176 + a.lo - 1) / a.lo⟩

def nmulI (a : NN) (b : NN) : Dyadic := (nmul a b).toI
def nadd3 (a b c : NN) : NN := ⟨a.lo + b.lo + c.lo, a.hi + b.hi + c.hi⟩
def nadd4 (a b c d : NN) : NN := ⟨a.lo + b.lo + c.lo + d.lo, a.hi + b.hi + c.hi + d.hi⟩
def ndivN (a b : NN) : NN := nmul a (ninv b)
def ndivNI (a : Dyadic) (b : NN) : Dyadic := mulNI (ninv b) a
def nsubLo (a b : NN) : ℤ := Int.ofNat a.lo - Int.ofNat b.hi

private lemma nmul_lo_le {u v : Nat} : (((u * v) >>> 40 : Nat) : ℝ) * (S40 : ℝ) ≤ (u : ℝ) * (v : ℝ) := by
  have h : ((u * v) >>> 40) * S40 ≤ u * v := by
    rw [Nat.shiftRight_eq_div_pow, ← S40_eq_pow]; exact Nat.div_mul_le_self _ _
  exact_mod_cast h

private lemma le_nmul_hi {u v : Nat} : (u : ℝ) * (v : ℝ) ≤ (((u * v + 1099511627775) >>> 40 : Nat) : ℝ) * (S40 : ℝ) := by
  have h : u * v ≤ ((u * v + 1099511627775) >>> 40) * S40 := by
    rw [Nat.shiftRight_eq_div_pow, ← S40_eq_pow]; unfold S40; omega
  exact_mod_cast h

private lemma negOfNat_cast (n : Nat) : ((Int.negOfNat n : ℤ) : ℝ) = -(n : ℝ) := by
  cases n with | zero => simp | succ k => simp [Int.negOfNat, Int.negSucc_eq]

lemma mulNI_sound {a : NN} {b : Dyadic} {x y : ℝ} (ha : a.encloses x) (hb : b.encloses y) :
    (mulNI a b).encloses (x * y) := by
  have hS : (Dyadic.scale : ℝ) = (S40 : ℝ) := by norm_num [Dyadic.scale, Dyadic.S, S40]
  have hSpos : (0 : ℝ) < (S40 : ℝ) := by norm_num [S40]
  have he : (Dyadic.scale * x) * (Dyadic.scale * y) = (Dyadic.scale * (x * y)) * S40 := by rw [hS]; ring
  have hle : b.lo ≤ b.hi := by exact_mod_cast (hb.1.trans hb.2)
  have hx0 : 0 ≤ Dyadic.scale * x := (Nat.cast_nonneg a.lo).trans ha.1
  unfold mulNI Dyadic.encloses
  unfold Dyadic.encloses at hb
  cases hl : b.lo with
  | ofNat bl =>
    cases hh : b.hi with
    | ofNat bh =>
      dsimp only
      rw [hl, hh] at hb; simp only [Int.ofNat_eq_natCast, Int.cast_natCast] at hb ⊢
      have h1 := mul_le_mul ha.1 hb.1 (Nat.cast_nonneg _) hx0
      have h2 := mul_le_mul ha.2 hb.2 ((Nat.cast_nonneg _).trans hb.1) (Nat.cast_nonneg _)
      exact ⟨Dyadic.cancelRight hSpos (by rw [← he]; exact nmul_lo_le.trans h1),
             Dyadic.cancelRight hSpos (by rw [← he]; exact h2.trans le_nmul_hi)⟩
    | negSucc bh => rw [hl, hh] at hle; exact absurd hle (by simp [Int.negSucc_eq]; omega)
  | negSucc bl =>
    cases hh : b.hi with
    | negSucc bh =>
      dsimp only
      rw [hl, hh] at hb; simp only [Int.cast_negSucc] at hb
      have hy1 : ((bh + 1 : Nat) : ℝ) ≤ -(Dyadic.scale * y) := by linarith [hb.2]
      have hy2 : -(Dyadic.scale * y) ≤ ((bl + 1 : Nat) : ℝ) := by linarith [hb.1]
      have h1 := mul_le_mul ha.1 hy1 (Nat.cast_nonneg _) hx0
      have h2 := mul_le_mul ha.2 hy2 (by linarith [hy1, (Nat.cast_nonneg (bh + 1) : (0 : ℝ) ≤ ((bh + 1 : Nat) : ℝ))]) (Nat.cast_nonneg _)
      rw [negOfNat_cast, negOfNat_cast]
      exact ⟨Dyadic.cancelRight hSpos (by
        have hlo := le_nmul_hi (u := a.hi) (v := bl + 1); linarith [he, h2, hlo]),
             Dyadic.cancelRight hSpos (by
        have hhi := nmul_lo_le (u := a.lo) (v := bh + 1); linarith [he, h1, hhi])⟩
    | ofNat bh =>
      dsimp only
      rw [hl, hh] at hb; simp only [Int.ofNat_eq_natCast, Int.cast_natCast, Int.cast_negSucc] at hb
      rw [negOfNat_cast, Int.ofNat_eq_natCast, Int.cast_natCast]
      have hlo : -((a.hi : ℝ) * ((bl + 1 : Nat) : ℝ)) ≤ (Dyadic.scale * x) * (Dyadic.scale * y) := by
        have hy : -((bl + 1 : Nat) : ℝ) ≤ Dyadic.scale * y := hb.1
        have := mul_le_mul_of_nonneg_left hy hx0
        have hxa := mul_le_mul_of_nonneg_right ha.2 (Nat.cast_nonneg (bl + 1))
        linarith
      have hhi : (Dyadic.scale * x) * (Dyadic.scale * y) ≤ (a.hi : ℝ) * (bh : ℝ) := by
        have := mul_le_mul_of_nonneg_left hb.2 hx0
        have hxa := mul_le_mul_of_nonneg_right ha.2 (Nat.cast_nonneg bh)
        linarith
      exact ⟨Dyadic.cancelRight hSpos (by
        have := le_nmul_hi (u := a.hi) (v := bl + 1); linarith [he, hlo, this]),
             Dyadic.cancelRight hSpos (by
        have := le_nmul_hi (u := a.hi) (v := bh); linarith [he, hhi, this])⟩

lemma ninv_sound {a : NN} {x : ℝ} (hp : 0 < a.lo) (ha : a.encloses x) :
    (ninv a).encloses x⁻¹ := by
  have hS : (Dyadic.scale : ℝ) = (S40 : ℝ) := by norm_num [Dyadic.scale, Dyadic.S, S40]
  have hSS : (1208925819614629174706176 : ℝ) = Dyadic.scale * Dyadic.scale := by rw [hS]; norm_num [S40]
  have hL : (0 : ℝ) < (a.lo : ℝ) := by exact_mod_cast hp
  have hx0 : 0 < x := pos_of_mul_pos_right (hL.trans_le ha.1) Dyadic.scale_pos.le
  have hH_nat : 0 < a.hi := by
    have : (a.lo : ℝ) ≤ (a.hi : ℝ) := ha.1.trans ha.2
    exact_mod_cast (hL.trans_le this)
  have hH : (0 : ℝ) < (a.hi : ℝ) := by exact_mod_cast hH_nat
  have hloN : (1208925819614629174706176 / a.hi) * a.hi ≤ 1208925819614629174706176 := Nat.div_mul_le_self _ _
  have hhiN : 1208925819614629174706176 ≤ ((1208925819614629174706176 + a.lo - 1) / a.lo) * a.lo := by
    have hq := Nat.div_add_mod (1208925819614629174706176 + a.lo - 1) a.lo
    have hr := Nat.mod_lt (1208925819614629174706176 + a.lo - 1) hp
    rw [mul_comm] at hq
    omega
  have hloR : ((1208925819614629174706176 / a.hi : Nat) : ℝ) * (a.hi : ℝ) ≤ Dyadic.scale * Dyadic.scale := by
    rw [← hSS]; exact_mod_cast hloN
  have hhiR : Dyadic.scale * Dyadic.scale ≤ (((1208925819614629174706176 + a.lo - 1) / a.lo : Nat) : ℝ) * (a.lo : ℝ) := by
    rw [← hSS]; exact_mod_cast hhiN
  have cancel (v : ℝ) : (Dyadic.scale * x⁻¹ * v) * x = Dyadic.scale * v := by field_simp [hx0.ne']
  have h1 : ((1208925819614629174706176 / a.hi : Nat) : ℝ) ≤ Dyadic.scale * x⁻¹ := by
    apply Dyadic.cancelRight hH
    apply Dyadic.cancelRight hx0
    have hmul : (Dyadic.scale * x⁻¹ * (a.hi : ℝ)) * x = Dyadic.scale * (a.hi : ℝ) := cancel _
    rw [hmul]
    have hxle := mul_le_mul_of_nonneg_left ha.2 Dyadic.scale_pos.le
    calc ((1208925819614629174706176 / a.hi : Nat) : ℝ) * (a.hi : ℝ) * x
        ≤ (Dyadic.scale * Dyadic.scale) * x := mul_le_mul_of_nonneg_right hloR hx0.le
      _ = Dyadic.scale * (Dyadic.scale * x) := by ring
      _ ≤ Dyadic.scale * (a.hi : ℝ) := hxle
  have h2 : Dyadic.scale * x⁻¹ ≤ (((1208925819614629174706176 + a.lo - 1) / a.lo : Nat) : ℝ) := by
    apply Dyadic.cancelRight hL
    apply Dyadic.cancelRight hx0
    have hmul : (Dyadic.scale * x⁻¹ * (a.lo : ℝ)) * x = Dyadic.scale * (a.lo : ℝ) := cancel _
    rw [hmul]
    have hxge := mul_le_mul_of_nonneg_left ha.1 Dyadic.scale_pos.le
    calc Dyadic.scale * (a.lo : ℝ)
        ≤ Dyadic.scale * (Dyadic.scale * x) := hxge
      _ = (Dyadic.scale * Dyadic.scale) * x := by ring
      _ ≤ (((1208925819614629174706176 + a.lo - 1) / a.lo : Nat) : ℝ) * (a.lo : ℝ) * x :=
        mul_le_mul_of_nonneg_right hhiR hx0.le
  exact ⟨h1, h2⟩

lemma ndivN_sound {a b : NN} {x y : ℝ} (hp : 0 < b.lo) (ha : a.encloses x) (hb : b.encloses y) :
    (ndivN a b).encloses (x / y) := by
  rw [div_eq_mul_inv]; exact nmul_sound ha (ninv_sound hp hb)

lemma ndivNI_sound {a : Dyadic} {b : NN} {x y : ℝ} (hp : 0 < b.lo) (ha : a.encloses x) (hb : b.encloses y) :
    (ndivNI a b).encloses (x / y) := by
  rw [div_eq_mul_inv, mul_comm]; exact mulNI_sound (ninv_sound hp hb) ha

lemma nadd3_sound {a b c : NN} {x y z : ℝ} (ha : a.encloses x) (hb : b.encloses y) (hc : c.encloses z) :
    (nadd3 a b c).encloses (x + y + z) := by
  exact (nadd_sound (nadd_sound ha hb) hc : (nadd (nadd a b) c).encloses (x + y + z))

lemma nadd4_sound {a b c d : NN} {x y z w : ℝ} (ha : a.encloses x) (hb : b.encloses y)
    (hc : c.encloses z) (hd : d.encloses w) : (nadd4 a b c d).encloses (x + y + z + w) := by
  exact (nadd_sound (nadd3_sound ha hb hc) hd : (nadd (nadd3 a b c) d).encloses (x + y + z + w))

/-- Fast product of an arbitrary Q40 interval with a symmetric interval `[-m, m]`. -/
def mulSym (a : Dyadic) (sm : Nat) : Dyadic :=
  let am := match a.lo, a.hi with
    | .ofNat _, .ofNat h => h
    | .negSucc l, .negSucc _ => l + 1
    | .negSucc l, .ofNat h => nmax (l + 1) h
    | .ofNat _, .negSucc _ => 0
  let p := (am * sm + 1099511627775) >>> 40
  ⟨Int.negOfNat p, .ofNat p⟩

lemma mulSym_sound {a : Dyadic} {sm : Nat} {x s : ℝ}
    (ha : a.encloses x) (hs : (⟨Int.negOfNat sm, .ofNat sm⟩ : Dyadic).encloses s) :
    (mulSym a sm).encloses (x * s) := by
  have hS : (Dyadic.scale : ℝ) = (S40 : ℝ) := by norm_num [Dyadic.scale, Dyadic.S, S40]
  have hSpos : (0 : ℝ) < (S40 : ℝ) := by norm_num [S40]
  have hm := fmag_encloses ha
  have hsabs : |Dyadic.scale * s| ≤ (sm : ℝ) := by
    apply abs_le.mpr
    have h1 := hs.1; have h2 := hs.2; dsimp only at h1 h2
    rw [negOfNat_cast] at h1; rw [Int.ofNat_eq_natCast, Int.cast_natCast] at h2
    exact ⟨h1, h2⟩
  have hprod : |Dyadic.scale * x| * |Dyadic.scale * s| ≤ ((fmag a).hi.toNat : ℝ) * (sm : ℝ) := by
    have ham : |Dyadic.scale * x| ≤ ((fmag a).hi.toNat : ℝ) := by
      have : |Dyadic.scale * x| ≤ ((fmag a).hi : ℝ) := by
        rw [abs_mul, abs_of_pos Dyadic.scale_pos]; exact hm.2
      have hhi : 0 ≤ (fmag a).hi := by
        have := (abs_nonneg (Dyadic.scale * x)).trans this; exact_mod_cast this
      cases hh : (fmag a).hi with
      | ofNat k => rw [hh] at this; simpa using this
      | negSucc k => rw [hh] at hhi; exact absurd hhi (by simp [Int.negSucc_eq]; omega)
    exact mul_le_mul ham hsabs (abs_nonneg _) (Nat.cast_nonneg _)
  have he : |Dyadic.scale * x| * |Dyadic.scale * s| = |Dyadic.scale * (x * s)| * S40 := by
    rw [← abs_mul, show (Dyadic.scale * x) * (Dyadic.scale * s) = (Dyadic.scale * (x * s)) * S40 by rw [hS]; ring,
        abs_mul, abs_of_pos hSpos]
  have heq : (mulSym a sm) = ⟨Int.negOfNat (((fmag a).hi.toNat * sm + 1099511627775) >>> 40),
      .ofNat (((fmag a).hi.toNat * sm + 1099511627775) >>> 40)⟩ := by
    unfold mulSym fmag
    cases a.lo <;> cases a.hi <;> rfl
  rw [heq]
  have hbound : |Dyadic.scale * (x * s)| ≤ ((((fmag a).hi.toNat * sm + 1099511627775) >>> 40 : Nat) : ℝ) := by
    apply Dyadic.cancelRight hSpos
    rw [← he]
    exact hprod.trans le_nmul_hi
  have ⟨hl, hr⟩ := abs_le.mp hbound
  unfold Dyadic.encloses
  rw [negOfNat_cast, Int.ofNat_eq_natCast, Int.cast_natCast]
  exact ⟨hl, hr⟩

end FastOps
end Sphere.Proofs.M721Work
