import SphereWork.M728.Trig256
import SphereWork.M728.HighIntervalOps
import SphereWork.M728.HighBridge

/-! Kernel-fast Q40 interval operations for `M728` using `Nat.mul`,
`Nat.shiftRight`, `Nat.ble`, and `NN` power loops, avoiding `Min`/`Max`
typeclass dispatch and `Int.ediv` inside `decide +kernel`. Every op is
proved equal to (or sound against) the existing `DInterval` / `Trig256` API. -/
namespace Sphere.Proofs.M728Work

open DInterval

namespace Fast728

def S40 : Nat := 1099511627776
lemma S40_eq_pow : S40 = 2 ^ 40 := by norm_num [S40]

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
    if n.ble 1099511627774 then .ofNat 0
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

def fadd (A B : DInterval) : DInterval := ⟨A.lo + B.lo, A.hi + B.hi⟩
def fneg (A : DInterval) : DInterval := ⟨-A.hi, -A.lo⟩
def fsub (A B : DInterval) : DInterval := ⟨A.lo - B.hi, A.hi - B.lo⟩
def fclip (A B : DInterval) : DInterval := ⟨imax A.lo B.lo, imin A.hi B.hi⟩
def fnonneg (A : DInterval) : DInterval := ⟨imax A.lo 0, A.hi⟩
def fmul (A B : DInterval) : DInterval :=
  let p0 := imul A.lo B.lo
  let p1 := imul A.lo B.hi
  let p2 := imul A.hi B.lo
  let p3 := imul A.hi B.hi
  ⟨fl40 (imin (imin p0 p1) (imin p2 p3)), cl40 (imax (imax p0 p1) (imax p2 p3))⟩
def fabs (A : DInterval) : DInterval :=
  match A.lo, A.hi with
  | .ofNat l, .ofNat h => ⟨.ofNat l, .ofNat h⟩
  | .negSucc l, .negSucc h => ⟨.ofNat (h + 1), .ofNat (l + 1)⟩
  | .negSucc l, .ofNat h => ⟨.ofNat 0, .ofNat (nmax (l + 1) h)⟩
  | .ofNat _, .negSucc _ => ⟨0, 0⟩
def fsq (A : DInterval) : DInterval :=
  let x := match A.lo, A.hi with
    | .ofNat l, .ofNat h => (l, h)
    | .negSucc l, .negSucc h => (h + 1, l + 1)
    | .negSucc l, .ofNat h => (0, nmax (l + 1) h)
    | .ofNat _, .negSucc _ => (0, 0)
  ⟨.ofNat ((x.1 * x.1) >>> 40), .ofNat ((x.2 * x.2 + 1099511627775) >>> 40)⟩
def ftimesInt (A : DInterval) (k : ℤ) : DInterval :=
  if 0 ≤ k then ⟨imul A.lo k, imul A.hi k⟩ else ⟨imul A.hi k, imul A.lo k⟩
def fdiv2 (A : DInterval) : DInterval :=
  ⟨match A.lo with | .ofNat n => .ofNat (n >>> 1) | .negSucc n => .negSucc (n >>> 1),
   match A.hi with
   | .ofNat n => .ofNat ((n + 1) >>> 1)
   | .negSucc n => if n == 0 then .ofNat 0 else .negSucc ((n - 1) >>> 1)⟩

structure NN where
  lo : Nat
  hi : Nat

def nadd (a b : NN) : NN := ⟨a.lo + b.lo, a.hi + b.hi⟩
def nmul (a b : NN) : NN := ⟨(a.lo * b.lo) >>> 40, (a.hi * b.hi + 1099511627775) >>> 40⟩
def npowBin (acc base : NN) : Nat → Nat → NN
  | 0, _ => acc
  | _ + 1, 0 => acc
  | fuel + 1, n =>
    npowBin (if n % 2 == 1 then nmul acc base else acc) (nmul base base) fuel (n >>> 1)
def fpow (A : DInterval) (n : Nat) : DInterval :=
  let p := npowBin ⟨1099511627776, 1099511627776⟩ ⟨A.lo.toNat, A.hi.toNat⟩ 8 n
  ⟨.ofNat p.lo, .ofNat p.hi⟩

def fnormEdge (T : DInterval) : DInterval :=
  fnonneg (fmul ⟨824633720832, 824633720832⟩ (fadd ⟨1099511627776, 1099511627776⟩ (fclip T ⟨-1099511627776, 1099511627776⟩)))

def fcp256 (x : ℤ) : DInterval :=
  let xc := imax 0 (imin 1099511627776 x)
  let j := nmin 256 (((xc + 2147483648).toNat) >>> 32)
  let d := xc - .ofNat (j * 4294967296)
  let u := fmul piBounds ⟨d, d⟩
  let u2 := fsq u
  let u3 := fmul u2 u
  let cu : DInterval := ⟨imax (-1099511627776) (1099511627776 - ((u2.hi + 1) / 2)),
                         imin 1099511627776 (1099511627776 - (u2.lo / 2) + 66)⟩
  let su : DInterval :=
    if 0 ≤ d then ⟨u.lo - ((u3.hi + 5) / 6), u.hi⟩
    else ⟨u.lo, u.hi - (u3.lo / 6)⟩
  fclip (fsub (fmul (cosKnot j) cu) (fmul (sinKnot j) su)) ⟨-1099511627776, 1099511627776⟩

def fcos256 (A : DInterval) : DInterval := ⟨(fcp256 A.hi).lo, (fcp256 A.lo).hi⟩
def fsin256 (A : DInterval) : DInterval := fcos256 (fabs (fsub A ⟨549755813888, 549755813888⟩))
def fcosPt (x : ℤ) : DInterval := fcp256 x
def fsinPt (x : ℤ) : DInterval :=
  let d := x - 549755813888
  fcp256 (if 0 ≤ d then d else -d)
def fcxy256 (A : DInterval) : DInterval :=
  if A.hi ≤ 1099511627776 then fcos256 A
  else if 1099511627776 ≤ A.lo then fcos256 (fsub ⟨2199023255552, 2199023255552⟩ A)
  else ⟨-1099511627776, imax (fcp256 A.lo).hi (fcp256 (2199023255552 - A.hi)).hi⟩
def fsy256 (A : DInterval) : DInterval :=
  if A.hi ≤ 1099511627776 then fsin256 A
  else if 1099511627776 ≤ A.lo then fneg (fsin256 (fsub ⟨2199023255552, 2199023255552⟩ A))
  else ⟨-1099511627776, 1099511627776⟩

-- Soundness proofs matching M721/FastOps.lean exactly!
lemma nmin_eq (a b : Nat) : nmin a b = min a b := by
  unfold nmin
  by_cases h : a ≤ b
  · simp [Nat.ble_eq.mpr h, min_eq_left h]
  · have hb : Nat.ble a b = false := by cases hc : Nat.ble a b; rfl; exact absurd (Nat.ble_eq.mp hc) h
    simp [hb, min_eq_right (le_of_not_ge h)]

lemma nmax_eq (a b : Nat) : nmax a b = max a b := by
  unfold nmax
  by_cases h : a ≤ b
  · simp [Nat.ble_eq.mpr h, max_eq_right h]
  · have hb : Nat.ble a b = false := by cases hc : Nat.ble a b; rfl; exact absurd (Nat.ble_eq.mp hc) h
    simp [hb, max_eq_left (le_of_not_ge h)]

lemma imin_eq (a b : ℤ) : imin a b = min a b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      unfold imin
      by_cases h : m ≤ n
      · simp [Nat.ble_eq.mpr h, min_eq_left (Int.ofNat_le.mpr h)]
      · have hb : Nat.ble m n = false := by cases hc : Nat.ble m n; rfl; exact absurd (Nat.ble_eq.mp hc) h
        simp [hb, min_eq_right (Int.ofNat_le.mpr (Nat.le_of_not_le h))]
    | negSucc n => exact (min_eq_right (le_trans (Int.negSucc_le_zero n) (Int.natCast_nonneg m))).symm
  | negSucc m =>
    cases b with
    | ofNat n => exact (min_eq_left (le_trans (Int.negSucc_le_zero m) (Int.natCast_nonneg n))).symm
    | negSucc n =>
      unfold imin
      by_cases h : m ≤ n
      · simp [Nat.ble_eq.mpr h, min_eq_right (by simp only [Int.negSucc_eq]; omega : Int.negSucc n ≤ Int.negSucc m)]
      · have hb : Nat.ble m n = false := by cases hc : Nat.ble m n; rfl; exact absurd (Nat.ble_eq.mp hc) h
        simp [hb, min_eq_left (by simp only [Int.negSucc_eq]; omega : Int.negSucc m ≤ Int.negSucc n)]

lemma imax_eq (a b : ℤ) : imax a b = max a b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      unfold imax
      by_cases h : m ≤ n
      · simp [Nat.ble_eq.mpr h, max_eq_right (Int.ofNat_le.mpr h)]
      · have hb : Nat.ble m n = false := by cases hc : Nat.ble m n; rfl; exact absurd (Nat.ble_eq.mp hc) h
        simp [hb, max_eq_left (Int.ofNat_le.mpr (Nat.le_of_not_le h))]
    | negSucc n => exact (max_eq_left (le_trans (Int.negSucc_le_zero n) (Int.natCast_nonneg m))).symm
  | negSucc m =>
    cases b with
    | ofNat n => exact (max_eq_right (le_trans (Int.negSucc_le_zero m) (Int.natCast_nonneg n))).symm
    | negSucc n =>
      unfold imax
      by_cases h : m ≤ n
      · simp [Nat.ble_eq.mpr h, max_eq_left (by simp only [Int.negSucc_eq]; omega : Int.negSucc n ≤ Int.negSucc m)]
      · have hb : Nat.ble m n = false := by cases hc : Nat.ble m n; rfl; exact absurd (Nat.ble_eq.mp hc) h
        simp [hb, max_eq_right (by simp only [Int.negSucc_eq]; omega : Int.negSucc m ≤ Int.negSucc n)]

lemma imul_eq (a b : ℤ) : imul a b = a * b := by cases a <;> cases b <;> rfl

lemma fl40_eq (x : ℤ) : fl40 x = down x grid := by
  unfold fl40 down
  have hS : grid = (S40 : ℤ) := rfl
  rw [hS]
  cases x with
  | ofNat n =>
    dsimp only; rw [Nat.shiftRight_eq_div_pow, ← S40_eq_pow]; rfl
  | negSucc n =>
    dsimp only; rw [Nat.shiftRight_eq_div_pow, ← S40_eq_pow]
    have hq := Nat.div_add_mod n S40
    have hr := Nat.mod_lt n (by norm_num [S40] : 0 < S40)
    have h1 := Int.ediv_mul_add_emod (Int.negSucc n) (S40 : ℤ)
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
      rw [mul_comm]; have : Int.negSucc n = -(↑n + 1) := Int.negSucc_eq n; linarith [h1, this]
    have hdiff : (S40 : ℤ) * (-(↑(n / S40) + 1) - Int.negSucc n / (S40 : ℤ)) =
        Int.negSucc n % (S40 : ℤ) - ((S40 : ℤ) - 1 - ((n % S40 : Nat) : ℤ)) := by linarith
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

lemma cl40_eq (x : ℤ) : cl40 x = up x grid := by
  have hce : up x grid = -fl40 (-x) := by rw [fl40_eq]; rfl
  rw [hce]; cases x with | ofNat n => exact cl40_ofNat n | negSucc n => exact cl40_negSucc n

lemma fadd_eq (A B : DInterval) : fadd A B = add A B := rfl
lemma fneg_eq (A : DInterval) : fneg A = neg A := rfl
lemma fsub_eq (A B : DInterval) : fsub A B = sub A B := by
  unfold fsub sub add neg; simp only [sub_eq_add_neg]
lemma fclip_eq (A B : DInterval) : fclip A B = clip A B := by
  unfold fclip clip; rw [imax_eq, imin_eq]
lemma fnonneg_eq (A : DInterval) : fnonneg A = nonnegI A := by
  unfold fnonneg nonnegI; rw [imax_eq]
lemma fmul_eq (A B : DInterval) : fmul A B = mul A B := by
  unfold fmul mul lowCorner highCorner; simp only [imul_eq, imin_eq, imax_eq, fl40_eq, cl40_eq]
lemma ftimesInt_eq (A : DInterval) (k : ℤ) : ftimesInt A k = timesInt A k := by
  unfold ftimesInt timesInt; simp only [imul_eq]

lemma fsq_sound {A : DInterval} {x : ℝ} (hA : Contains A x) : Contains (fsq A) (x ^ 2) := by
  have hS : (grid : ℝ) = (S40 : ℝ) := by norm_num [grid, S40]
  have hSpos : (0 : ℝ) < (S40 : ℝ) := by norm_num [S40]
  have hab : A.lo ≤ A.hi := by exact_mod_cast (hA.1.trans hA.2)
  have hbounds : ∃ p : Nat × Nat,
      (p.1 : ℝ) ≤ |(grid : ℝ) * x| ∧ |(grid : ℝ) * x| ≤ (p.2 : ℝ) ∧
      fsq A = ⟨.ofNat ((p.1 * p.1) >>> 40), .ofNat ((p.2 * p.2 + 1099511627775) >>> 40)⟩ := by
    cases hl : A.lo with
    | ofNat l =>
      cases hh : A.hi with
      | ofNat h =>
        refine ⟨(l, h), ?_, ?_, by simp [fsq, hl, hh]⟩
        · change (l : ℝ) ≤ |(grid : ℝ) * x|
          have ha := hA.1; rw [hl] at ha; simp only [Int.ofNat_eq_natCast, Int.cast_natCast] at ha
          rw [abs_of_nonneg ((Nat.cast_nonneg l).trans ha)]; exact ha
        · have ha := hA.1; have hb := hA.2; rw [hl] at ha; rw [hh] at hb
          simp only [Int.ofNat_eq_natCast, Int.cast_natCast] at ha hb
          rw [abs_of_nonneg ((Nat.cast_nonneg l).trans ha)]; exact hb
      | negSucc h => rw [hl, hh] at hab; exact absurd hab (by simp only [Int.negSucc_eq, Int.ofNat_eq_natCast]; omega)
    | negSucc l =>
      cases hh : A.hi with
      | ofNat h =>
        refine ⟨(0, max (l + 1) h), by dsimp only; simp only [Nat.cast_zero, abs_nonneg], ?_, by simp [fsq, hl, hh, nmax_eq]⟩
        have ha := hA.1; have hb := hA.2; rw [hl] at ha; rw [hh] at hb
        simp only [Int.ofNat_eq_natCast, Int.cast_natCast, Int.cast_negSucc] at ha hb
        have h1 : ((l + 1 : Nat) : ℝ) ≤ ((max (l + 1) h : Nat) : ℝ) := by exact_mod_cast le_max_left _ _
        have h2 : (h : ℝ) ≤ ((max (l + 1) h : Nat) : ℝ) := by exact_mod_cast le_max_right _ _
        apply abs_le.mpr; constructor <;> linarith
      | negSucc h =>
        refine ⟨(h + 1, l + 1), ?_, ?_, by simp [fsq, hl, hh]⟩
        · have hb := hA.2; rw [hh] at hb; simp only [Int.cast_negSucc] at hb
          rw [abs_of_nonpos (by linarith [hb, (Nat.cast_nonneg (h + 1) : (0 : ℝ) ≤ ((h + 1 : Nat) : ℝ))])]; linarith
        · have ha := hA.1; have hb := hA.2; rw [hl] at ha; rw [hh] at hb
          simp only [Int.cast_negSucc] at ha hb
          rw [abs_of_nonpos (by linarith [hb, (Nat.cast_nonneg (h + 1) : (0 : ℝ) ≤ ((h + 1 : Nat) : ℝ))])]; linarith
  obtain ⟨p, hp1, hp2, hEq⟩ := hbounds
  rw [hEq]
  have h1 := pow_le_pow_left₀ (Nat.cast_nonneg p.1) hp1 2
  have h2 := pow_le_pow_left₀ (abs_nonneg _) hp2 2
  rw [sq_abs] at h1 h2
  have hloN : ((p.1 * p.1) >>> 40) * S40 ≤ p.1 * p.1 := by
    rw [Nat.shiftRight_eq_div_pow, ← S40_eq_pow]; exact Nat.div_mul_le_self _ _
  have hhiN : p.2 * p.2 ≤ ((p.2 * p.2 + 1099511627775) >>> 40) * S40 := by
    rw [Nat.shiftRight_eq_div_pow, ← S40_eq_pow]; unfold S40; omega
  have hloR : (((p.1 * p.1) >>> 40 : Nat) : ℝ) * S40 ≤ (p.1 : ℝ) ^ 2 := by rw [sq]; exact_mod_cast hloN
  have hhiR : (p.2 : ℝ) ^ 2 ≤ (((p.2 * p.2 + 1099511627775) >>> 40 : Nat) : ℝ) * S40 := by rw [sq]; exact_mod_cast hhiN
  have he : ((grid : ℝ) * x) ^ 2 = ((grid : ℝ) * x ^ 2) * S40 := by rw [hS]; ring
  constructor
  · exact (mul_le_mul_iff_left₀ hSpos).mp (by rw [← he]; exact hloR.trans h1)
  · exact (mul_le_mul_iff_left₀ hSpos).mp (by rw [← he]; exact h2.trans hhiR)

lemma fabs_sound {A : DInterval} {x : ℝ} (hA : Contains A x) : Contains (fabs A) |x| := by
  have hab : A.lo ≤ A.hi := by exact_mod_cast (hA.1.trans hA.2)
  unfold fabs
  cases hl : A.lo with
  | ofNat l =>
    cases hh : A.hi with
    | ofNat h =>
      have ha := hA.1; have hb := hA.2; rw [hl] at ha; rw [hh] at hb
      simp only [Int.ofNat_eq_natCast, Int.cast_natCast] at ha hb
      have hnn : 0 ≤ (grid : ℝ) * x := (Nat.cast_nonneg l).trans ha
      have hgx : (grid : ℝ) * |x| = (grid : ℝ) * x := by
        conv_lhs => rw [← abs_of_pos cast_grid_pos, ← abs_mul, abs_of_nonneg hnn]
      unfold Contains; rw [hgx]; exact ⟨by simpa using ha, by simpa using hb⟩
    | negSucc h => rw [hl, hh] at hab; exact absurd hab (by simp only [Int.negSucc_eq, Int.ofNat_eq_natCast]; omega)
  | negSucc l =>
    cases hh : A.hi with
    | ofNat h =>
      have ha := hA.1; have hb := hA.2; rw [hl] at ha; rw [hh] at hb
      simp only [Int.ofNat_eq_natCast, Int.cast_natCast, Int.cast_negSucc] at ha hb
      dsimp only
      rw [nmax_eq]
      have hgx : (grid : ℝ) * |x| = |(grid : ℝ) * x| := by rw [abs_mul, abs_of_pos cast_grid_pos]
      unfold Contains; rw [hgx]
      have h1 : ((l + 1 : Nat) : ℝ) ≤ ((max (l + 1) h : Nat) : ℝ) := by exact_mod_cast le_max_left (l + 1) h
      have h2 : (h : ℝ) ≤ ((max (l + 1) h : Nat) : ℝ) := by exact_mod_cast le_max_right (l + 1) h
      refine ⟨by change ((0 : Nat) : ℝ) ≤ _; simp only [Nat.cast_zero]; exact abs_nonneg _, ?_⟩
      change |(grid : ℝ) * x| ≤ ((max (l + 1) h : Nat) : ℝ)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    | negSucc h =>
      have ha := hA.1; have hb := hA.2; rw [hl] at ha; rw [hh] at hb
      simp only [Int.cast_negSucc] at ha hb
      have hnp : (grid : ℝ) * x ≤ 0 := by linarith [hb, (Nat.cast_nonneg (h + 1) : (0 : ℝ) ≤ ((h + 1 : Nat) : ℝ))]
      have hgx : (grid : ℝ) * |x| = -((grid : ℝ) * x) := by
        conv_lhs => rw [← abs_of_pos cast_grid_pos, ← abs_mul, abs_of_nonpos hnp]
      unfold Contains; rw [hgx]; exact ⟨by simpa using (by linarith : ((h + 1 : Nat) : ℝ) ≤ -((grid : ℝ) * x)),
        by simpa using (by linarith : -((grid : ℝ) * x) ≤ ((l + 1 : Nat) : ℝ))⟩

lemma fdiv2_sound {A : DInterval} {x : ℝ} (hA : Contains A x) : Contains (fdiv2 A) (x / 2) := by
  have hlo : (fdiv2 A).lo = down A.lo 2 := by
    unfold fdiv2 down
    cases A.lo with
    | ofNat n => dsimp only; rw [Nat.shiftRight_eq_div_pow]; rfl
    | negSucc n =>
      dsimp only; rw [Nat.shiftRight_eq_div_pow]
      have hq := Nat.div_add_mod n 2
      have hr := Nat.mod_lt n (by decide : 0 < 2)
      have h1 := Int.ediv_mul_add_emod (Int.negSucc n) 2
      have h2 := Int.emod_nonneg (Int.negSucc n) (by decide : (2 : ℤ) ≠ 0)
      have h3 := Int.emod_lt_of_pos (Int.negSucc n) (by decide : (0 : ℤ) < 2)
      rw [Int.negSucc_eq] at h1 ⊢; omega
  have hhi : (fdiv2 A).hi = up A.hi 2 := by
    unfold fdiv2 up down
    cases A.hi with
    | ofNat n =>
      dsimp only; rw [Nat.shiftRight_eq_div_pow]
      cases n with
      | zero => rfl
      | succ k =>
        change Int.ofNat ((k + 1 + 1) / 2) = -Int.negSucc (k / 2)
        simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
    | negSucc n =>
      dsimp only
      have : -Int.negSucc n = Int.ofNat (n + 1) := by simp [Int.negSucc_eq]
      rw [this]
      cases n with
      | zero => decide
      | succ k =>
        change Int.negSucc (k >>> 1) = -Int.ofNat ((k + 2) / 2)
        rw [Nat.shiftRight_eq_div_pow]; simp only [Int.negSucc_eq, Int.ofNat_eq_natCast]; omega
  have he : fdiv2 A = divInt A 2 := by
    cases hd : fdiv2 A with
    | mk l h =>
      have l1 : l = down A.lo 2 := by simpa [hd] using hlo
      have h1 : h = up A.hi 2 := by simpa [hd] using hhi
      subst l1; subst h1; rfl
  rw [he]
  simpa only [Int.cast_ofNat] using contains_divInt hA (by decide : (0 : ℤ) < 2)

lemma nmul_sound {a b : NN} {x y : ℝ}
    (ha : (a.lo : ℝ) ≤ (grid : ℝ) * x ∧ (grid : ℝ) * x ≤ (a.hi : ℝ))
    (hb : (b.lo : ℝ) ≤ (grid : ℝ) * y ∧ (grid : ℝ) * y ≤ (b.hi : ℝ)) :
    ((nmul a b).lo : ℝ) ≤ (grid : ℝ) * (x * y) ∧ (grid : ℝ) * (x * y) ≤ ((nmul a b).hi : ℝ) := by
  have hS : (grid : ℝ) = (S40 : ℝ) := by norm_num [grid, S40]
  have hSpos : (0 : ℝ) < (S40 : ℝ) := by norm_num [S40]
  have hloN : ((a.lo * b.lo) >>> 40) * S40 ≤ a.lo * b.lo := by
    rw [Nat.shiftRight_eq_div_pow, ← S40_eq_pow]; exact Nat.div_mul_le_self _ _
  have hhiN : a.hi * b.hi ≤ ((a.hi * b.hi + 1099511627775) >>> 40) * S40 := by
    rw [Nat.shiftRight_eq_div_pow, ← S40_eq_pow]; unfold S40; omega
  have h1 : (((a.lo * b.lo) >>> 40 : Nat) : ℝ) * S40 ≤ (a.lo : ℝ) * (b.lo : ℝ) := by exact_mod_cast hloN
  have h2 : (a.hi : ℝ) * (b.hi : ℝ) ≤ (((a.hi * b.hi + 1099511627775) >>> 40 : Nat) : ℝ) * S40 := by exact_mod_cast hhiN
  have hL := mul_le_mul ha.1 hb.1 (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans ha.1)
  have hH := mul_le_mul ha.2 hb.2 ((Nat.cast_nonneg _).trans hb.1) (Nat.cast_nonneg _)
  have he : ((grid : ℝ) * x) * ((grid : ℝ) * y) = ((grid : ℝ) * (x * y)) * S40 := by rw [hS]; ring
  exact ⟨(mul_le_mul_iff_left₀ hSpos).mp (by rw [← he]; exact h1.trans hL),
         (mul_le_mul_iff_left₀ hSpos).mp (by rw [← he]; exact hH.trans h2)⟩

lemma npowBin_sound (fuel n : Nat) (hn : n < 2 ^ fuel)
    {acc base : NN} {u v : ℝ}
    (hu : (acc.lo : ℝ) ≤ (grid : ℝ) * u ∧ (grid : ℝ) * u ≤ (acc.hi : ℝ))
    (hv : (base.lo : ℝ) ≤ (grid : ℝ) * v ∧ (grid : ℝ) * v ≤ (base.hi : ℝ)) :
    ((npowBin acc base fuel n).lo : ℝ) ≤ (grid : ℝ) * (u * v ^ n) ∧
      (grid : ℝ) * (u * v ^ n) ≤ ((npowBin acc base fuel n).hi : ℝ) := by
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
      · simp only [ho, ↓reduceIte]
        have hmod : (k + 1) % 2 = 1 := beq_iff_eq.mp ho
        rw [hdec, hmod, pow_one]
        have hsub := ih (n := (k + 1) >>> 1) hk (acc := nmul acc base) (base := nmul base base)
          (u := u * v) (v := v * v) (nmul_sound hu hv) (nmul_sound hv hv)
        have hEq : (grid : ℝ) * (u * (v * (v * v) ^ ((k + 1) >>> 1))) =
            (grid : ℝ) * (u * v * (v * v) ^ ((k + 1) >>> 1)) := by ring
        rw [hEq]; exact hsub
      · simp only [ho, Bool.false_eq_true, ↓reduceIte]
        have hmod : (k + 1) % 2 = 0 := by have : (k + 1) % 2 ≠ 1 := fun h => ho (beq_iff_eq.mpr h); omega
        rw [hdec, hmod, pow_zero, one_mul]
        exact ih ((k + 1) >>> 1) hk hu (nmul_sound hv hv)

lemma fpow_sound {A : DInterval} {x : ℝ} (hA : Contains A x) (hx0 : 0 ≤ x) {n : Nat} (hn : n < 256) :
    Contains (fpow A n) (x ^ n) := by
  have hb : ((A.lo.toNat : Nat) : ℝ) ≤ (grid : ℝ) * x ∧ (grid : ℝ) * x ≤ ((A.hi.toNat : Nat) : ℝ) := by
    have hsx : 0 ≤ (grid : ℝ) * x := mul_nonneg cast_grid_pos.le hx0
    have hhi : 0 ≤ A.hi := by exact_mod_cast (hsx.trans hA.2)
    constructor
    · cases hl : A.lo with
      | ofNat l => have h1 := hA.1; rw [hl] at h1; simpa using h1
      | negSucc l => simpa using hsx
    · cases hh : A.hi with
      | ofNat h => have h2 := hA.2; rw [hh] at h2; simpa using h2
      | negSucc h => rw [hh] at hhi; exact absurd hhi (by simp only [Int.negSucc_eq]; omega)
  have hone : ((1099511627776 : Nat) : ℝ) ≤ (grid : ℝ) * 1 ∧ (grid : ℝ) * 1 ≤ ((1099511627776 : Nat) : ℝ) := by
    norm_num [grid]
  have h := npowBin_sound 8 n (by omega : n < 2 ^ 8)
    (acc := ⟨1099511627776, 1099511627776⟩) (base := ⟨A.lo.toNat, A.hi.toNat⟩) (u := 1) (v := x)
    hone hb
  simpa [fpow, one_mul, Contains] using h

lemma fnormEdge_sound {T : DInterval} {t : ℝ} (ht : Contains T t) (hb : -1 ≤ t ∧ t ≤ 1) :
    Contains (fnormEdge T) (Sphere.Work.M728.normalizedEdge t) := by
  unfold fnormEdge
  rw [fnonneg_eq, fmul_eq, fadd_eq, fclip_eq]
  apply contains_nonnegI
  · have h34 : Contains ⟨824633720832, 824633720832⟩ ((3 : ℝ) / 4) := by
      unfold Contains; norm_num [grid]
    have h1 : Contains (⟨1099511627776, 1099511627776⟩ : DInterval) 1 := by
      unfold Contains; norm_num [grid]
    have hu : Contains (⟨-1099511627776, 1099511627776⟩ : DInterval) t := contains_unitI hb
    exact contains_mul h34 (contains_add h1 (contains_clip ht hu))
  · unfold Sphere.Work.M728.normalizedEdge; linarith [hb.1]

lemma fcp256_sound {x : ℤ} (hx0 : 0 ≤ x) (hx1 : x ≤ grid) :
    Contains (fcp256 x) (angularCos ((x : ℝ) / (grid : ℝ))) := by
  have hS : (grid : ℤ) = 1099511627776 := rfl
  have hxc : imax 0 (imin 1099511627776 x) = x := by
    rw [imax_eq, imin_eq, min_eq_right (by simpa [hS] using hx1), max_eq_right hx0]
  unfold fcp256
  dsimp only
  rw [hxc, nmin_eq]
  let j := min 256 (((x + 2147483648).toNat) >>> 32)
  let d := x - .ofNat (j * 4294967296)
  have hj256 : j ≤ 256 := Nat.min_le_left _ _
  have hd_bound : -2147483648 ≤ d ∧ d ≤ 2147483648 := by
    have hj_eq : j = min 256 ((x + 2147483648) / step256).toNat := by
      dsimp only [j]
      rw [Nat.shiftRight_eq_div_pow]
      have hst : step256 = Int.ofNat (2 ^ 32) := by norm_num [step256]
      have hnn : 0 ≤ x + 2147483648 := by omega
      cases hx_eq : x + 2147483648 with
      | ofNat m =>
        change min 256 (m / 2 ^ 32) = min 256 (Int.ofNat m / step256).toNat
        rw [hst]; rfl
      | negSucc m => rw [hx_eq] at hnn; exact absurd hnn (by simp [Int.negSucc_eq]; omega)
    have hdx : d = x - (j : ℤ) * step256 := by
      dsimp only [d]; unfold step256; simp only [Int.ofNat_eq_natCast, Nat.cast_mul]; ring
    rw [hdx, hj_eq]
    unfold step256; unfold grid at hx1; omega
  have hd_eq : Contains ⟨d, d⟩ ((d : ℝ) / (grid : ℝ)) := contains_singleton d
  have hu : Contains (fmul piBounds ⟨d, d⟩) (Real.pi * ((d : ℝ) / (grid : ℝ))) := by
    rw [fmul_eq]; exact contains_mul pi_bounds_sound hd_eq
  set ur : ℝ := Real.pi * ((d : ℝ) / (grid : ℝ))
  have hu2 := fsq_sound hu
  have hu3 : Contains (fmul (fsq (fmul piBounds ⟨d, d⟩)) (fmul piBounds ⟨d, d⟩)) (ur ^ 3) := by
    rw [fmul_eq]
    simpa [show ur ^ 2 * ur = ur ^ 3 by ring] using contains_mul hu2 hu
  have hgridR : (grid : ℝ) = 1099511627776 := by norm_num [grid]
  have hd_abs : |(d : ℝ) / (grid : ℝ)| ≤ 1 / 512 := by
    rw [abs_div, abs_of_pos cast_grid_pos, div_le_iff₀ cast_grid_pos, hgridR]
    have h1 : (-2147483648 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_bound.1
    have h2 : (d : ℝ) ≤ 2147483648 := by exact_mod_cast hd_bound.2
    rw [abs_le]; constructor <;> linarith
  have hur_abs : |ur| ≤ Real.pi / 512 := by
    change |Real.pi * ((d : ℝ) / (grid : ℝ))| ≤ _
    rw [abs_mul, abs_of_pos Real.pi_pos]
    linarith [mul_le_mul_of_nonneg_left hd_abs Real.pi_pos.le]
  have hc_err : (grid : ℝ) * (ur ^ 4 / 24) ≤ 66 := by
    have h1 : |ur| ≤ (3.15 : ℝ) / 512 := hur_abs.trans (by linarith [Real.pi_lt_d2])
    have h4 : ur ^ 4 ≤ ((3.15 : ℝ) / 512) ^ 4 := by
      have := pow_le_pow_left₀ (abs_nonneg ur) h1 4
      rwa [show |ur| ^ 4 = ur ^ 4 by rw [show (4 : Nat) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]] at this
    rw [hgridR]; nlinarith [h4]
  have hcu : Contains ⟨imax (-1099511627776) (1099511627776 - ((fsq (fmul piBounds ⟨d, d⟩)).hi + 1) / 2),
      imin 1099511627776 (1099511627776 - (fsq (fmul piBounds ⟨d, d⟩)).lo / 2 + 66)⟩ (Real.cos ur) := by
    let U2 := fsq (fmul piBounds ⟨d, d⟩)
    have hup : (U2.hi : ℝ) ≤ (((U2.hi + 1) / 2 : ℤ) : ℝ) * 2 := by
      exact_mod_cast (by omega : U2.hi ≤ ((U2.hi + 1) / 2) * 2)
    have hdn : ((U2.lo / 2 : ℤ) : ℝ) * 2 ≤ (U2.lo : ℝ) := by
      exact_mod_cast Int.ediv_mul_le U2.lo (by decide : (2 : ℤ) ≠ 0)
    have hml := mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos (x := ur)) cast_grid_pos.le
    have hmr := mul_le_mul_of_nonneg_left (cos_le_taylor4_pub ur) cast_grid_pos.le
    have hcos_lo : -(grid : ℝ) ≤ (grid : ℝ) * Real.cos ur := by
      simpa using mul_le_mul_of_nonneg_left (Real.neg_one_le_cos ur) cast_grid_pos.le
    have hcos_hi : (grid : ℝ) * Real.cos ur ≤ (grid : ℝ) := by
      simpa using mul_le_mul_of_nonneg_left (Real.cos_le_one ur) cast_grid_pos.le
    rw [imax_eq, imin_eq]
    change ((max (-grid) (grid - (U2.hi + 1) / 2) : ℤ) : ℝ) ≤ (grid : ℝ) * Real.cos ur ∧
      (grid : ℝ) * Real.cos ur ≤ ((min grid (grid - U2.lo / 2 + 66) : ℤ) : ℝ)
    constructor
    · rcases le_total (-grid) (grid - (U2.hi + 1) / 2) with h | h
      · rw [max_eq_right h]; push_cast; linarith [hu2.2]
      · rw [max_eq_left h]; push_cast; exact hcos_lo
    · rcases le_total grid (grid - U2.lo / 2 + 66) with h | h
      · rw [min_eq_left h]; exact hcos_hi
      · rw [min_eq_right h]; push_cast; linarith [hu2.1]
  have hsu : Contains (if 0 ≤ d then
        ⟨(fmul piBounds ⟨d, d⟩).lo - ((fmul (fsq (fmul piBounds ⟨d, d⟩)) (fmul piBounds ⟨d, d⟩)).hi + 5) / 6,
         (fmul piBounds ⟨d, d⟩).hi⟩
      else
        ⟨(fmul piBounds ⟨d, d⟩).lo,
         (fmul piBounds ⟨d, d⟩).hi - (fmul (fsq (fmul piBounds ⟨d, d⟩)) (fmul piBounds ⟨d, d⟩)).lo / 6⟩) (Real.sin ur) := by
    let U := fmul piBounds ⟨d, d⟩
    let U3 := fmul (fsq U) U
    split_ifs with hd0
    · have h0 : 0 ≤ ur := mul_nonneg Real.pi_pos.le (div_nonneg (by exact_mod_cast hd0) cast_grid_pos.le)
      have hup : (U3.hi : ℝ) ≤ (((U3.hi + 5) / 6 : ℤ) : ℝ) * 6 := by
        exact_mod_cast (by omega : U3.hi ≤ ((U3.hi + 5) / 6) * 6)
      have hsl := mul_le_mul_of_nonneg_left (sin_ge_sub_cube_div_six_pub h0) cast_grid_pos.le
      have hsr := mul_le_mul_of_nonneg_left (Real.sin_le h0) cast_grid_pos.le
      change ((U.lo - (U3.hi + 5) / 6 : ℤ) : ℝ) ≤ (grid : ℝ) * Real.sin ur ∧ (grid : ℝ) * Real.sin ur ≤ (U.hi : ℝ)
      push_cast; constructor <;> linarith [hu.1, hu.2, hu3.2]
    · have h0 : 0 ≤ -ur := by
        have : (d : ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge hd0
        have : ur ≤ 0 := mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le (div_nonpos_of_nonpos_of_nonneg this cast_grid_pos.le)
        linarith
      have hdn : ((U3.lo / 6 : ℤ) : ℝ) * 6 ≤ (U3.lo : ℝ) := by
        exact_mod_cast Int.ediv_mul_le U3.lo (by decide : (6 : ℤ) ≠ 0)
      have hsl := mul_le_mul_of_nonneg_left (sin_ge_sub_cube_div_six_pub h0) cast_grid_pos.le
      have hsr := mul_le_mul_of_nonneg_left (Real.sin_le h0) cast_grid_pos.le
      rw [Real.sin_neg] at hsl hsr
      change (U.lo : ℝ) ≤ (grid : ℝ) * Real.sin ur ∧ (grid : ℝ) * Real.sin ur ≤ ((U.hi - U3.lo / 6 : ℤ) : ℝ)
      push_cast; constructor <;> linarith [hu.1, hu.2, hu3.1]
  have hcomb : Contains (fclip (fsub (fmul (cosKnot j)
        ⟨imax (-1099511627776) (1099511627776 - ((fsq (fmul piBounds ⟨d, d⟩)).hi + 1) / 2),
         imin 1099511627776 (1099511627776 - (fsq (fmul piBounds ⟨d, d⟩)).lo / 2 + 66)⟩)
      (fmul (sinKnot j)
        (if 0 ≤ d then
          ⟨(fmul piBounds ⟨d, d⟩).lo - ((fmul (fsq (fmul piBounds ⟨d, d⟩)) (fmul piBounds ⟨d, d⟩)).hi + 5) / 6,
           (fmul piBounds ⟨d, d⟩).hi⟩
        else
          ⟨(fmul piBounds ⟨d, d⟩).lo,
           (fmul piBounds ⟨d, d⟩).hi - (fmul (fsq (fmul piBounds ⟨d, d⟩)) (fmul piBounds ⟨d, d⟩)).lo / 6⟩)))
      ⟨-1099511627776, 1099511627776⟩)
      (Real.cos (Real.pi * ((j : ℝ) / 256)) * Real.cos ur - Real.sin (Real.pi * ((j : ℝ) / 256)) * Real.sin ur) := by
    rw [fclip_eq, fsub_eq, fmul_eq (cosKnot j), fmul_eq (sinKnot j)]
    have hunit : Contains (⟨-1099511627776, 1099511627776⟩ : DInterval)
        (Real.cos (Real.pi * ((j : ℝ) / 256)) * Real.cos ur - Real.sin (Real.pi * ((j : ℝ) / 256)) * Real.sin ur) := by
      rw [← Real.cos_add]
      exact contains_unitI ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
    have hc1 := contains_mul (cosKnot_sound hj256) hcu
    have hs1 := contains_mul (sinKnot_sound hj256) hsu
    exact contains_clip (contains_sub hc1 hs1) hunit
  have heq : Real.cos (Real.pi * ((j : ℝ) / 256)) * Real.cos ur -
      Real.sin (Real.pi * ((j : ℝ) / 256)) * Real.sin ur =
      angularCos ((x : ℝ) / (grid : ℝ)) := by
    rw [← Real.cos_add]; unfold angularCos; congr 1
    change Real.pi * ((j : ℝ) / 256) + Real.pi * (((x - .ofNat (j * 4294967296) : ℤ) : ℝ) / (grid : ℝ)) =
      Real.pi * ((x : ℝ) / (grid : ℝ))
    have hmul : ((Int.ofNat (j * 4294967296) : ℤ) : ℝ) = (j : ℝ) * 4294967296 := by
      rw [Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_mul]; norm_num
    rw [Int.cast_sub, hmul, hgridR]; ring
  rw [heq] at hcomb
  convert hcomb using 3

lemma fcos256_sound {A : DInterval} {t : ℝ} (hA : Contains A t) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Contains (fcos256 A) (angularCos t) := by
  have hcl_idem : ∀ z : ℤ, max 0 (min grid (max 0 (min grid z))) = max 0 (min grid z) := fun z => by
    have h0 : 0 ≤ max 0 (min grid z) := le_max_left _ _
    have h1 : max 0 (min grid z) ≤ grid := max_le (by norm_num [grid]) (min_le_left _ _)
    rw [min_eq_right h1, max_eq_right h0]
  have heq : ∀ z : ℤ, fcp256 z = fcp256 (max 0 (min grid z)) := fun z => by
    have hcl : imax 0 (imin 1099511627776 (max 0 (min grid z))) = imax 0 (imin 1099511627776 z) := by
      rw [imax_eq, imin_eq, imax_eq, imin_eq]
      exact hcl_idem z
    unfold fcp256
    simp only [hcl]
  have ha0 : 0 ≤ max 0 (min grid A.lo) := le_max_left _ _
  have ha1 : max 0 (min grid A.lo) ≤ grid := max_le (by norm_num [grid]) (min_le_left _ _)
  have hb0 : 0 ≤ max 0 (min grid A.hi) := le_max_left _ _
  have hb1 : max 0 (min grid A.hi) ≤ grid := max_le (by norm_num [grid]) (min_le_left _ _)
  have ha := fcp256_sound ha0 ha1
  have hb := fcp256_sound hb0 hb1
  rw [← heq A.lo] at ha; rw [← heq A.hi] at hb
  have hlo : ((fcp256 A.hi).lo : ℝ) ≤ (grid : ℝ) * angularCos t := by
    by_cases h1 : A.hi ≤ grid
    · have h0 : 0 ≤ A.hi := by exact_mod_cast (mul_nonneg cast_grid_pos.le ht0).trans hA.2
      have hth : t ≤ (A.hi : ℝ) / (grid : ℝ) := (le_div_iff₀ cast_grid_pos).mpr (by linarith [hA.2])
      have hanti := Real.strictAntiOn_cos.antitoneOn
        ⟨mul_nonneg Real.pi_pos.le ht0, by nlinarith [Real.pi_pos]⟩
        ⟨mul_nonneg Real.pi_pos.le (div_nonneg (by exact_mod_cast h0) cast_grid_pos.le),
         by have : (A.hi : ℝ) / (grid : ℝ) ≤ 1 := (div_le_one cast_grid_pos).mpr (by exact_mod_cast h1); nlinarith [Real.pi_pos]⟩
        (mul_le_mul_of_nonneg_left hth Real.pi_pos.le)
      have hb' : ((fcp256 A.hi).lo : ℝ) ≤ (grid : ℝ) * angularCos ((A.hi : ℝ) / (grid : ℝ)) := by
        simpa [min_eq_right h1, max_eq_right h0] using hb.1
      exact hb'.trans (mul_le_mul_of_nonneg_left hanti cast_grid_pos.le)
    · have hcl : max 0 (min grid A.hi) = grid := by rw [min_eq_left (le_of_not_ge h1), max_eq_right (by norm_num [grid])]
      have hpi : angularCos ((grid : ℝ) / (grid : ℝ)) ≤ angularCos t := by
        rw [div_self cast_grid_pos.ne']; unfold angularCos; rw [mul_one, Real.cos_pi]; exact Real.neg_one_le_cos _
      have hb' : ((fcp256 A.hi).lo : ℝ) ≤ (grid : ℝ) * angularCos ((grid : ℝ) / (grid : ℝ)) := by
        simpa [hcl] using hb.1
      exact hb'.trans (mul_le_mul_of_nonneg_left hpi cast_grid_pos.le)
  have hhi : (grid : ℝ) * angularCos t ≤ ((fcp256 A.lo).hi : ℝ) := by
    by_cases h0 : 0 ≤ A.lo
    · have h1 : A.lo ≤ grid := by
        have hle : (A.lo : ℝ) ≤ (grid : ℝ) := hA.1.trans (by nlinarith [cast_grid_pos])
        exact_mod_cast hle
      have htl : (A.lo : ℝ) / (grid : ℝ) ≤ t := (div_le_iff₀ cast_grid_pos).mpr (by linarith [hA.1])
      have hanti := Real.strictAntiOn_cos.antitoneOn
        ⟨mul_nonneg Real.pi_pos.le (div_nonneg (by exact_mod_cast h0) cast_grid_pos.le),
         by have : (A.lo : ℝ) / (grid : ℝ) ≤ 1 := (div_le_one cast_grid_pos).mpr (by exact_mod_cast h1); nlinarith [Real.pi_pos]⟩
        ⟨mul_nonneg Real.pi_pos.le ht0, by nlinarith [Real.pi_pos]⟩
        (mul_le_mul_of_nonneg_left htl Real.pi_pos.le)
      have ha' : (grid : ℝ) * angularCos ((A.lo : ℝ) / (grid : ℝ)) ≤ ((fcp256 A.lo).hi : ℝ) := by
        simpa [min_eq_right h1, max_eq_right h0] using ha.2
      exact (mul_le_mul_of_nonneg_left hanti cast_grid_pos.le).trans ha'
    · have hcl : max 0 (min grid A.lo) = 0 := by rw [min_eq_right (by norm_num [grid]; omega), max_eq_left (le_of_not_ge h0)]
      have h0c : angularCos t ≤ angularCos ((0 : ℝ) / (grid : ℝ)) := by
        simp [angularCos, Real.cos_le_one]
      have ha' : (grid : ℝ) * angularCos ((0 : ℝ) / (grid : ℝ)) ≤ ((fcp256 A.lo).hi : ℝ) := by
        simpa [hcl] using ha.2
      exact (mul_le_mul_of_nonneg_left h0c cast_grid_pos.le).trans ha'
  exact ⟨hlo, hhi⟩

lemma fsin256_sound {A : DInterval} {t : ℝ} (hA : Contains A t) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Contains (fsin256 A) (angularSin t) := by
  have hsub : Contains (fsub A ⟨549755813888, 549755813888⟩) (t - 1 / 2) := by
    rw [fsub_eq]
    have hh : Contains ⟨549755813888, 549755813888⟩ ((1 : ℝ) / 2) := by unfold Contains; norm_num [grid]
    exact contains_sub hA hh
  have hc := fcos256_sound (fabs_sound hsub) (abs_nonneg _) (by rw [abs_le]; constructor <;> linarith)
  have he : angularCos |t - 1 / 2| = angularSin t := by
    unfold angularCos angularSin
    by_cases ht : 1 / 2 ≤ t
    · rw [abs_of_nonneg (by linarith), show Real.pi * (t - 1 / 2) = -(Real.pi / 2 - Real.pi * t) by ring,
          Real.cos_neg, Real.cos_pi_div_two_sub]
    · rw [abs_of_neg (by linarith), show Real.pi * -(t - 1 / 2) = Real.pi / 2 - Real.pi * t by ring,
          Real.cos_pi_div_two_sub]
  rwa [he] at hc

lemma fcosPt_sound {x : ℤ} (hx0 : 0 ≤ x) (hx1 : x ≤ grid) :
    Contains (fcosPt x) (angularCos ((x : ℝ) / (grid : ℝ))) := fcp256_sound hx0 hx1

lemma fsinPt_sound {x : ℤ} (hx0 : 0 ≤ x) (hx1 : x ≤ grid) :
    Contains (fsinPt x) (angularSin ((x : ℝ) / (grid : ℝ))) := by
  unfold fsinPt
  set d := x - 549755813888
  have hxr : 0 ≤ (x : ℝ) / (grid : ℝ) ∧ (x : ℝ) / (grid : ℝ) ≤ 1 :=
    ⟨div_nonneg (by exact_mod_cast hx0) cast_grid_pos.le, (div_le_one cast_grid_pos).mpr (by exact_mod_cast hx1)⟩
  have hG : (grid : ℝ) = 1099511627776 := by norm_num [grid]
  have hd_eq : (d : ℝ) / (grid : ℝ) = (x : ℝ) / (grid : ℝ) - 1 / 2 := by
    dsimp only [d]; push_cast; rw [hG]; ring
  have h01 : 0 ≤ (if 0 ≤ d then d else -d) ∧ (if 0 ≤ d then d else -d) ≤ grid := by
    unfold grid at hx1 ⊢; split_ifs <;> omega
  have hc := fcp256_sound h01.1 h01.2
  have he : angularCos (((if 0 ≤ d then d else -d : ℤ) : ℝ) / (grid : ℝ)) = angularSin ((x : ℝ) / (grid : ℝ)) := by
    unfold angularCos angularSin
    split_ifs with hd
    · rw [hd_eq, show Real.pi * ((x : ℝ) / (grid : ℝ) - 1 / 2) = -(Real.pi / 2 - Real.pi * ((x : ℝ) / (grid : ℝ))) by ring,
          Real.cos_neg, Real.cos_pi_div_two_sub]
    · push_cast; rw [neg_div, hd_eq, show Real.pi * -((x : ℝ) / (grid : ℝ) - 1 / 2) = Real.pi / 2 - Real.pi * ((x : ℝ) / (grid : ℝ)) by ring,
          Real.cos_pi_div_two_sub]
  rwa [he] at hc

lemma fcxy256_sound {A : DInterval} {t : ℝ} (hA : Contains A t) (ht0 : 0 ≤ t) (ht2 : t ≤ 2) :
    Contains (fcxy256 A) (angularCos t) := by
  have h2 : Contains (⟨2199023255552, 2199023255552⟩ : DInterval) (2 : ℝ) := by
    unfold Contains; norm_num [grid]
  have hsym : angularCos (2 - t) = angularCos t := by
    unfold angularCos
    rw [show Real.pi * (2 - t) = -(Real.pi * t) + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_neg]
  unfold fcxy256
  split_ifs with h1 h2g
  · exact fcos256_sound hA ht0 (by have : (grid : ℝ) * t ≤ (grid : ℝ) := hA.2.trans (by exact_mod_cast h1); nlinarith [cast_grid_pos])
  · rw [← hsym, fsub_eq]
    exact fcos256_sound (contains_sub h2 hA) (by linarith)
      (by have : (grid : ℝ) ≤ (grid : ℝ) * t := (by exact_mod_cast h2g : (grid : ℝ) ≤ (A.lo : ℝ)).trans hA.1; nlinarith [cast_grid_pos])
  · refine ⟨?_, ?_⟩
    · have hG : (grid : ℝ) = 1099511627776 := by norm_num [grid]
      have hm := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (Real.pi * t)) cast_grid_pos.le
      rw [mul_neg_one] at hm
      change (-1099511627776 : ℝ) ≤ (grid : ℝ) * angularCos t
      unfold angularCos; linarith
    rw [imax_eq]
    change (grid : ℝ) * angularCos t ≤ ((max (fcp256 A.lo).hi (fcp256 (2199023255552 - A.hi)).hi : ℤ) : ℝ)
    by_cases ht1 : t ≤ 1
    · have hlt : (grid : ℝ) * angularCos t ≤ (fcos256 A).hi := (fcos256_sound hA ht0 ht1).2
      exact hlt.trans (by exact_mod_cast le_max_left _ _)
    · have ht' : 1 ≤ t := le_of_not_ge ht1
      have hsub := contains_sub h2 hA
      have hlt : (grid : ℝ) * angularCos (2 - t) ≤ (fcos256 (sub ⟨2199023255552, 2199023255552⟩ A)).hi :=
        (fcos256_sound hsub (by linarith) (by linarith)).2
      rw [hsym] at hlt
      exact hlt.trans (by exact_mod_cast le_max_right _ _)

lemma fsy256_sound {A : DInterval} {t : ℝ} (hA : Contains A t) (ht0 : 0 ≤ t) (ht2 : t ≤ 2) :
    Contains (fsy256 A) (angularSin t) := by
  have h2 : Contains (⟨2199023255552, 2199023255552⟩ : DInterval) (2 : ℝ) := by
    unfold Contains; norm_num [grid]
  unfold fsy256
  split_ifs with h1 h2g
  · exact fsin256_sound hA ht0 (by have : (grid : ℝ) * t ≤ (grid : ℝ) := hA.2.trans (by exact_mod_cast h1); nlinarith [cast_grid_pos])
  · have hsym : -angularSin (2 - t) = angularSin t := by
      unfold angularSin
      rw [show Real.pi * (2 - t) = -(Real.pi * t) + 2 * Real.pi by ring, Real.sin_add_two_pi, Real.sin_neg, neg_neg]
    rw [← hsym, fneg_eq, fsub_eq]
    exact contains_neg (fsin256_sound (contains_sub h2 hA) (by linarith)
      (by have : (grid : ℝ) ≤ (grid : ℝ) * t := (by exact_mod_cast h2g : (grid : ℝ) ≤ (A.lo : ℝ)).trans hA.1; nlinarith [cast_grid_pos]))
  · exact contains_unitI ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩

end Fast728
end Sphere.Proofs.M728Work
