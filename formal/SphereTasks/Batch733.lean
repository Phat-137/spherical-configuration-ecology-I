import Init

/- Packed verification of the affine margins in the M733 direction certificate.
   Slot 8*i is the centre, the next seven slots are gradient components. -/
namespace Sphere.M733.Batch

abbrev B : Nat := 2^256
abbrev G : Nat := 2^240
abbrev H : Nat := 2^248
abbrev Vec := Nat → Nat

def pack : Nat → Vec → Nat
  | 0, _ => 0
  | n+1, f => f 0 + B * pack n (fun i => f (i+1))

variable {n : Nat} {f g : Vec}

theorem congrPack (eq : ∀ i, i < n → f i = g i) : pack n f = pack n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [pack, pack, eq 0 (by omega), ih (f := fun i => f (i+1)) (g := fun i => g (i+1))
      (fun i hi => eq (i+1) (by omega))]

theorem addPack (n : Nat) (f g : Vec) :
    pack n f + pack n g = pack n (fun i => f i + g i) := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [pack]
    rw [Nat.add_add_add_comm, ← Nat.mul_add, ih]

theorem scalePack (n c : Nat) (f : Vec) :
    c * pack n f = pack n (fun i => c * f i) := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih => rw [pack, pack, Nat.mul_add, Nat.mul_left_comm c B, ih]

theorem subPack (h : ∀ i, i < n → g i ≤ f i) :
    pack n f - pack n g = pack n (fun i => f i - g i) := by
  have e : pack n (fun i => f i - g i) + pack n g = pack n f := by
    rw [addPack]; exact congrPack fun i hi => Nat.sub_add_cancel (h i hi)
  omega

def Fits (n : Nat) (f : Vec) := ∀ i, i < n → f i < B

private theorem low (h : Fits (n+1) f) : pack (n+1) f % B = f 0 := by
  rw [pack, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h 0 (by omega))]

private theorem high (h : Fits (n+1) f) :
    pack (n+1) f / B = pack n (fun i => f (i+1)) := by
  rw [pack, Nat.add_mul_div_left _ _ (by decide : 0 < B), Nat.div_eq_of_lt (h 0 (by omega)), Nat.zero_add]

private theorem nextFits (h : Fits (n+1) f) : Fits n (fun i => f (i+1)) :=
  fun i hi => h (i+1) (by omega)

theorem andPack (hf : Fits n f) (hg : Fits n g) :
    pack n f &&& pack n g = pack n (fun i => f i &&& g i) := by
  induction n generalizing f g with
  | zero => simp [pack]
  | succ n ih =>
    have ht : Fits (n+1) (fun i => f i &&& g i) :=
      fun i hi => Nat.lt_of_le_of_lt Nat.and_le_left (hf i hi)
    apply Nat.ext_div_mod (n := B)
    · rw [Nat.and_div_two_pow, high hf, high hg, high ht, ih (nextFits hf) (nextFits hg)]
    · rw [Nat.and_mod_two_pow, low hf, low hg, low ht]

theorem injPack (hf : Fits n f) (hg : Fits n g) (e : pack n f = pack n g) :
    ∀ i, i < n → f i = g i := by
  induction n generalizing f g with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    cases i with
    | zero => rw [← low hf, ← low hg, e]
    | succ i =>
      have a := congrArg (fun x => x / B) e
      change pack (n+1) f / B = pack (n+1) g / B at a
      rw [high hf, high hg] at a
      exact ih (nextFits hf) (nextFits hg) a i (by omega)

-- A parallel comparison with a power of two. The bit at position k
-- is a threshold test when the argument is below twice that threshold.
def flags (k x ones : Nat) := (x >>> k) &&& ones

private theorem flag_single (x k : Nat) (h : x < 2 * 2^k) :
    x &&& 2^k = 2^k * (if x < 2^k then 0 else 1) := by
  apply Nat.ext_div_mod (n := 2^k)
  · rw [Nat.and_div_two_pow, Nat.div_self (by exact Nat.two_pow_pos k),
        Nat.mul_div_cancel_left _ (Nat.two_pow_pos k), Nat.and_one_is_mod]
    split
    · next hx => rw [Nat.div_eq_of_lt hx]
    · next hx =>
        have ex : x / 2^k = 1 := Nat.div_eq_of_lt_le (by simpa using Nat.le_of_not_lt hx) h
        rw [ex]
  · rw [Nat.and_mod_two_pow, Nat.mod_self, Nat.and_zero, Nat.mul_mod_right]

def ones (n : Nat) := pack n (fun _ => 1)
def flag (k x : Nat) := if x < 2^k then 0 else 1

theorem flags_pack (k : Nat) (hk : 2 * 2^k ≤ B) (hf : ∀ i, i < n → f i < 2 * 2^k) :
    flags k (pack n f) (ones n) = pack n (fun i => flag k (f i)) := by
  have hm : 2^k * ones n = pack n (fun _ => 2^k) := by simp only [ones, scalePack, Nat.mul_one]
  have e : pack n f &&& (2^k * ones n) = 2^k * pack n (fun i => flag k (f i)) := by
    rw [hm, andPack (fun i hi => Nat.lt_of_lt_of_le (hf i hi) hk)
      (fun _ _ => by have := Nat.two_pow_pos k; omega), scalePack]
    exact congrPack fun i hi => flag_single _ _ (hf i hi)
  have q := congrArg (fun x => x / 2^k) e
  simp only [Nat.and_div_two_pow, Nat.mul_div_cancel_left _ (Nat.two_pow_pos k)] at q
  simpa only [flags, Nat.shiftRight_eq_div_pow] using q

def delta (x : Nat) := (x-G)+(G-x)
def absPack (z u : Nat) :=
  let pos := z &&& ((G-1) * flags 240 z u)
  (2 * pos + G * u) - z

private theorem posDigit (x : Nat) (hx : x < 2*G) :
    x &&& ((G-1) * flag 240 x) = x-G := by
  by_cases h : x < G
  · rw [show flag 240 x = 0 from ite_eq_left h, Nat.mul_zero, Nat.and_zero]; omega
  · rw [show flag 240 x = 1 from ite_eq_right h, Nat.mul_one, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_eq_sub_mod (by exact Nat.le_of_not_lt h), Nat.mod_eq_of_lt (by omega : x-G < G)]

theorem absPack_eq (hz : ∀ i, i < n → f i < 2*G) :
    absPack (pack n f) (ones n) = pack n (fun i => delta (f i)) := by
  have ep : pack n f &&& ((G-1) * flags 240 (pack n f) (ones n)) =
      pack n (fun i => f i - G) := by
    rw [flags_pack _ (by decide) hz, scalePack, andPack]
    · exact congrPack fun i hi => posDigit _ (hz i hi)
    · exact fun i hi => Nat.lt_trans (hz i hi) (by decide)
    · intro i _
      simp only [flag]
      split <;> decide
  simp only [absPack, ep]
  simp only [ones, scalePack, addPack, Nat.mul_one]
  rw [subPack]
  · exact congrPack fun i _ => by unfold delta; omega
  · intro i _; omega

-- Adding shifted copies of a packed word forms seven-slot sliding sums.
private def ext (n : Nat) (f : Vec) (i : Nat) : Nat := if i < n then f i else 0
private def pre (k : Nat) (v : Vec) (i : Nat) : Nat := if i < k then 0 else v (i-k)

private theorem extend (n k : Nat) (f : Vec) : pack (n+k) (ext n f) = pack n f := by
  induction n generalizing f with
  | zero =>
    rw [show ext 0 f = fun _ => 0 by funext i; simp [ext], Nat.zero_add, pack]
    induction k with
    | zero => rfl
    | succ k ih => rw [pack, ih]; simp
  | succ n ih =>
    rw [Nat.succ_add, pack, pack]
    simp only [ext, Nat.zero_lt_succ, ↓reduceIte, Nat.succ_lt_succ_iff]
    rw [show (fun i => if i < n then f (i+1) else 0) = ext n (fun i => f (i+1)) from rfl, ih]

private theorem prepend (n k : Nat) (f : Vec) :
    pack (n+k) (pre k f) = B^k * pack n f := by
  induction k with
  | zero => simp [show pre 0 f = f by funext i; simp [pre]]
  | succ k ih =>
    rw [Nat.add_succ, pack]
    have h : (fun i => pre (k+1) f (i+1)) = pre k f := by
      funext i; simp [pre]
    rw [h, ih, Nat.pow_succ, Nat.mul_comm (B^k) B, Nat.mul_assoc]
    simp [pre]

private theorem slide (n k : Nat) (f : Vec) (hk : k ≤ 7) :
    B^k * pack n f = pack (n+7) (pre k (ext n f)) := by
  rw [show n+7 = n+(7-k)+k by omega, prepend, extend]

private theorem discard (n k : Nat) (hf : Fits (n+k) f) :
    pack (n+k) f / B^k = pack n (fun i => f (i+k)) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ] at hf ⊢
    rw [Nat.pow_succ, Nat.mul_comm (B^k) B, ← Nat.div_div_eq_div_mul,
        high hf, ih (nextFits hf)]
    exact congrPack fun i _ => by rw [Nat.add_assoc]

def tile : Nat := 1+B+B^2+B^3+B^4+B^5+B^6

def sum7 (f : Vec) (i : Nat) :=
  f (i+7) + f (i+6) + f (i+5) + f (i+4) + f (i+3) + f (i+2) + f (i+1)

set_option exponentiation.threshold 2048 in
private theorem slide7 (h : ∀ i, i < n → f i ≤ G) :
    (tile * pack n f) >>> 1792 = pack n (sum7 (ext n f)) := by
  have bound (k i : Nat) : pre k (ext n f) i ≤ G := by
    unfold pre ext; split
    · omega
    · split
      · apply h; assumption
      · omega
  have hs : tile = B^0+B^1+B^2+B^3+B^4+B^5+B^6 := by rfl
  rw [Nat.shiftRight_eq_div_pow, show (2:Nat)^1792 = B^7 from Nat.pow_mul 2 256 7, hs]
  simp only [Nat.add_mul, slide n 0 f (by decide), slide n 1 f (by decide),
    slide n 2 f (by decide), slide n 3 f (by decide), slide n 4 f (by decide),
    slide n 5 f (by decide), slide n 6 f (by decide), addPack]
  rw [discard]
  · apply congrPack
    intro i _
    simp [pre, sum7] <;> split <;> (try omega)
    all_goals repeat first | omega | split
  · intro i _
    dsimp only
    have h0 := bound 0 i
    have h1 := bound 1 i
    have h2 := bound 2 i
    have h3 := bound 3 i
    have h4 := bound 4 i
    have h5 := bound 5 i
    have h6 := bound 6 i
    have : 7 * G < B := by decide
    omega

def marker (i : Nat) := if i % 8 = 0 then 1 else 0
def mask (n : Nat) := pack n marker
def keep (f : Vec) (i : Nat) := if i % 8 = 0 then f i else 0

private theorem marked (hf : Fits n f) :
    pack n f &&& ((B-1) * mask n) = pack n (keep f) := by
  rw [mask, scalePack, andPack hf]
  · apply congrPack
    intro i hi
    unfold marker keep
    split
    · rw [Nat.mul_one, Nat.and_two_pow_sub_one_of_lt_two_pow (hf i hi)]
    · simp
  · intro i _
    simp only [marker]
    split <;> decide

def bias (f : Vec) (mass : Nat) (i : Nat) := f i + (G-mass)
def mag (f : Vec) (i : Nat) := delta (f i)

private theorem norm_bound (h : ∀ i, i < n → f i < 2*G) :
    ∀ i, i < n → mag f i ≤ G := by
  intro i hi
  have := h i hi
  unfold mag delta; omega

private theorem sum_bound (h : ∀ i, i < n → f i ≤ G) (i : Nat) :
    sum7 (ext n f) i ≤ 7*G := by
  have a (j : Nat) : ext n f j ≤ G := by unfold ext; split; apply h; assumption; omega
  unfold sum7
  have := a (i+1)
  have h2 := a (i+2)
  have h3 := a (i+3)
  have h4 := a (i+4)
  have h5 := a (i+5)
  have h6 := a (i+6)
  have h7 := a (i+7)
  omega

/-- One strict integer inequality per row. The threshold is p minus m. -/
def rowOK (f : Vec) (mass p m i : Nat) : Prop :=
  mass + sum7 (fun j => (f j - mass) + (mass - f j)) i + p < f i + m

/-- The shared computational kernel. Supply ones and row markers as packed constants. -/
def check (raw mass p m u maskWord : Nat) : Bool :=
  let z := raw + (G-mass) * u
  let a := absPack z u
  let tail := ((tile * a) >>> 1792) &&& ((B-1) * maskWord)
  let head := z &&& ((B-1) * maskWord)
  let v := head + (H-G-1+m) * maskWord - (tail + p * maskWord)
  flags 248 v u == maskWord

private def top (f : Vec) (m i : Nat) := keep f i + (H-G-1+m)*marker i
private def bot (s : Vec) (p i : Nat) := keep s i + p*marker i
private def out (f s : Vec) (p m i : Nat) := top f m i - bot s p i

private theorem bounds {p m : Nat} {s : Vec} (hp : p < G) (hm : m < G)
    (hf : ∀ i, i < n → f i < 2*G) (hs : ∀ i, s i ≤ 7*G) (i : Nat) (hi : i < n) :
    bot s p i ≤ top f m i ∧ out f s p m i < 2*H := by
  have h1 := hf i hi
  have h2 := hs i
  have h3 : 10*G < H := by decide
  unfold out top bot keep marker
  split <;> simp only [Nat.mul_zero, Nat.mul_one] <;> omega

private theorem batch_word {p m : Nat} (hp : p < G) (hm : m < G)
    (hf : ∀ i, i < n → f i < 2*G) :
    let s := sum7 (ext n (mag f))
    let a := absPack (pack n f) (ones n)
    let tail := ((tile * a) >>> 1792) &&& ((B-1) * mask n)
    let head := pack n f &&& ((B-1) * mask n)
    flags 248 (head + (H-G-1+m)*mask n - (tail+p*mask n)) (ones n) =
      pack n (fun i => flag 248 (out f s p m i)) := by
  have ha := norm_bound hf
  have hs := sum_bound ha
  have hb := bounds hp hm hf hs
  dsimp only
  rw [absPack_eq hf]
  change flags 248 (_ - (((tile * pack n (mag f)) >>> 1792 &&& _) + _)) _ = _
  rw [slide7 ha, marked (fun i hi => Nat.lt_trans (hf i hi) (by decide)),
      marked (fun i _ => Nat.lt_of_le_of_lt (hs i) (by decide)), mask, scalePack, scalePack,
      addPack, addPack, subPack]
  · exact flags_pack 248 (n := n) (f := out f _ p m) (by decide) (fun i hi => (hb i hi).2)
  · exact fun i hi => (hb i hi).1

private theorem sum_eq {mass i : Nat} (h : mass ≤ G) (hi : i+7 < n) :
    sum7 (ext n (mag (bias f mass))) i =
    sum7 (fun j => (f j - mass) + (mass - f j)) i := by
  have a (j : Nat) (hj : j < n) :
      ext n (mag (bias f mass)) j = (f j - mass) + (mass - f j) := by
    rw [ext, ite_eq_left hj]
    unfold mag bias delta; omega
  unfold sum7
  rw [a _ (by omega), a _ (by omega), a _ (by omega), a _ (by omega),
      a _ (by omega), a _ (by omega), a _ (by omega)]

private theorem bit_iff {mass p m i : Nat} (h : mass ≤ G) (hi : i < 8*n) :
    flag 248 (out (bias f mass) (sum7 (ext (8*n) (mag (bias f mass)))) p m i) = marker i ↔
      (i % 8 = 0 → rowOK f mass p m i) := by
  by_cases e : i % 8 = 0
  · have endRow : i+7 < 8*n := by omega
    unfold out top bot keep marker
    rw [sum_eq h endRow]
    simp only [e, ↓reduceIte, Nat.mul_one, true_implies]
    unfold flag rowOK bias
    have : G + 1 < H := by decide
    change (if _ < H then 0 else 1) = 1 ↔ _
    split <;> omega
  · simp [out, top, bot, keep, marker, e, flag]

/-- Equivalence for any number of complete rows. Raw lanes have bias mass.
    No input is required concerning signs or success of the individual rows. -/
theorem check_iff {mass p m : Nat} (h : mass < G) (hp : p < G) (hm : m < G)
    (hf : ∀ i, i < 8*n → f i ≤ 2*mass) :
    check (pack (8*n) f) mass p m (ones (8*n)) (mask (8*n)) = true ↔
      ∀ j, j < n → rowOK f mass p m (8*j) := by
  have hz : ∀ i, i < 8*n → bias f mass i < 2*G := by
    intro i hi; have := hf i hi; unfold bias; omega
  have ez : pack (8*n) f + (G-mass)*ones (8*n) = pack (8*n) (bias f mass) := by
    simp only [ones, scalePack, Nat.mul_one, addPack]; rfl
  simp only [check, ez, beq_iff_eq]
  rw [batch_word hp hm hz]
  constructor
  · intro eq j hj
    apply (bit_iff (f := f) (p := p) (m := m) (n := n) (Nat.le_of_lt h)
      (show 8*j < 8*n by omega)).mp _ (by omega)
    refine injPack ?_ (g := marker) ?_ eq _ (by omega)
    · intro i _; simp only [flag]; split <;> decide
    · intro i _; simp only [marker]; split <;> decide
  · intro ok
    apply congrPack
    intro i hi
    apply (bit_iff (Nat.le_of_lt h) hi).mpr
    intro e
    rw [show i = 8*(i/8) by omega]
    exact ok _ (by omega)


/- A column is a nonnegative weight and its signed contribution in each slot.
   For a negative coefficient use the negative column with the same error penalty.
   Nine pairs of positive/negative columns suffice for the M733 witnesses. -/
abbrev O : Nat := 2^128
abbrev Columns := List (Nat × (Nat → Int))

def mass : Columns → Nat
  | [] => 0
  | (w,_) :: xs => w * O + mass xs

def weighted : Columns → Nat → Int
  | [], _ => 0
  | (w,v) :: xs, i => (w : Int) * v i + weighted xs i

def encode (v : Nat → Int) (i : Nat) : Nat := (v i + O).toNat

def dot (width : Nat) : Columns → Nat
  | [] => 0
  | (w,v) :: xs => w * pack width (encode v) + dot width xs

def bounded (width : Nat) (xs : Columns) :=
  ∀ col ∈ xs, ∀ i, i < width → (col.2 i).natAbs < O

private def raw : Columns → Vec
  | [], _ => 0
  | (w,v) :: xs, i => w * encode v i + raw xs i

theorem dot_eq (width : Nat) (xs : Columns) :
    dot width xs = pack width (raw xs) := by
  induction xs with
  | nil =>
    have e : raw [] = fun _ => 0 := by funext i; rfl
    rw [e, dot]
    induction width with
    | zero => rfl
    | succ w ih => rw [pack, ← ih]; simp
  | cons c xs ih =>
    obtain ⟨w,v⟩ := c
    rw [dot, ih, scalePack, addPack]
    apply congrPack; intro i _; rfl

private theorem raw_spec {xs : Columns} (hc : bounded n xs) (i : Nat) (hi : i < n) :
    raw xs i ≤ 2*mass xs ∧ (raw xs i : Int) - mass xs = weighted xs i := by
  induction xs with
  | nil => simp [raw, mass, weighted]
  | cons c xs ih =>
    obtain ⟨w,v⟩ := c
    have hv : (v i).natAbs < O := hc (w,v) (by simp) i hi
    obtain ⟨hb,he⟩ := ih (fun a ha => hc a (by simp [ha]))
    have hv' : encode v i ≤ 2*O := by unfold encode; omega
    have he' : (encode v i : Int) = v i + O := by unfold encode; omega
    rw [raw, mass, weighted]
    constructor
    · have h := Nat.mul_le_mul_left w hv'
      rw [Nat.mul_left_comm w 2 O] at h
      omega
    · simp only [Int.natCast_add, Int.natCast_mul, he', Int.mul_add]
      omega

/-- The strict scalar margin on the centre and its seven error coefficients. -/
def margin (v : Nat → Int) (i : Nat) : Int :=
  v i - (sum7 (fun j => (v j).natAbs) i : Int)

private theorem scalar_iff {xs : Columns} (hc : bounded (8*n) xs) {j : Nat} (hj : j < n)
    (p m : Nat) :
    rowOK (raw xs) (mass xs) p m (8*j) ↔ (p : Int) - m < margin (weighted xs) (8*j) := by
  have e (i : Nat) (hi : i < 8*n) :
      (weighted xs i).natAbs = (raw xs i - mass xs) + (mass xs - raw xs i) := by
    rw [← (raw_spec hc i hi).2]; omega
  simp only [rowOK, margin, sum7]
  rw [e _ (by omega), e _ (by omega), e _ (by omega), e _ (by omega),
      e _ (by omega), e _ (by omega), e _ (by omega),
      ← (raw_spec hc (8*j) (by omega)).2]
  omega

/-- A single Boolean test is equivalent to every signed affine margin being
    strictly larger than the threshold. The columns may be reused for any weights. -/
theorem check_dot_iff {xs : Columns} {p m : Nat} (hc : bounded (8*n) xs)
    (h : mass xs < G) (hp : p < G) (hm : m < G) :
    check (dot (8*n) xs) (mass xs) p m (ones (8*n)) (mask (8*n)) = true ↔
    ∀ j, j < n → (p : Int) - m < margin (weighted xs) (8*j) := by
  rw [dot_eq, check_iff h hp hm (fun i hi => (raw_spec hc i hi).1)]
  exact forall_congr' fun _ => forall_congr' fun hj => scalar_iff hc hj p m


/-- The error is charged once at the centre for either sign of the coefficient. -/
structure Term where
  weight : Int
  value : Nat → Int
  error : Nat → Int

def Term.column (t : Term) : Nat × (Nat → Int) :=
  (t.weight.natAbs, fun i => (if t.weight < 0 then -t.value i else t.value i) -
      (if i % 8 = 0 then t.error (i/8) else 0))

def affine (ts : List Term) (i : Nat) : Int :=
  (ts.map (fun t => t.weight * t.value i -
    (if i % 8 = 0 then (t.weight.natAbs : Int) * t.error (i/8) else 0))).sum

theorem weighted_columns (ts : List Term) :
    weighted (ts.map Term.column) = affine ts := by
  funext i
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.map_cons, weighted, ih]
    simp only [affine, List.map_cons, List.sum_cons, Term.column]
    rw [Int.mul_sub]
    have e : (t.weight.natAbs : Int) * (if t.weight < 0 then -t.value i else t.value i) =
        t.weight * t.value i := by
      split
      · rw [Int.mul_neg, ← Int.neg_mul, show -(t.weight.natAbs : Int) = t.weight by omega]
      · rw [show (t.weight.natAbs : Int) = t.weight by omega]
    rw [e]
    split <;> simp

/-- Directly use signed weights and unsigned remainder bounds from the affine table. -/
theorem check_affine_iff {ts : List Term} {p m : Nat}
    (hc : bounded (8*n) (ts.map Term.column))
    (h : mass (ts.map Term.column) < G) (hp : p < G) (hm : m < G) :
    check (dot (8*n) (ts.map Term.column)) (mass (ts.map Term.column))
      p m (ones (8*n)) (mask (8*n)) = true ↔
    ∀ j, j < n → (p : Int) - m < margin (affine ts) (8*j) := by
  rw [check_dot_iff hc h hp hm, weighted_columns]

end Sphere.M733.Batch
