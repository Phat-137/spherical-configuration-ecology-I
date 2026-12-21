import SphereWork.M875.Core

/-! Integer accumulation for a weighted system over Q(√1729).
The denominators W and D are supplied by the certificate. Every conversion
checks divisibility before using the quotient. The final statement is the
original rational check, so downstream proofs need no new assumptions. -/
namespace Sphere.Work.M875.IntegerStep

abbrev Pair := ℤ × ℤ

def valid (D : ℕ) (x : KValF) : Bool :=
  D % x.1.denom == 0 && D % x.2.denom == 0

def liftZ (D : ℕ) (x : KValF) : Pair :=
  (x.1.n * (D / x.1.denom : ℕ), x.2.n * (D / x.2.denom : ℕ))

def readZ (D : ℕ) (x : Pair) : KVal :=
  ((x.1 : ℚ) / D, (x.2 : ℚ) / D)

def mulZ (x y : Pair) : Pair :=
  (x.1 * y.1 + 1729 * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

def plusZ (xs ys : List Pair) : List Pair :=
  List.zipWith (fun x y => (x.1 + y.1, x.2 + y.2)) xs ys

def rowZ (W D d : ℕ) (e : EqTermF) : List Pair :=
  let w := liftZ W e.lam.neg
  (eqRowKF d e.kind).map fun x => mulZ w (liftZ D x)

def check (W D : ℕ) (a : List KValF) (c : CertDataF) (b : List KValF) : Bool :=
  let S := W * D
  (a.length == b.length) &&
  a.all (valid S) && b.all (valid S) &&
  (c.eq.all fun e => valid W e.lam.neg && (eqRowKF c.d e.kind).all (valid D)) &&
  ((c.eq.map (rowZ W D c.d)).foldl plusZ (a.map (liftZ S)) == b.map (liftZ S))

private lemma lift_q (D : ℕ) (hd : 0 < D) (x : FQ) (h : D % x.denom = 0) :
    ((x.n * (D / x.denom : ℕ) : ℤ) : ℚ) / D = x.toQ := by
  have hx : (x.denom : ℚ) ≠ 0 := by unfold FQ.denom; positivity
  have hD : (D : ℚ) ≠ 0 := by positivity
  unfold FQ.toQ
  rw [div_eq_div_iff hD hx, Int.cast_mul, Int.cast_natCast, mul_assoc]
  have hh : ((D / x.denom : ℕ) : ℚ) * (x.denom : ℚ) = D := by
    exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)
  rw [hh]

private lemma lift_ok (D : ℕ) (hd : 0 < D) (x : KValF) (h : valid D x = true) :
    readZ D (liftZ D x) = x.toK := by
  simp only [valid, Bool.and_eq_true, beq_iff_eq] at h
  exact Prod.ext (lift_q D hd x.1 h.1) (lift_q D hd x.2 h.2)

private lemma mul_ok (W D : ℕ) (x y : Pair) :
    readZ (W*D) (mulZ x y) = KVal.mul (readZ W x) (readZ D y) := by
  ext <;> simp only [readZ, mulZ, KVal.mul, Int.cast_add, Int.cast_mul,
    Int.cast_ofNat, Nat.cast_mul, div_eq_mul_inv, mul_inv_rev] <;> ring

private lemma plus_ok (S : ℕ) (a b : List Pair) :
    (plusZ a b).map (readZ S) = vecAddK (a.map (readZ S)) (b.map (readZ S)) := by
  unfold plusZ vecAddK
  induction a generalizing b with
  | nil => simp
  | cons x xs ih =>
    cases b with
    | nil => simp
    | cons y ys =>
      simp only [List.zipWith_cons_cons, List.map_cons, ih, readZ, KVal.add, Int.cast_add, add_div]

private lemma fold_ok (S : ℕ) (rs : List (List Pair)) (z : List Pair) :
    (rs.foldl plusZ z).map (readZ S) =
      (rs.map (List.map (readZ S))).foldl vecAddK (z.map (readZ S)) := by
  induction rs generalizing z with
  | nil => rfl
  | cons r rs ih => rw [List.foldl_cons, ih, plus_ok, List.map_cons, List.foldl_cons]

private lemma vector_ok (D : ℕ) (hd : 0 < D) (a : List KValF)
    (h : a.all (valid D) = true) :
    (a.map (liftZ D)).map (readZ D) = a.map KValF.toK := by
  rw [List.map_map]
  exact List.map_congr_left fun x hx => lift_ok D hd x (List.all_eq_true.mp h x hx)

private lemma rows_ok (W D : ℕ) (hw : 0 < W) (hd : 0 < D) (c : CertDataF)
    (h : (c.eq.all fun e => valid W e.lam.neg && (eqRowKF c.d e.kind).all (valid D)) = true) :
    (c.eq.map (rowZ W D c.d)).map (List.map (readZ (W*D))) =
      (certChunk1 c).map (List.map KValF.toK) := by
  unfold certChunk1
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro e he
  have hh := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h e he)
  simp only [Function.comp_apply, rowZ, List.map_map]
  apply List.map_congr_left
  intro x hx
  simp only [Function.comp_apply, mul_ok, lift_ok W hw _ hh.1,
    lift_ok D hd x (List.all_eq_true.mp hh.2 x hx), KValF.toK_mul]

private lemma fq_complete (x y : FQ) (h : x.toQ = y.toQ) : fqEq x y = true := by
  have hx : (x.denom : ℚ) ≠ 0 := by unfold FQ.denom; positivity
  have hy : (y.denom : ℚ) ≠ 0 := by unfold FQ.denom; positivity
  have hh := (div_eq_div_iff hx hy).mp h
  simp only [fqEq, decide_eq_true_eq, beq_iff_eq]
  exact_mod_cast hh

private lemma complete (xs ys : List KValF) (h : xs.map KValF.toK = ys.map KValF.toK) :
    (xs.zipWith KValF.eqb ys).all id = true := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at h
      have h1 : x.1.toQ = y.1.toQ := congrArg Prod.fst h.1
      have h2 : x.2.toQ = y.2.toQ := congrArg Prod.snd h.1
      simp [KValF.eqb, fq_complete _ _ h1, fq_complete _ _ h2, ih _ h.2]

theorem sound (W D : ℕ) (hw : 0 < W) (hd : 0 < D) (a : List KValF) (c : CertDataF)
    (b : List KValF) (h : check W D a c b = true) : sumStepF a (certChunk1 c) b = true := by
  simp only [check, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨hlen, ha⟩, hb⟩, he⟩, hz⟩
  unfold sumStepF
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨beq_iff_eq.mpr hlen, complete _ _ ?_⟩
  have hh := congrArg (List.map (readZ (W*D))) hz
  rw [fold_ok, rows_ok W D hw hd c he, vector_ok _ (Nat.mul_pos hw hd) a ha,
    vector_ok _ (Nat.mul_pos hw hd) b hb] at hh
  rw [foldl_vecAddKF_toK]
  exact hh

end Sphere.Work.M875.IntegerStep
