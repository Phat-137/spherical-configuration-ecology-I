import Mathlib.Tactic
import SphereWork.M341.Core.CheckerEval
import SphereWork.M341.Fast

/-! Exact interpretation of the natural-number arithmetic in Fast. -/

namespace Sphere.Work.M341.Far.Fast

set_option maxHeartbeats 2000000

@[simp] lemma ofInt_val (x : Int) : (ofInt x).val = x := by
  unfold ofInt Z.val
  dsimp
  omega

@[simp] lemma znum (n : Nat) : (OfNat.ofNat n : Z).val = (n : Int) := by
  change (n : Int) - (0 : Nat) = _
  simp

@[simp] lemma z0 : (0 : Z).val = 0 := rfl
@[simp] lemma z1 : (1 : Z).val = 1 := rfl
@[simp] lemma zD : D0.val = Cert.D0 := rfl

@[simp] lemma ap_val (a b : Z) : (ap a b).val = a.val + b.val := by
  change ((↑(a.p + b.p : Nat) : Int) - ↑(a.m + b.m : Nat)) = _
  unfold Z.val
  omega

@[simp] lemma sm_val (a b : Z) : (sm a b).val = a.val - b.val := by
  change ((↑(a.p + b.m : Nat) : Int) - ↑(a.m + b.p : Nat)) = _
  unfold Z.val
  omega

@[simp] lemma ng_val (a : Z) : (ng a).val = -a.val := by
  unfold Z.val ng
  dsimp
  omega

@[simp] lemma ml_val (a b : Z) : (ml a b).val = a.val * b.val := by
  change ((↑(a.p*b.p + a.m*b.m : Nat) : Int) - ↑(a.p*b.m + a.m*b.p : Nat)) = _
  unfold Z.val
  push_cast
  ring

@[simp] lemma dv_val (a b : Z) : (dv a b).val = a.val / b.val := ofInt_val _

@[simp] lemma bl_val (a b : Z) : bl a b = true ↔ a.val ≤ b.val := by
  unfold bl
  rw [Nat.ble_eq]
  change a.p + b.m ≤ a.m + b.p ↔ _
  unfold Z.val
  omega

@[simp] lemma mn_val (a b : Z) : (mn a b).val = min a.val b.val := by
  unfold mn
  simp only [Bool.cond_eq_ite, bl_val, min_def]
  split <;> rfl

@[simp] lemma mx_val (a b : Z) : (mx a b).val = max a.val b.val := by
  unfold mx
  simp only [Bool.cond_eq_ite, bl_val, max_def]
  split <;> rfl

@[simp] lemma add_val (a b : Z) : (a + b).val = a.val + b.val := ap_val a b
@[simp] lemma sub_val (a b : Z) : (a - b).val = a.val - b.val := sm_val a b
@[simp] lemma mul_val (a b : Z) : (a * b).val = a.val * b.val := ml_val a b
@[simp] lemma div_val (a b : Z) : (a / b).val = a.val / b.val := dv_val a b
@[simp] lemma neg_val (a : Z) : (-a).val = -a.val := ng_val a
@[simp] lemma min_val (a b : Z) : (min a b).val = min a.val b.val := mn_val a b
@[simp] lemma max_val (a b : Z) : (max a b).val = max a.val b.val := mx_val a b
@[simp] lemma le_val (a b : Z) : a ≤ b ↔ a.val ≤ b.val := bl_val a b
@[simp] lemma lt_val (a b : Z) : a < b ↔ a.val < b.val := by
  change (!bl b a) = true ↔ _
  rw [Bool.not_eq_true', ← Bool.not_eq_true, bl_val, not_le]

@[simp] lemma dn_val (a : Z) : (dn a).val = a.val / 67108864 := by
  change ((↑((a.p - a.m) / 67108864 : Nat) : Int) -
    ↑(((a.m - a.p) + 67108863) / 67108864 : Nat)) = _
  unfold Z.val
  rw [Int.natCast_ediv, Int.natCast_ediv]
  omega

lemma fastSqrt_correct (n : Nat) : fastSqrt n = Nat.sqrt n := by
  unfold fastSqrt
  dsimp only
  simp only [Bool.cond_eq_ite, Nat.ble_eq]
  split
  · split
    · rfl
    · exact Nat.eq_sqrt.mpr ⟨by assumption, lt_of_not_ge (by assumption)⟩
  · rfl

lemma invEnd_val (b : Z) (upper : Bool) :
    (invEnd b upper).val =
      if upper then (4503599627370496 + b.val - 1) / b.val
      else 4503599627370496 / b.val := by
  unfold invEnd
  dsimp only
  simp only [Bool.cond_eq_ite, Nat.ble_eq]
  change Z.val (if 1 ≤ b.p - b.m then _ else _) = _
  split
  · have h : (↑(b.p - b.m : Nat) : Int) = b.val := by unfold Z.val; omega
    cases upper
    · change ((↑(4503599627370496 / (b.p - b.m) : Nat) : Int) - ↑(0 : Nat)) =
        4503599627370496 / b.val
      rw [Int.natCast_ediv, h]
      norm_num
    · change ((↑((4503599627370495 + (b.p - b.m)) / (b.p - b.m) : Nat) : Int) -
        ↑(0 : Nat)) = (4503599627370496 + b.val - 1) / b.val
      rw [Int.natCast_ediv, Int.natCast_add, h]
      norm_num
      congr 1
      omega
  · exact ofInt_val _

def toI (a : I) : Cert.I := ⟨a.l.val, a.r.val⟩

@[simp] lemma toI_mk (l r : Z) : toI ⟨l,r⟩ = ⟨l.val,r.val⟩ := rfl
@[simp] lemma lo_val (a : I) : a.l.val = (toI a).l := rfl
@[simp] lemma hi_val (a : I) : a.r.val = (toI a).r := rfl

@[simp] lemma toI_pt (z : Z) : toI (pt z) = Cert.pt z.val := rfl
@[simp] lemma toI_cI (z : Int) : toI (cI z) = Cert.cI z := by
  simp [cI, Cert.cI, Cert.pt, Cert.D0]

@[simp] lemma toI_ineg (a : I) : toI (ineg a) = Cert.ineg (toI a) := by
  simp [ineg, Cert.ineg]
@[simp] lemma toI_iadd (a b : I) : toI (iadd a b) = Cert.iadd (toI a) (toI b) := by
  simp [iadd, Cert.iadd]
@[simp] lemma toI_isub (a b : I) : toI (isub a b) = Cert.isub (toI a) (toI b) := by
  simp [isub, Cert.isub]

@[simp] lemma toI_ab (a : I) : a.ab.val = (toI a).ab := by
  simp [I.ab, Cert.I.ab]
@[simp] lemma toI_ma (a : I) : a.ma.val = (toI a).ma := by
  change (mx (mx a.l (ng a.r)) 0).val = _
  simp [Cert.I.ma]

@[simp] lemma toI_imul (a b : I) : toI (imul a b) = Cert.imul (toI a) (toI b) := by
  simp [imul, Cert.imul, Cert.down, Cert.D0]
@[simp] lemma toI_isq (a : I) : toI (isq a) = Cert.isq (toI a) := by
  simp [isq, Cert.isq, Cert.down, Cert.D0]

@[simp] lemma toI_idiv (a b : I) : toI (idiv a b) = Cert.idiv (toI a) (toI b) := by
  simp [idiv, Cert.idiv, invEnd_val, Cert.D0]

@[simp] lemma toI_cut (a b : I) : Option.map toI (a.cut b) = (toI a).cut (toI b) := by
  unfold I.cut Cert.I.cut
  dsimp only
  simp only [Bool.cond_eq_ite, bl_val]
  simp only [mx_val, mn_val, lo_val, hi_val]
  split <;> simp

@[simp] lemma toI_restrict (a : I) (l r : Z) :
    Option.map toI (a.restrictTo l r) = (toI a).restrictTo l.val r.val := by
  unfold I.restrictTo Cert.I.restrictTo
  simp only [Bool.cond_eq_ite, bl_val]
  split
  · exact toI_cut _ _
  · rfl

@[simp] lemma toI_zero (a : I) : a.zero = (toI a).zero := by
  apply Bool.eq_iff_iff.mpr
  simp only [I.zero, Cert.I.zero, Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq]
  change a.l.p ≤ a.l.m ∧ a.r.m ≤ a.r.p ↔
    (a.l.p : Int) - a.l.m ≤ 0 ∧ 0 ≤ (a.r.p : Int) - a.r.m
  omega

@[simp] lemma toI_half : toI half = Cert.half := by decide +kernel
@[simp] lemma toI_quarter : toI quarter = Cert.quarter := by decide +kernel
@[simp] lemma toI_eighth : toI eighth = Cert.eighth := by decide +kernel

private lemma isqZ_nat (i : Int) :
    Cert.isqZ i = (Nat.sqrt (i.toNat * 67108864) : Int) := by
  unfold Cert.isqZ
  split
  · simp [Int.toNat_eq_zero.mpr (by assumption : i ≤ 0)]
  · rfl

private lemma upper_nat (i : Int) (b : Nat) :
    (↑(cond (Nat.ble (i.toNat * 67108864) (b*b)) b b.succ) : Int) =
    if (b : Int) * b < i * Cert.D0 then (b : Int) + 1 else b := by
  simp only [Bool.cond_eq_ite, Nat.ble_eq, Cert.D0]
  have hmul : (↑(b*b : Nat) : Int) = (b : Int) * b := by push_cast; rfl
  have h : i.toNat * 67108864 ≤ b*b ↔ ¬ (b : Int)*b < i*67108864 := by omega
  simp only [h, ite_not]
  by_cases hb : (b : Int)*b < i*67108864 <;> simp [hb]

@[simp] lemma toI_irt (a : I) : toI (irt a) = Cert.irt (toI a) := by
  unfold irt Cert.irt
  dsimp only [toI, Z.val]
  rw [fastSqrt_correct, fastSqrt_correct, isqZ_nat, isqZ_nat]
  simp only [Int.toNat_sub, Int.natCast_zero, sub_zero]
  have hu := upper_nat ((a.r.p : Int) - a.r.m)
      (Nat.sqrt ((a.r.p - a.r.m) * 67108864))
  rw [Int.toNat_sub] at hu
  exact congrArg (Cert.I.mk _) hu

end Sphere.Work.M341.Far.Fast
