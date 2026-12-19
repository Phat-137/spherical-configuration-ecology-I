import SphereWork.M733.ArchiveData
namespace Sphere.M733Proof.Mid.Archive
open Sphere.M733.Batch

def Col.slot (c : Col) (w : ℤ) := (c.term w).column.2

def safe (n : ℕ) (f : ℕ → ℤ) :=
  decide (∀ i : Fin n, (f i).natAbs < Sphere.M733.Batch.O)

def Col.test (c : Col) (n p m : ℕ) :=
  decide (p = pack n (encode (c.slot 0)) ∧ m = pack n (encode (c.slot (-1)))) &&
    safe n (c.slot 0) && safe n (c.slot (-1))

inductive Linked (n : ℕ) : List Col → List ℕ → List ℕ → Prop
  | nil : Linked n [] [] []
  | cons {c p m cs ps ms} (h : Col.test c n p m = true)
      (t : Linked n cs ps ms) : Linked n (c::cs) (p::ps) (m::ms)

def linear : List ℕ → List ℕ → ℕ
  | c::cs,u::us => c*u + linear cs us
  | _,_ => 0

def accumulate (x : ℕ) : List ℕ → List ℕ → ℕ
  | c::cs,u::us => accumulate (x+c*u) cs us
  | _,_ => x

def packed : List ℕ → List ℕ → ℕ
  | c::cs,u::us => accumulate (c*u) cs us
  | _,_ => 0

lemma accumulate_ok (x : ℕ) (cs us : List ℕ) :
    accumulate x cs us = x + linear cs us := by
  induction cs generalizing x us with
  | nil => cases us <;> simp [accumulate,linear]
  | cons c cs ih =>
    cases us <;> simp [accumulate,linear,ih,Nat.add_assoc]

lemma packed_ok (cs us : List ℕ) : packed cs us = linear cs us := by
  cases cs <;> cases us <;> simp [packed,linear,accumulate_ok]

lemma single {n p m : ℕ} {c : Col} (h : c.test n p m = true) (u : ℤ) :
    (∀ i, i < n → ((c.term u).column.2 i).natAbs < Sphere.M733.Batch.O) ∧
    p*u.toNat + m*(-u).toNat = u.natAbs * pack n (encode (c.term u).column.2) := by
  simp only [Col.test,safe,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hp,hm⟩,hp'⟩,hm'⟩ := h
  by_cases e : u < 0
  · have eq : (c.term u).column.2 = c.slot (-1) := by
      funext i; simp [Col.slot,Term.column,Col.term,e]
    rw [eq]; refine ⟨fun i hi => hm' ⟨i,hi⟩,?_⟩
    rw [show u.toNat=0 by omega,show (-u).toNat=u.natAbs by omega,hm,Nat.mul_zero,Nat.zero_add,Nat.mul_comm]
  · have eq : (c.term u).column.2 = c.slot 0 := by
      funext i; simp [Col.slot,Term.column,Col.term,e]
    rw [eq]; refine ⟨fun i hi => hp' ⟨i,hi⟩,?_⟩
    rw [show (-u).toNat=0 by omega,show u.toNat=u.natAbs by omega,hp,Nat.mul_zero,Nat.add_zero,Nat.mul_comm]

lemma Linked.use {n : ℕ} {cs : List Col} {ps ms : List ℕ} (h : Linked n cs ps ms)
    {us : List ℤ} (len : cs.length = us.length) :
    bounded n ((terms cs us).map Term.column) ∧
    packed ps (us.map Int.toNat) + packed ms (us.map (fun w => (-w).toNat)) =
      Sphere.M733.Batch.dot n ((terms cs us).map Term.column) ∧
    mass ((terms cs us).map Term.column) = (us.map (fun w => w.natAbs*Sphere.M733.Batch.O)).sum := by
  simp only [packed_ok]
  induction h generalizing us with
  | nil => cases us <;> simp_all [bounded,terms,linear,Sphere.M733.Batch.dot,mass]
  | @cons c p m cs ps ms h _ ih =>
    cases us with
    | nil => simp at len
    | cons u us =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      obtain ⟨hc,he,hg⟩ := ih len
      obtain ⟨h1,h2⟩ := single h u
      change bounded n ((c.term u).column::(terms cs us).map Term.column) ∧ _
      refine ⟨?_,?_,?_⟩
      · intro col hcol
        rcases List.mem_cons.mp hcol with rfl|hcol
        · exact h1
        · exact hc col hcol
      · change p*u.toNat + linear ps (us.map Int.toNat) +
            (m*(-u).toNat + linear ms (us.map (fun w => (-w).toNat))) =
            u.natAbs * pack n (encode (c.term u).column.2) + Sphere.M733.Batch.dot n ((terms cs us).map Term.column)
        rw [Nat.add_add_add_comm,h2,he]
      · change u.natAbs*Sphere.M733.Batch.O + mass ((terms cs us).map Term.column) = _
        rw [hg,List.map_cons,List.sum_cons]

end Sphere.M733Proof.Mid.Archive
