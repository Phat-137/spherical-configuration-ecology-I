import SphereWork.M733.ArchivePack
namespace Sphere.M733Proof.Mid.Archive
open Sphere.M733.Batch

def select (e : Array ℤ) (w : ℤ) (i : ℕ) (v : ℤ) : ℤ :=
  (if w < 0 then -v else v) - (if i%8=0 then e[i/8]?.getD 0 else 0)

def slots (e : Array ℤ) (w : ℤ) : List ℤ → ℕ → List ℤ
  | [], _ => []
  | v::vs, i => select e w i v :: slots e w vs (i+1)

def checkList : List ℤ → Bool
  | [] => true
  | v::vs => decide (v.natAbs < Sphere.M733.Batch.O) && checkList vs

def packList : List ℤ → ℕ
  | [] => 0
  | v::vs => (v + Sphere.M733.Batch.O).toNat + B * packList vs

lemma list_ok (vs : List ℤ) (f : ℕ → ℤ) (e : Array ℤ) (w : ℤ) (i : ℕ)
    (hf : ∀ j, f j = select e w (j+i) (vs[j]?.getD 0))
    (h : checkList (slots e w vs i) = true) :
    (∀ j, j < vs.length → (f j).natAbs < Sphere.M733.Batch.O) ∧
    packList (slots e w vs i) = pack vs.length (encode f) := by
  induction vs generalizing f i with
  | nil => exact ⟨by simp,rfl⟩
  | cons v vs ih =>
    simp only [slots,checkList,Bool.and_eq_true,decide_eq_true_eq] at h
    have f0 : f 0 = select e w i v := by simpa using hf 0
    obtain ⟨hb,hp⟩ := ih (fun j => f (j+1)) (i+1) (by
      intro j
      rw [hf,show j+1+i = j+(i+1) by omega]
      simp) h.2
    constructor
    · intro j hj
      cases j with
      | zero => rw [f0]; exact h.1
      | succ j => exact hb _ (by simpa using hj)
    · rw [slots,packList,List.length_cons,pack,hp]
      simp only [encode,f0]
      rfl

def Col.sign (c : Col) (w : ℤ) (p : ℕ) :=
  let xs := slots c.error w c.value.toList 0
  checkList xs && decide (p = packList xs)

lemma sign_ok {c : Col} {w : ℤ} {p : ℕ} (h : c.sign w p = true) :
    safe c.value.size (c.slot w) = true ∧
    p = pack c.value.size (encode (c.slot w)) := by
  simp only [Col.sign,Bool.and_eq_true,decide_eq_true_eq] at h
  have eq : ∀ j, c.slot w j = select c.error w (j+0) (c.value.toList[j]?.getD 0) := by
    intro j
    simp [Col.slot,Col.term,Term.column,select]
    rfl
  obtain ⟨hb,hp⟩ := list_ok _ _ _ _ _ eq h.1
  rw [Array.length_toList] at hb hp
  exact ⟨decide_eq_true (fun j => hb j j.isLt),h.2.trans hp⟩

def Col.fast (c : Col) (n p m : ℕ) :=
  decide (n = c.value.size) && c.sign 0 p && c.sign (-1) m

lemma fastLink {c : Col} {p m n : ℕ} {cs : List Col} {ps ms : List ℕ}
    (h : c.fast n p m = true) (t : Linked n cs ps ms) :
    Linked n (c::cs) (p::ps) (m::ms) := by
  apply Linked.cons _ t
  simp only [Col.fast,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [h.1.1]
  obtain ⟨hp,ep⟩ := sign_ok h.1.2
  obtain ⟨hm,em⟩ := sign_ok h.2
  simp [Col.test,hp,hm,ep,em]
end Sphere.M733Proof.Mid.Archive
