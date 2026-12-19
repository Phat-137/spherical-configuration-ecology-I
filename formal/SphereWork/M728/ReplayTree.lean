import SphereWork.M728.CoverTree
import Mathlib.Data.Fin.VecNotation

namespace Sphere.Proofs.M728Work

abbrev ReplayState := AngularBox × Nat

def splitWidth (B : AngularBox) (i : Fin 4) : Int :=
  ((B i).hi-(B i).lo) * (if i.val<2 then 3 else 2)

private def prefer (B : AngularBox) (i j : Fin 4) : Fin 4 :=
  if splitWidth B i < splitWidth B j then j else i

/-- The numerical replay selects the first maximum of the four weighted widths. -/
def replayAxis (B : AngularBox) : Fin 4 := prefer B (prefer B (prefer B 0 1) 2) 3

def replayMid (A : DInterval) : Int := (A.lo+A.hi)/2

/-- Prefix encoding: true is a leaf, false is a split. The stack starts with the
    root; a split schedules its left child first. Every supplied bit is consumed. -/
def checkPreorder (checkLeaf : ReplayState → Bool) : List Bool → List ReplayState → Bool
  | [], todo => todo.isEmpty
  | _::_, [] => false
  | true::bits, node::todo => checkLeaf node && checkPreorder checkLeaf bits todo
  | false::bits, (B,d)::todo =>
    let i := replayAxis B
    let m := replayMid (B i)
    decide ((B i).lo < m ∧ m < (B i).hi ∧ d < 76) &&
      checkPreorder checkLeaf bits ((lowerHalf B i m,d+1)::(upperHalf B i m,d+1)::todo)

theorem checkPreorder_sound (checkLeaf : ReplayState → Bool) (P : AngularPoint → Prop)
    (hs : ∀ node, checkLeaf node = true → ∀ x, inBox node.1 x → P x)
    (bits : List Bool) (todo : List ReplayState) (h : checkPreorder checkLeaf bits todo = true)
    (node : ReplayState) (hn : node ∈ todo) (x : AngularPoint) (hx : inBox node.1 x) :
    P x := by
  induction bits generalizing todo node with
  | nil =>
    cases todo with
    | nil => simp at hn
    | cons a rest => simp [checkPreorder] at h
  | cons b bits ih =>
    cases todo with
    | nil => simp [checkPreorder] at h
    | cons head rest =>
      cases b with
      | true =>
        simp only [checkPreorder,Bool.and_eq_true] at h
        rcases List.mem_cons.mp hn with hm|hm
        · subst node
          exact hs head h.1 x hx
        · exact ih rest h.2 node hm hx
      | false =>
        rcases head with ⟨B,d⟩
        let i := replayAxis B
        let m := replayMid (B i)
        let l : ReplayState := (lowerHalf B i m,d+1)
        let r : ReplayState := (upperHalf B i m,d+1)
        have hc : checkPreorder checkLeaf bits (l::r::rest) = true := by
          simp only [checkPreorder,Bool.and_eq_true] at h
          exact h.2
        rcases List.mem_cons.mp hn with hm|hm
        · subst node
          rcases split_cover hx i m with hl|hr
          · exact ih (l::r::rest) hc l (by simp) hl
          · exact ih (l::r::rest) hc r (by simp) hr
        · exact ih (l::r::rest) hc node (by simp [hm]) hx

private def hexVal (c : Char) : Option Nat :=
  if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then some (c.toNat-48)
  else if 97 ≤ c.toNat ∧ c.toNat ≤ 102 then some (c.toNat-87) else none

private def decodeHex : List Char → Option (List Bool)
  | [] => some []
  | c::cs => do
    let k ← hexVal c
    let bs ← decodeHex cs
    return [k.testBit 3,k.testBit 2,k.testBit 1,k.testBit 0] ++ bs

private def decodeChunks : List String → Option (List Bool)
  | [] => some []
  | h::hs => do
    let p ← decodeHex h.toList
    let q ← decodeChunks hs
    return p++q

structure RecordedSide where
  exponent : Nat
  short : Bool
  nodes : Nat
  maxDepth : Nat
  cutLeaves : Nat
  directLeaves : Nat
  centerLeaves : Nat
  chunks : List String

def RecordedSide.unpack (r : RecordedSide) : Option (List Bool) := do
  let all ← decodeChunks r.chunks
  if r.nodes ≤ all.length ∧ all.length < r.nodes+8 then
    if (all.drop r.nodes).all (fun b => !b) then some (all.take r.nodes) else none
  else none

def sideRoot (short : Bool) : AngularBox :=
  ![⟨(DInterval.ofRat 14 100).lo,
      (if short then DInterval.ofRat 35 100 else DInterval.ofRat 1 2).hi⟩,
    ⟨(DInterval.ofRat 14 100).lo,(DInterval.ofRat 1 2).hi⟩,
    ⟨0,grid⟩,⟨0,grid⟩]

def RecordedSide.check (r : RecordedSide) (checkLeaf : ReplayState → Bool) : Bool :=
  match r.unpack with
  | none => false
  | some bs => checkPreorder checkLeaf bs [(sideRoot r.short,0)]

theorem RecordedSide.sound (r : RecordedSide) (checkLeaf : ReplayState → Bool)
    (P : AngularPoint → Prop)
    (hs : ∀ node, checkLeaf node = true → ∀ x, inBox node.1 x → P x)
    (h : r.check checkLeaf = true) (x : AngularPoint) (hx : inBox (sideRoot r.short) x) :
    P x := by
  cases he : r.unpack with
  | none => simp [RecordedSide.check,he] at h
  | some bits =>
    have hc : checkPreorder checkLeaf bits [(sideRoot r.short,0)] = true := by
      simpa [RecordedSide.check,he] using h
    exact checkPreorder_sound checkLeaf P hs bits [(sideRoot r.short,0)] hc
      (sideRoot r.short,0) (by simp) x hx

end Sphere.Proofs.M728Work
