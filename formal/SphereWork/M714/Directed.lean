import SphereWork.M714.Glue
import SphereWork.M714.Clash
namespace Sphere.M714Work
open Sphere.Tasks Sphere.M715
set_option maxHeartbeats 1800000

/-- Bit i records the preselected side of hinge i. -/
def directed (mask : Nat) (g t : Fin 12 → Q) (s m : Q) : Bool :=
  decide (0 ≤ s.lo ∧ 0 < (s.add m).lo ∧ ∀ i, (g i).hi ≤ 0 ∨
    if mask.testBit i.val then
      0 ≤ ((m.sub (s.mul (t i))).add (hinge g (fun j => (t j).neg) i)).lo
    else 0 ≤ (hinge g t i).lo)

theorem directed_sound {mask : Nat} {g t : Fin 12 → Q} {s m : Q}
    (h : directed mask g t s m = true) : gate g t s m = true := by
  simp only [directed,gate,decide_eq_true_eq] at *
  refine ⟨h.1,h.2.1,?_⟩
  intro i
  rcases h.2.2 i with a|a
  · exact .inl a
  · right
    split at a
    · exact .inr a
    · exact .inl a

namespace Moving
def Bundle.directed (b : Bundle) (mask : Nat) (B : Q) : Bool :=
  decide (0 < (b.s 7).lo ∧ (b.t 7).hi + 1 < M715.R.S ∧ 0 ≤ B.lo ∧
     ∀ i, (0 ≤ (b.g i).lo ∨ (b.t 7).hi + 1 ≤ (b.t i).lo) ∧
       ((b.g i).hi ≤ 0 ∨ if mask.testBit i.val then
          (b.flip.all i = true ∧ 0 ≤ B.lo+b.flip.cost i)
        else (b.all i = true ∧ 0 ≤ b.cost i)))

theorem Bundle.directed_sound {b : Bundle} {mask : Nat} {B : Q}
    (h : b.directed mask B = true) : b.passes B = true := by
  simp only [Bundle.directed,Bundle.passes,decide_eq_true_eq] at *
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  intro i
  refine ⟨(h.2.2.2 i).1,?_⟩
  rcases (h.2.2.2 i).2 with a|a
  · exact .inl a
  · right
    split at a
    · exact .inr a
    · exact .inl a

def fullVia (mask : Nat) (l u : Grid) (large : Bool) (n : Nat) :=
  let c := refineBox (cell l u) large
  let e := (clip c large).trim large
  let z := toChart c e
  let T := (c 3).lift
  let U := (c 4).lift
  let L := (c 5).lift
  let η := M715.R.rat n 2
  let D := (delta c (mean c e)).lift
  let b := gather z T U L D η (slopePlus c e).lift (slopeMinus c e).lift (C c).lift (fun i => (centredT c e i).lift)
  decide (n ≠ 16 ∧ 0 ≤ l 3 ∧ 0 ≤ l 4 ∧ 0 < (rough e).lo ∧ 0 < (mean c e).lo ∧
    0 < z.m.lo ∧ 0 < (M715.R.two.mul z.m).lo ∧ 0 < z.r.lo ∧ 0 < (M715.R.two.mul (uvI z)).lo ∧
    0 < (M715.R.two.mul z.ell.square).lo ∧ 0 < (uvI z).lo) &&
    b.directed mask (B1I z T U L η)

def downVia (mask : Nat) (l u : Grid) (large : Bool) :=
  let c := refineBox (cell l u) large
  let e := (clip c large).trim large
  let z := toChart c e
  let T := (c 3).lift
  let U := (c 4).lift
  let L := (c 5).lift
  decide (0 ≤ l 3 ∧ 0 ≤ l 4 ∧ 0 < (rough e).lo ∧ 0 < (mean c e).lo ∧
    0 < z.m.lo ∧ 0 < z.u.lo) &&
    directed mask (downI z) (fun i => (centredT c e i).lift) (mass 16 z).pos (moment 16 z T U L)

end Moving

def sharpOKVia (mask : Nat) (l u : Grid) (large : Bool) (α β μ : ℤ) :=
  let c := refineBox (cell l u) large
  let e := (clip c large).trim large
  let z := toChart c e
  let A := RV α
  let B := RV β
  let M := RV μ
  decide (0 ≤ l 3 ∧ 0 ≤ l 4 ∧ 0 < (rough e).lo ∧ 0 < (mean c e).lo ∧ z.safe) &&
    directed mask (z.g A B M) (fun i => (centredT c e i).lift) (massI z A B) (secondI z A B M)


theorem Region.usePair {large top : Bool} {l u : Grid} (n mask : Nat)
    (ok : Moving.fullVia mask l u large n = true) : Region large top l u := by
  apply Region.byPair n
  rw [Moving.fullVia] at ok
  rw [Moving.full]
  obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp ok
  exact Bool.and_eq_true_iff.mpr ⟨p,Moving.Bundle.directed_sound q⟩

theorem Region.useDown {large : Bool} {l u : Grid} (mask : Nat)
    (ok : Moving.downVia mask l u large = true) : Region large false l u := by
  apply Region.descend
  rw [Moving.downVia] at ok
  rw [Moving.down]
  obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp ok
  exact Bool.and_eq_true_iff.mpr ⟨p,directed_sound q⟩

theorem Region.useAxis {large top : Bool} {l u : Grid} (α β μ : ℤ) (mask : Nat)
    (ok : sharpOKVia mask l u large α β μ = true) : Region large top l u := by
  apply Region.of_closed
  apply sharp_closed (α := α) (β := β) (μ := μ) Sphere.Proofs.verifiedM404
  rw [sharpOKVia] at ok
  rw [sharpOK]
  obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp ok
  exact Bool.and_eq_true_iff.mpr ⟨p,directed_sound q⟩

theorem Region.fx {large top : Bool} {l u : Grid}
    (ok : checkFx l u large = true) : Region large top l u := Region.of_closed (checkFx_closed ok)

end Sphere.M714Work
