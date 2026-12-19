-- Adapted by inertia42 from rofmulc18k, #875, CC BY-NC 4.0.
-- Source at c252f461427af084ff1fab56f4d4961810c2d68f
-- formal/SphereWork/M342/Canon/CheckerEval.lean
-- Far-domain version with independent modules and declarations. See LICENSE and NOTICE.md.
import SphereWork.M341.Fast

/-!
The witness trees need only carry one small batch at a time. A parent
rejoins its verified children at a point in the closed interval.
-/

namespace Sphere.Work.M341.Far.Fast

inductive Cut where
  | leaf (t : Nat)
  | node (k : Nat) (m : Z) (left right : Cut)
  deriving Inhabited

def getCoord (b : Box) : Nat → I
  | 0 => b.d
  | 1 => b.x.g
  | 2 => b.x.W
  | 3 => b.x.b
  | 4 => b.x.c
  | 5 => b.x.a
  | 6 => b.y.g
  | 7 => b.y.W
  | 8 => b.y.b
  | 9 => b.y.c
  | _ => b.y.a

def setCoordL (b : Box) (k : Nat) (m : Z) : Box :=
  match k with
  | 0 => { b with d := { b.d with r := m } }
  | 1 => { b with x := { b.x with g := { b.x.g with r := m } } }
  | 2 => { b with x := { b.x with W := { b.x.W with r := m } } }
  | 3 => { b with x := { b.x with b := { b.x.b with r := m } } }
  | 4 => { b with x := { b.x with c := { b.x.c with r := m } } }
  | 5 => { b with x := { b.x with a := { b.x.a with r := m } } }
  | 6 => { b with y := { b.y with g := { b.y.g with r := m } } }
  | 7 => { b with y := { b.y with W := { b.y.W with r := m } } }
  | 8 => { b with y := { b.y with b := { b.y.b with r := m } } }
  | 9 => { b with y := { b.y with c := { b.y.c with r := m } } }
  | _ => { b with y := { b.y with a := { b.y.a with r := m } } }

def setCoordR (b : Box) (k : Nat) (m : Z) : Box :=
  match k with
  | 0 => { b with d := { b.d with l := m } }
  | 1 => { b with x := { b.x with g := { b.x.g with l := m } } }
  | 2 => { b with x := { b.x with W := { b.x.W with l := m } } }
  | 3 => { b with x := { b.x with b := { b.x.b with l := m } } }
  | 4 => { b with x := { b.x with c := { b.x.c with l := m } } }
  | 5 => { b with x := { b.x with a := { b.x.a with l := m } } }
  | 6 => { b with y := { b.y with g := { b.y.g with l := m } } }
  | 7 => { b with y := { b.y with W := { b.y.W with l := m } } }
  | 8 => { b with y := { b.y with b := { b.y.b with l := m } } }
  | 9 => { b with y := { b.y with c := { b.y.c with l := m } } }
  | _ => { b with y := { b.y with a := { b.y.a with l := m } } }

def mkLay (W g f b c a : I) : Lay :=
  { zeroLay with W := W, g := g, f := f, b := b, c := c, a := a }

def rootBox (n : Nat) : Box :=
  let d : I := ⟨↑(67108864 * n / 100 : Nat), ↑((67108864 * (n + 1) + 99) / 100 : Nat)⟩
  let l := mkLay ⟨0,50331648⟩ ⟨0,33554432⟩ ⟨0,50331648⟩
    ⟨0,16777216⟩ ⟨-25165824,25165824⟩ ⟨0,41943040⟩
  ⟨d, l, l⟩

def interior (b : Box) (k : Nat) (m : Z) : Bool :=
  k < 11 && bl (getCoord b k).l m && bl m (getCoord b k).r

def accepted (b : Box) : Cut → Bool
  | .leaf t => 1 ≤ t && (chkOpt b t false).isNone
  | .node k m l r =>
    interior b k m && accepted (setCoordL b k m) l && accepted (setCoordR b k m) r

def Eliminated (b : Box) : Prop := ∃ t, accepted b t = true

theorem join {b : Box} (k : Nat) (m : Z) (hg : interior b k m = true)
    (hl : Eliminated (setCoordL b k m)) (hr : Eliminated (setCoordR b k m)) :
    Eliminated b := by
  obtain ⟨l, hL⟩ := hl
  obtain ⟨r, hR⟩ := hr
  exact ⟨.node k m l r, by simp [accepted, hg, hL, hR]⟩

end Sphere.Work.M341.Far.Fast
