import SphereWork.M714.Special
import SphereWork.M714.Sharp
import SphereWork.M714.Forest

namespace Sphere.M714Work.Dispatch
open Sphere.Tasks

inductive Branch
  | basic (r : Route)
  | tilt (n : Nat)
  | balanced
  | axis (da db dm : Int)
  | sharp (da db dm : Int)

def select (code : Nat) : Branch :=
  match code with
  | 5 => .basic .torque
  | 6 => .basic .centred
  | 7 => .tilt 0
  | 8 => .balanced
  | 9 => .tilt 1
  | 10 => .sharp 0 0 (-1)
  | 11 => .sharp 0 1 0
  | 12 => .sharp 0 1 (-1)
  | 13 => .sharp 1 0 0
  | 14 => .sharp 2 1 0
  | 15 => .sharp 2 1 (-1)
  | 16 => .tilt 16
  | _ => .basic .radial

def verify (large : Bool) (l u : Grid) : Branch → Bool
  | .basic r => evaluate large l u r
  | .tilt n => Moving.test l u large n
  | .balanced => Moving.special l u large
  | .axis a b m => axisOK l u large a b m
  | .sharp a b m => sharpOK l u large a b m

theorem verify_sound {large : Bool} {l u : Grid} {route : Branch} (old : M404) (bal : M711)
    (ok : verify large l u route = true) : Closed large l u := by
  cases route with
  | basic r => exact evaluate_sound (route := r) bal ok
  | tilt n => exact Moving.closed (n := n) old ok
  | balanced => exact Moving.special_closed old ok
  | sharp a b m => exact sharp_closed (α := a) (β := b) (μ := m) old ok
  | axis a b m => exact axis_closed (α := a) (β := b) (μ := m) old ok

inductive Block
  | leaf (route : Branch)
  | split (axis : Fin 6) (upper lower : Block)

def replay (large : Bool) (l u : Grid) : Block → Bool
  | .leaf r => verify large l u r
  | .split i a b =>
      replay large (Function.update l i (middle l u i)) u a &&
      replay large l (Function.update u i (middle l u i)) b

theorem replay_sound {large : Bool} {l u : Grid} {t : Block} (old : M404) (bal : M711)
    (ok : replay large l u t = true) : Closed large l u := by
  induction t generalizing l u with
  | leaf r => exact verify_sound (route := r) old bal ok
  | split i a b ha hb =>
    rw [replay,Bool.and_eq_true] at ok
    exact join i (ha ok.1) (hb ok.2)

/-- A shard exposes exactly its closed box, independently of the internal splits. -/
structure Shard where
  large : Bool
  l : Grid
  u : Grid
  t : Block

def Shard.check (s : Shard) := replay s.large s.l s.u s.t
def Shard.result (s : Shard) := Closed s.large s.l s.u

theorem shard_sound {s : Shard} (old : M404) (bal : M711) (ok : s.check = true) : s.result :=
  replay_sound (t := s.t) old bal ok

theorem batch_sound {ss : List Shard} (old : M404) (bal : M711) (ok : ss.all Shard.check = true) :
    ∀ s ∈ ss, s.result := fun s hs => shard_sound old bal (List.all_eq_true.mp ok s hs)

end Sphere.M714Work.Dispatch


#print axioms Sphere.M714Work.Dispatch.batch_sound
