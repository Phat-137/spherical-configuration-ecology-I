import SphereWork.M714.Angles

namespace Sphere.M714Work
open Sphere.Tasks

/-- The off-line exporter chooses an evaluator, so the kernel runs no fallback search. -/
inductive Route
  | cheap (code : Nat)
  | direct
  | shrink
  | radial
  | torque
  | centred

def evaluate (large : Bool) (l u : Grid) : Route → Bool
  | .cheap code => checked l u code large
  | .direct => checkClip l u large
  | .shrink => tight l u large
  | .radial => strong l u large
  | .torque => checkAngle l u large
  | .centred => check6 l u large

theorem evaluate_sound {large : Bool} {l u : Grid} {route : Route} (bal : M711)
    (ok : evaluate large l u route = true) : Closed large l u := by
  cases route with
  | cheap c => exact of_checked (c := c) bal ok
  | direct => exact clip_closed bal ok
  | shrink => exact tight_closed bal ok
  | radial => exact strong_closed bal ok
  | torque => exact angle_closed bal ok
  | centred => exact check6_closed ok

inductive Block
  | leaf (route : Route)
  | split (axis : Fin 6) (upper lower : Block)

def replay (large : Bool) (l u : Grid) : Block → Bool
  | .leaf r => evaluate large l u r
  | .split i a b =>
      replay large (Function.update l i (middle l u i)) u a &&
      replay large l (Function.update u i (middle l u i)) b

theorem replay_sound {large : Bool} {l u : Grid} {t : Block} (bal : M711)
    (ok : replay large l u t = true) : Closed large l u := by
  induction t generalizing l u with
  | leaf r => exact evaluate_sound (route := r) bal ok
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

theorem shard_sound {s : Shard} (bal : M711) (ok : s.check = true) : s.result :=
  replay_sound (t := s.t) bal ok

theorem batch_sound {ss : List Shard} (bal : M711) (ok : ss.all Shard.check = true) :
    ∀ s ∈ ss, s.result := fun s hs => shard_sound bal (List.all_eq_true.mp ok s hs)

end Sphere.M714Work
