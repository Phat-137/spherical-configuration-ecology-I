import SphereWork.M728.CoverTree
import SphereWork.M728.FastCheckers
import SphereWork.M728.LowMomentBridge

/-! Compact binary-tree certificate combinators for `M728` side coverings.
Each shard verifies small `STree` subtrees (≤ 64 leaves per `private theorem`)
and stitches sub-boxes with `split_box` in `O(1)` kernel work. -/
namespace Sphere.Proofs.M728Work
namespace SideCover

open FastCheckers

inductive STree where
  | leaf (dep : Nat)
  | split (i : Fin 4) (m : Int) (L R : STree)

def checkSTree (chk : AngularBox → Nat → Bool) (B : AngularBox) : STree → Bool
  | .leaf dep => chk B dep
  | .split i m L R =>
    if checkSTree chk (lowerHalf B i m) L then checkSTree chk (upperHalf B i m) R else false

theorem checkSTree_sound {chk : AngularBox → Nat → Bool} {P : AngularPoint → Prop}
    (hs : ∀ B dep, chk B dep = true → ∀ x, inBox B x → P x)
    (B : AngularBox) (T : STree) (h : checkSTree chk B T = true) :
    ∀ x, inBox B x → P x := by
  induction T generalizing B with
  | leaf dep => exact hs B dep h
  | split i m L R ihL ihR =>
    unfold checkSTree at h
    split_ifs at h with hL
    exact fun x hx => (split_cover hx i m).elim (ihL _ hL x) (ihR _ h x)

theorem split_box {P : AngularPoint → Prop} {B : AngularBox} (i : Fin 4) (m : Int)
    (hL : ∀ x, inBox (lowerHalf B i m) x → P x)
    (hR : ∀ x, inBox (upperHalf B i m) x → P x) :
    ∀ x, inBox B x → P x :=
  fun x hx => (split_cover hx i m).elim (hL x) (hR x)

theorem box_congr {P : AngularPoint → Prop} {B1 B2 : AngularBox}
    (h : ∀ j : Fin 4, B1 j = B2 j) (hp : ∀ x, inBox B2 x → P x) :
    ∀ x, inBox B1 x → P x := by
  have heq : B1 = B2 := funext h
  exact heq ▸ hp

theorem low_join_thresholds_bumped (j : LowRow) (delta t xl xr l r f : ℝ)
    (hsum : t + xl + xr = 2)
    (hF : lowFixed j < f + lowLambda j * t)
    (hL : requiredSide j + delta < l + lowLambda j * (xl - 1))
    (hR : requiredSide j + delta < r + lowLambda j * (xr - 1)) :
    requiredResidue j + 2 * delta < f + l + r := by
  have hA : lowLambda j * t + lowLambda j * (xl - 1) + lowLambda j * (xr - 1) = 0 := by
    calc _ = lowLambda j * (t + xl + xr - 2) := by ring
      _ = 0 := by rw [hsum]; ring
  unfold requiredSide at hL hR
  linarith only [hL, hR, hF, hA]

end SideCover
end Sphere.Proofs.M728Work
