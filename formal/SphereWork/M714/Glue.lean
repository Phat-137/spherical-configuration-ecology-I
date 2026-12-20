import SphereWork.M714.LowerTree
import SphereWork.M714.Joint
import SphereProofs.M404
namespace Sphere.M714Work
open Sphere.Tasks

def Region (large top : Bool) (l u : Grid) : Prop :=
  if top then Closed large l u else Moving.Lower large l u

theorem Region.of_closed {large top : Bool} {l u : Grid}
    (h : Closed large l u) : Region large top l u := by
  cases top
  · exact fun x hx _ => h x hx
  · exact h

theorem Region.join {large top : Bool} {l u hl lu : Grid} (i : Fin 6)
    (high : Region large top hl u) (low : Region large top l lu)
    (ok : decide ((∀ j, hl j = Function.update l i (middle l u i) j) ∧
      (∀ j, lu j = Function.update u i (middle l u i) j)) = true) : Region large top l u := by
  obtain ⟨h,k⟩ := of_decide_eq_true ok
  rw [funext h] at high
  rw [funext k] at low
  cases top
  · exact LowerTree.join i high low
  · exact M714Work.join i high low

theorem Region.finish (bal : M711)
    (a : Region false false (rootLo false false) (rootHi false false))
    (b : Region false true (rootLo false true) (rootHi false true))
    (c : Region true false (rootLo true false) (rootHi true false))
    (d : Region true true (rootLo true true) (rootHi true true)) : M714 := by
  apply LowerTree.complete bal
  intro large top
  cases large <;> cases top
  · exact a
  · exact b
  · exact c
  · exact d

theorem Region.byCode {large top : Bool} {l u : Grid} (bal : M711) (code : Nat)
    (h : Dispatch.verify large l u (Dispatch.select code) = true) : Region large top l u :=
  Region.of_closed (Dispatch.verify_sound (route := Dispatch.select code) Sphere.Proofs.verifiedM404 bal h)

theorem Region.byPair {large top : Bool} {l u : Grid} (n : Nat)
    (ok : Moving.full l u large n = true) : Region large top l u :=
  Region.of_closed (Moving.full_closed Sphere.Proofs.verifiedM404 ok)

theorem Region.descend {large : Bool} {l u : Grid}
    (ok : Moving.down l u large = true) : Region large false l u :=
  Moving.down_closed Sphere.Proofs.verifiedM404 ok

end Sphere.M714Work
#print axioms Sphere.M714Work.Region.finish
