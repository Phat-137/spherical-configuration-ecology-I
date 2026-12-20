import SphereWork.M733.Prune
import SphereWork.M733.Pack
import SphereWork.M733.Reserve
namespace Sphere.M733Proof.Mid
open Sphere.Tasks
lemma Input.discard {a : Input} {b : Box} (cover : a.o.spans b)
    (ok : (a.ok && a.reject) = true) : Covers b Target := by
  intro p t ht inside
  obtain ⟨x,hx,hc⟩ := Window.params cover inside
  obtain ⟨valid,reject⟩ := Bool.and_eq_true_iff.mp ok
  exact prune hx ht (a.sound ht hx hc valid) reject

def Ready (p : Pose) (rows : List Row) := ∀ u : Triple, (∀ w ∈ rows, fits p w u) →
  let t : Trial := ⟨p,u.x,u.y,u.z⟩
  0 < t.eval t.H1 ∧
  (∀ n : ℕ, 2 ≤ n → n < 23 → ∃ a, t.Precise n a ∧ 0 < t.eval (t.order a)) ∧
  ∃ s g w v r, Reserve t s g w v r

lemma Ready.sector {p : Pose} {rows : List Row} {a b c : Triple} {v : Rates} {x y z : ℝ}
    (map : Ready p rows) (ok : ∀ w ∈ rows, Certified w a b c v x y z) :
    Sector ![p.h,p.k,p.d] a.vec b.vec c.vec (Pass p) := by
  apply velocity ok
  intro u hu
  obtain ⟨h,orders,s,g,w,v,r,res⟩ := map u hu
  exact Trial.test23 res h orders

lemma Input.keep {a : Input} {b : Box} (cover : a.o.spans b) (ok : a.ok)
    (cert : ∀ (p : Pose) (t : ℝ) (x : Coord), (t=1 ∨ t= -1) → (∀ i, |x i| ≤ 1) → a.Fits x p t →
      Narrow p → Configuration p.cloud → 0 ≤ p.h → 0.280 < maxDot p.cloud →
      Sectors p.h p.k p.d (Pass p)) : Covers b Target := by
  intro p t ht inside
  obtain ⟨x,hx,hc⟩ := Window.params cover inside
  exact cert p t x ht hx (a.sound ht hx hc ok)
#print axioms Input.discard
#print axioms Ready.sector
end Sphere.M733Proof.Mid
