import SphereWork.M342.NearCoverCanon
import SphereWork.M342.NearCTreeValid

/-!
# M342 near four-root coverage assembly (checker-soundness conditional)

Combines the canonical near-root coverage interface (`NearCoverCanon`) with
the kernel-checked validity of the four translated greedy split trees
(`NearCTreeValid`).  The only remaining premise is checker soundness on the
near domain, either unguarded or guarded by `BoxNearGood`.
-/

set_option maxRecDepth 1000000

namespace Sphere.Work.M342.NearAssembly

open Sphere.Work.M341.Cert
open Sphere.Work.M341.Cover
open Sphere.Work.M342.NearCoverCanon
open Sphere.Work.M342.NearCTree

/-- Near four-root exclusion from the greedy near CTree certificate, assuming
checker soundness for positive rounds on feasible near 13-vectors. -/
theorem greedyCTrees_near_exclusion_of_check
    (feasible : (Fin 13 → ℝ) → Prop)
    (hchk : ∀ (B : Box) (t : Nat) (y : Fin 13 → ℝ),
      1 ≤ t → (chkOpt B t false).isNone = true → feasible y → CertRealInside B y → False)
    (hcert : ∀ k : Fin 4,
      Sphere.Work.M341.Cert.checkTree (rootBox ((k.val : Int) + 1)) (greedyCTrees k) = true)
    (y : Fin 13 → ℝ) (hfeas : feasible y)
    (hd0 : 1 / 100 ≤ y 0) (hd1 : y 0 ≤ 1 / 20) (hcrude : CrudeBounds y) : False :=
  nearRootExclusion_of_cert_on_pos (fun _ : Box => True) feasible
    (fun B t y ht _ hnone hf hins => hchk B t y ht hnone hf hins)
    (fun _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ => trivial)
    (fun _ => trivial) greedyCTrees
    (fun k => greedyCTrees_valid k) hcert y hfeas hd0 hd1 hcrude

/-- Guarded near four-root exclusion: checker soundness is required only on
`BoxNearGood` boxes. -/
theorem greedyCTrees_near_exclusion_of_check_on
    (feasible : (Fin 13 → ℝ) → Prop)
    (hchk : ∀ (B : Box) (t : Nat) (y : Fin 13 → ℝ),
      1 ≤ t → BoxNearGood B → (chkOpt B t false).isNone = true →
      feasible y → CertRealInside B y → False)
    (hcert : ∀ k : Fin 4,
      Sphere.Work.M341.Cert.checkTree (rootBox ((k.val : Int) + 1)) (greedyCTrees k) = true)
    (y : Fin 13 → ℝ) (hfeas : feasible y)
    (hd0 : 1 / 100 ≤ y 0) (hd1 : y 0 ≤ 1 / 20) (hcrude : CrudeBounds y) : False :=
  nearRootExclusion_of_cert_on_pos BoxNearGood feasible hchk
    (fun B k m hk hm1 hm2 h => boxNearGood_setCoordL hk ⟨hm1, hm2⟩ h)
    (fun B k m hk hm1 hm2 h => boxNearGood_setCoordR hk ⟨hm1, hm2⟩ h)
    (fun i => boxNearGood_rootBox (by omega) (by omega))
    greedyCTrees (fun k => greedyCTrees_valid k) hcert y hfeas hd0 hd1 hcrude

end Sphere.Work.M342.NearAssembly
