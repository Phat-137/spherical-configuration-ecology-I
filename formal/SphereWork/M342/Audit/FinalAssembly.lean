import SphereWork.M342.Audit.NearCheckerSound
import SphereWork.M342.NearAssemblyCover

/-!
# M342 conditional final assembly

Combines the canonical near checker soundness (`chkOpt_sound_pos_near_providers`),
the near crude-bounds provider, and the d5/m1 four-root greedy certificate
coverage.  The only remaining premise is the canonical kernel evaluation of
the four greedy trees:
`∀ k : Fin 4, checkTree (rootBox (k+1)) (greedyCTrees k) = true`.
-/

noncomputable section
open scoped RealInnerProductSpace BigOperators

namespace Sphere.Work.M342.Audit

open Sphere.Tasks
open Sphere.Work.M341
open Sphere.Work.M341.Cert
open Sphere.Work.M341.Cover
open Sphere.Work.M341.Assembly

/-- The near fixed-point hull `[1/100,1/20]` is inside the upper-only hull
`d ≤ 1/4` used by `BoxHiGood`. -/
lemma boxNearGood_to_boxHiGood {B : Box}
    (h : Sphere.Work.M342.NearCoverCanon.BoxNearGood B) : BoxHiGood B := by
  unfold Sphere.Work.M342.NearCoverCanon.BoxNearGood at h
  unfold BoxHiGood
  have hle : (D0 * 5 + 99) / 100 ≤ (D0 * 25 + 99) / 100 := by
    norm_num [Sphere.Work.M341.Cert.D0]
  exact le_trans h.2 hle

theorem verifiedM342_of_checkTree
    (hM336 : M336) (hM337 : M337) (hM338 : M338)
    (hM339 : M339) (hM340 : M340)
    (hcert : ∀ k : Fin 4,
      Sphere.Work.M341.Cert.checkTree
        (Sphere.Work.M341.Cert.rootBox ((k.val : Int) + 1))
        (Sphere.Work.M342.NearCTree.greedyCTrees k) = true) :
    M342 := by
  intro X h hcap hbh hd
  obtain ⟨Y, Z, hbest, hle⟩ := hM336 X h hcap hbh
  let y : Fin 13 → ℝ := Sphere.Work.M341.Assembly.mkY Y Z h
  have hy0 : y 0 = 1 - h := rfl
  have hfeas : FeasibleNear y :=
    ⟨⟨X, h, Y, Z, hcap, hbh, hbest, hle, rfl⟩,
      by rw [hy0]; exact hd.1, by rw [hy0]; exact hd.2⟩
  have hcrude : Sphere.Work.M341.Cover.CrudeBounds y :=
    crude_bounds_near hM337 hbest hd.1 hd.2
  have hchk : ∀ (B : Box) (t : Nat) (z : Fin 13 → ℝ),
      1 ≤ t → Sphere.Work.M342.NearCoverCanon.BoxNearGood B →
      (Sphere.Work.M341.Cert.chkOpt B t false).isNone = true →
      FeasibleNear z → Sphere.Work.M341.Cover.CertRealInside B z → False := by
    intro B t z ht hBN hnone hf hi
    exact chkOpt_sound_pos_near_providers hM337 hM338 hM339 hM340
      B t z ht (boxNearGood_to_boxHiGood hBN) hnone hf hi
  exact Sphere.Work.M342.NearAssembly.greedyCTrees_near_exclusion_of_check_on
    (feasible := FeasibleNear) hchk hcert y hfeas hd.1 hd.2 hcrude

end Sphere.Work.M342.Audit
