import SphereWork.M341.Core.StageTop
import SphereWork.M341.PhaseSound
import SphereWork.M341.Realize

/-!
The geometric argument keeps the thirteen scaled coordinates corresponding
to the two layers and their common deficit d. The initial enclosures come
from M336–M338. The full contraction and phase tests use M339 and M340.
This last step changes the representation of the validated trees only.
-/
namespace Sphere.Work.M341.Far

open Sphere.Tasks

theorem exclusion (hM336 : M336) (hM337 : M337) (hM338 : M338)
    (hM339 : M339) (hM340 : M340)
    (h : ∀ i : Fin 20, Fast.Eliminated (Fast.rootBox (5 + i.val))) :
    M341 := by
  have roots : ∀ i : Fin 20, ∃ t,
      Cover.CTreeValidAtPos (Cert.rootBox (5 + (i.val : Int))) t ∧
      Cert.checkTree (Cert.rootBox (5 + (i.val : Int))) t = true := by
    intro i
    simpa only [Fast.decodeRoot, Int.natCast_add, show ((5 : Nat) : Int) = 5 from rfl] using Fast.realize (h i)
  choose certs valid checked using roots
  exact Top.verifiedM341_of_phase_cert hM336 hM337 hM338 hM339 hM340
    (Geometry.phaseSound hM338 hM340) certs valid checked

end Sphere.Work.M341.Far
