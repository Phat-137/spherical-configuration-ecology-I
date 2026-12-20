import SphereWork.M733.Forest
import SphereWork.M733.CompleteCell
namespace Sphere.M733Proof.Mid
open Forest
open Archive
theorem adaptiveLeaf {r : Region} {f : FrameBox} {l : Ledger} {tab : Table}
    {u : Plan} {inp : Input} {s4 s5 s6 : ℤ}
    (fee : f.checks inp s4 s5 s6 = true) (valid : l.Good)
    (quad : Quad tab (f.reject l)) (system : tab.System inp u)
    (reg : inp.regular = true) (clip : inp.clipAll u.a = true)
    (ok : (spans inp.o r && inp.ok && signed s4 (r 4) && signed s5 (r 5) &&
      signed s6 (r 6)) = true) : Valid r :=
  Forest.useV (FrameBox.complete fee valid quad system reg clip) ok
#print axioms adaptiveLeaf

theorem adaptiveJoin (a : Valid r0) (b : Valid r1) :
    Sphere.Tasks.M202 → Sphere.Tasks.M401 → Sphere.Tasks.M201 → Sphere.Tasks.M733 :=
  Forest.complete a b
#print axioms adaptiveJoin
end Sphere.M733Proof.Mid
