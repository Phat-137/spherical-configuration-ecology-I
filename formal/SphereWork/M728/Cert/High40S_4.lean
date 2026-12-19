import SphereWork.M728.LowParamsData

namespace Sphere.Proofs.M728Work.Cert.High40S_4

open FastCheckers SideCover ParamsData Sphere.Work.M728

def P (x : AngularPoint) : Prop := highDomain4 x →
  (-99 : ℝ) / 20 < sideHighPower 40 (highSideTerms (Real.pi * x 0) (Real.pi * x 1) (Real.pi * x 2) (Real.pi * x 3)) + ((68 : ℝ) / 1) * (x 2 + x 3 - 1)

private theorem chk_sound (B : AngularBox) (dep : Nat) (h : fhighLeafCheck 40 lamHigh40S tgtHigh40S B dep = true) :
    ∀ x, inBox B x → P x :=
  fun x hx hd => fhighLeafCheck_sound (by decide) (by decide) lamHigh40S_sound tgtHigh40S_sound h hx hd

private theorem leaf_0  : ∀ x, inBox ![⟨153931627888, 384830069722⟩, ⟨153931627888, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨824633720832, 1099511627776⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨153931627888, 384830069722⟩, ⟨153931627888, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨824633720832, 1099511627776⟩] (.leaf 5) (by decide +kernel)
  exact h

theorem cover  : ∀ x, inBox ![⟨153931627888, 384830069722⟩, ⟨153931627888, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨824633720832, 1099511627776⟩] x → highDomain4 x → (-99 : ℝ) / 20 < sideHighPower 40 (highSideTerms (Real.pi * x 0) (Real.pi * x 1) (Real.pi * x 2) (Real.pi * x 3)) + ((68 : ℝ) / 1) * (x 2 + x 3 - 1) := leaf_0

end Sphere.Proofs.M728Work.Cert.High40S_4
