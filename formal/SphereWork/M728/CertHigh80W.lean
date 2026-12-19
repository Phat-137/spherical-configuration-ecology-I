import SphereWork.M728.Cert.High80W_0

set_option maxRecDepth 4096
namespace Sphere.Proofs.M728Work
open SideCover Sphere.Work.M728

theorem coverHigh80W :
    ∀ x, inBox ![⟨153931627888, 549755813888⟩, ⟨153931627888, 384830069722⟩, ⟨0, 1099511627776⟩, ⟨0, 1099511627776⟩] x → highDomain4 x →
      (-55 : ℝ) / 2 < sideHighPower 80 (highSideTerms (Real.pi * x 0) (Real.pi * x 1) (Real.pi * x 2) (Real.pi * x 3)) +
        ((136 : ℝ) / 1) * (x 2 + x 3 - 1) :=
  Cert.High80W_0.cover

end Sphere.Proofs.M728Work
