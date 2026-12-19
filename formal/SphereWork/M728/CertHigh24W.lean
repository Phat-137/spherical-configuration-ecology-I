import SphereWork.M728.Cert.High24W_0

namespace Sphere.Proofs.M728Work
open SideCover Sphere.Work.M728

theorem coverHigh24W :
    ∀ x, inBox ![⟨153931627888, 549755813888⟩, ⟨153931627888, 384830069722⟩, ⟨0, 1099511627776⟩, ⟨0, 1099511627776⟩] x → highDomain4 x →
      (-1191 : ℝ) / 200 < sideHighPower 24 (highSideTerms (Real.pi * x 0) (Real.pi * x 1) (Real.pi * x 2) (Real.pi * x 3)) +
        ((204 : ℝ) / 5) * (x 2 + x 3 - 1) :=
  Cert.High24W_0.cover

end Sphere.Proofs.M728Work
