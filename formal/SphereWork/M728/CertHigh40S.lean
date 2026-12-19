import SphereWork.M728.Cert.High40S_0
import SphereWork.M728.Cert.High40S_1
import SphereWork.M728.Cert.High40S_2
import SphereWork.M728.Cert.High40S_3
import SphereWork.M728.Cert.High40S_4
import SphereWork.M728.Cert.High40S_5
import SphereWork.M728.Cert.High40S_6

namespace Sphere.Proofs.M728Work
open SideCover Sphere.Work.M728

theorem coverHigh40S :
    ∀ x, inBox ![⟨153931627888, 384830069722⟩, ⟨153931627888, 549755813888⟩, ⟨0, 1099511627776⟩, ⟨0, 1099511627776⟩] x → highDomain4 x →
      (-99 : ℝ) / 20 < sideHighPower 40 (highSideTerms (Real.pi * x 0) (Real.pi * x 1) (Real.pi * x 2) (Real.pi * x 3)) +
        ((68 : ℝ) / 1) * (x 2 + x 3 - 1) :=
  (split_box (2 : Fin 4) (549755813888 : Int) (box_congr (fun i => by fin_cases i <;> rfl) ((split_box (3 : Fin 4) (549755813888 : Int) (box_congr (fun i => by fin_cases i <;> rfl) (Cert.High40S_0.cover)) (box_congr (fun i => by fin_cases i <;> rfl) ((split_box (1 : Fin 4) (351843720888 : Int) (box_congr (fun i => by fin_cases i <;> rfl) ((split_box (2 : Fin 4) (274877906944 : Int) (box_congr (fun i => by fin_cases i <;> rfl) (Cert.High40S_1.cover)) (box_congr (fun i => by fin_cases i <;> rfl) ((split_box (3 : Fin 4) (824633720832 : Int) (box_congr (fun i => by fin_cases i <;> rfl) ((split_box (0 : Fin 4) (269380848805 : Int) (box_congr (fun i => by fin_cases i <;> rfl) (Cert.High40S_2.cover)) (box_congr (fun i => by fin_cases i <;> rfl) (Cert.High40S_3.cover))))) (box_congr (fun i => by fin_cases i <;> rfl) (Cert.High40S_4.cover)))))))) (box_congr (fun i => by fin_cases i <;> rfl) (Cert.High40S_5.cover)))))))) (box_congr (fun i => by fin_cases i <;> rfl) (Cert.High40S_6.cover)))

end Sphere.Proofs.M728Work
