import SphereWork.M728.Cert.Low12_0
import SphereWork.M728.Cert.Low12_1
import SphereWork.M728.Cert.Low12_2
import SphereWork.M728.Cert.Low12_3

namespace Sphere.Proofs.M728Work
open SideCover Sphere.Tasks Sphere.Work.M728

theorem coverLow12 (ref : ∀ n, normalizedJ n = referenceRadical n) :
    ∀ x, inBox ![⟨153931627888, 549755813888⟩, ⟨153931627888, 549755813888⟩, ⟨0, 1099511627776⟩, ⟨0, 1099511627776⟩] x → lowDomain x →
      requiredSide (7 : LowRow) + (19 : ℝ) / 100 <
        lowBase (7 : LowRow) x + sixResidueSum (7 : LowRow) x :=
  (split_box (2 : Fin 4) (549755813888 : Int) (box_congr (fun i => by fin_cases i <;> rfl) ((split_box (3 : Fin 4) (549755813888 : Int) (box_congr (fun i => by fin_cases i <;> rfl) (Cert.Low12_0.cover ref)) (box_congr (fun i => by fin_cases i <;> rfl) ((split_box (0 : Fin 4) (351843720888 : Int) (box_congr (fun i => by fin_cases i <;> rfl) (Cert.Low12_1.cover ref)) (box_congr (fun i => by fin_cases i <;> rfl) (Cert.Low12_2.cover ref)))))))) (box_congr (fun i => by fin_cases i <;> rfl) (Cert.Low12_3.cover ref)))

end Sphere.Proofs.M728Work
