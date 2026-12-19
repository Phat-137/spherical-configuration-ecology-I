import SphereWork.M728.Cert.Low17_0
import SphereWork.M728.Cert.Low17_1
import SphereWork.M728.Cert.Low17_2
import SphereWork.M728.Cert.Low17_3

namespace Sphere.Proofs.M728Work
open SideCover Sphere.Tasks Sphere.Work.M728

theorem coverLow17 (ref : ∀ n, normalizedJ n = referenceRadical n) :
    ∀ x, inBox ![⟨153931627888, 549755813888⟩, ⟨153931627888, 549755813888⟩, ⟨0, 1099511627776⟩, ⟨0, 1099511627776⟩] x → lowDomain x →
      requiredSide (12 : LowRow) + (35 : ℝ) / 100 <
        lowBase (12 : LowRow) x + sixResidueSum (12 : LowRow) x :=
  (split_box (2 : Fin 4) (549755813888 : Int) (box_congr (fun i => by fin_cases i <;> rfl) ((split_box (3 : Fin 4) (549755813888 : Int) (box_congr (fun i => by fin_cases i <;> rfl) (Cert.Low17_0.cover ref)) (box_congr (fun i => by fin_cases i <;> rfl) ((split_box (0 : Fin 4) (351843720888 : Int) (box_congr (fun i => by fin_cases i <;> rfl) (Cert.Low17_1.cover ref)) (box_congr (fun i => by fin_cases i <;> rfl) (Cert.Low17_2.cover ref)))))))) (box_congr (fun i => by fin_cases i <;> rfl) (Cert.Low17_3.cover ref)))

end Sphere.Proofs.M728Work
