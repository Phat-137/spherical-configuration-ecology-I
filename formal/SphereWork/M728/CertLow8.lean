import SphereWork.M728.Cert.Low8_0
import SphereWork.M728.Cert.Low8_1
import SphereWork.M728.Cert.Low8_2
import SphereWork.M728.Cert.Low8_3
import SphereWork.M728.Cert.Low8_4
import SphereWork.M728.Cert.Low8_5
import SphereWork.M728.Cert.Low8_6
import SphereWork.M728.Cert.Low8_7

namespace Sphere.Proofs.M728Work
open SideCover Sphere.Tasks Sphere.Work.M728

theorem coverLow8 (ref : ∀ n, normalizedJ n = referenceRadical n) :
    ∀ x, inBox ![⟨153931627888, 549755813888⟩, ⟨153931627888, 549755813888⟩, ⟨0, 1099511627776⟩, ⟨0, 1099511627776⟩] x → lowDomain x →
      requiredSide (3 : LowRow) + (11 : ℝ) / 100 <
        lowBase (3 : LowRow) x + sixResidueSum (3 : LowRow) x :=
  (split_box (2 : Fin 4) (549755813888 : Int) (box_congr (fun i => by fin_cases i <;> rfl) ((split_box (3 : Fin 4) (549755813888 : Int) (box_congr (fun i => by fin_cases i <;> rfl) ((split_box (0 : Fin 4) (351843720888 : Int) (box_congr (fun i => by fin_cases i <;> rfl) (Cert.Low8_0.cover ref)) (box_congr (fun i => by fin_cases i <;> rfl) ((split_box (1 : Fin 4) (351843720888 : Int) (box_congr (fun i => by fin_cases i <;> rfl) ((split_box (2 : Fin 4) (274877906944 : Int) (box_congr (fun i => by fin_cases i <;> rfl) ((split_box (3 : Fin 4) (274877906944 : Int) (box_congr (fun i => by fin_cases i <;> rfl) (Cert.Low8_1.cover ref)) (box_congr (fun i => by fin_cases i <;> rfl) (Cert.Low8_2.cover ref))))) (box_congr (fun i => by fin_cases i <;> rfl) (Cert.Low8_3.cover ref))))) (box_congr (fun i => by fin_cases i <;> rfl) (Cert.Low8_4.cover ref)))))))) (box_congr (fun i => by fin_cases i <;> rfl) ((split_box (0 : Fin 4) (351843720888 : Int) (box_congr (fun i => by fin_cases i <;> rfl) (Cert.Low8_5.cover ref)) (box_congr (fun i => by fin_cases i <;> rfl) (Cert.Low8_6.cover ref)))))))) (box_congr (fun i => by fin_cases i <;> rfl) (Cert.Low8_7.cover ref)))

end Sphere.Proofs.M728Work
