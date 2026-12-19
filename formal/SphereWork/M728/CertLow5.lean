import SphereWork.M728.Cert.Low5_0
import SphereWork.M728.Cert.Low5_1
import SphereWork.M728.Cert.Low5_2
import SphereWork.M728.Cert.Low5_3
import SphereWork.M728.Cert.Low5_4
import SphereWork.M728.Cert.Low5_5
import SphereWork.M728.Cert.Low5_6
import SphereWork.M728.Cert.Low5_7
import SphereWork.M728.Cert.Low5_8
import SphereWork.M728.Cert.Low5_9
import SphereWork.M728.Cert.Low5_10
import SphereWork.M728.Cert.Low5_11
import SphereWork.M728.Cert.Low5_12
import SphereWork.M728.Cert.Low5_13
import SphereWork.M728.Cert.Low5_14
import SphereWork.M728.Cert.Low5_15

namespace Sphere.Proofs.M728Work
open SideCover Sphere.Tasks Sphere.Work.M728

theorem coverLow5 (ref : ∀ n, normalizedJ n = referenceRadical n) :
    ∀ x, inBox ![⟨153931627888, 549755813888⟩, ⟨153931627888, 549755813888⟩, ⟨0, 1099511627776⟩, ⟨0, 1099511627776⟩] x → lowDomain x →
      requiredSide (0 : LowRow) + (25 : ℝ) / 1000 <
        lowBase (0 : LowRow) x + sixResidueSum (0 : LowRow) x :=
  (split_box (2 : Fin 4) (549755813888 : Int) (box_congr (fun i => by fin_cases i <;> rfl) ((split_box (3 : Fin 4) (549755813888 : Int) (box_congr (fun i => by fin_cases i <;> rfl) ((split_box (0 : Fin 4) (351843720888 : Int) (box_congr (fun i => by fin_cases i <;> rfl) (Cert.Low5_0.cover ref)) (box_congr (fun i => by fin_cases i <;> rfl) ((split_box (1 : Fin 4) (351843720888 : Int) (box_congr (fun i => by fin_cases i <;> rfl) ((split_box (2 : Fin 4) (274877906944 : Int) (box_congr (fun i => by fin_cases i <;> rfl) ((split_box (3 : Fin 4) (274877906944 : Int) (box_congr (fun i => by fin_cases i <;> rfl) (Cert.Low5_1.cover ref)) (box_congr (fun i => by fin_cases i <;> rfl) ((split_box (0 : Fin 4) (450799767388 : Int) (box_congr (fun i => by fin_cases i <;> rfl) (Cert.Low5_2.cover ref)) (box_congr (fun i => by fin_cases i <;> rfl) ((split_box (1 : Fin 4) (252887674388 : Int) (box_congr (fun i => by fin_cases i <;> rfl) ((split_box (2 : Fin 4) (137438953472 : Int) (box_congr (fun i => by fin_cases i <;> rfl) ((split_box (3 : Fin 4) (412316860416 : Int) (box_congr (fun i => by fin_cases i <;> rfl) (Cert.Low5_3.cover ref)) (box_congr (fun i => by fin_cases i <;> rfl) (Cert.Low5_4.cover ref))))) (box_congr (fun i => by fin_cases i <;> rfl) (Cert.Low5_5.cover ref))))) (box_congr (fun i => by fin_cases i <;> rfl) (Cert.Low5_6.cover ref))))))))))) (box_congr (fun i => by fin_cases i <;> rfl) (Cert.Low5_7.cover ref))))) (box_congr (fun i => by fin_cases i <;> rfl) (Cert.Low5_8.cover ref)))))))) (box_congr (fun i => by fin_cases i <;> rfl) ((split_box (0 : Fin 4) (351843720888 : Int) (box_congr (fun i => by fin_cases i <;> rfl) ((split_box (1 : Fin 4) (351843720888 : Int) (box_congr (fun i => by fin_cases i <;> rfl) ((split_box (2 : Fin 4) (274877906944 : Int) (box_congr (fun i => by fin_cases i <;> rfl) (Cert.Low5_9.cover ref)) (box_congr (fun i => by fin_cases i <;> rfl) ((split_box (3 : Fin 4) (824633720832 : Int) (box_congr (fun i => by fin_cases i <;> rfl) ((split_box (0 : Fin 4) (252887674388 : Int) (box_congr (fun i => by fin_cases i <;> rfl) (Cert.Low5_10.cover ref)) (box_congr (fun i => by fin_cases i <;> rfl) (Cert.Low5_11.cover ref))))) (box_congr (fun i => by fin_cases i <;> rfl) (Cert.Low5_12.cover ref)))))))) (box_congr (fun i => by fin_cases i <;> rfl) (Cert.Low5_13.cover ref))))) (box_congr (fun i => by fin_cases i <;> rfl) (Cert.Low5_14.cover ref)))))))) (box_congr (fun i => by fin_cases i <;> rfl) (Cert.Low5_15.cover ref)))

end Sphere.Proofs.M728Work
