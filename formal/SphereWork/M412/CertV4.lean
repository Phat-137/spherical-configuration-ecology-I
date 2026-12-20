import SphereWork.M412.Mono
import SphereWork.M412.Mono2

set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable section
open scoped BigOperators
namespace Sphere.Proofs.M412Cert
open Sphere.Work.M412
private def plan_V4c : Plan2 := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork (.fork .leaf .leaf) (.fork .leaf (.fork (.fork (.fork .leaf (.fork .leaf .leaf)) .leaf) (.fork .leaf .leaf)))))))) (.fork .leaf (.swap (.fork .leaf .leaf)))) (.fork (.swap (.fork .leaf (.swap (.fork .leaf .leaf)))) .leaf)) .leaf) (.fork .leaf .leaf)) .leaf) (.fork .leaf .leaf)) (.fork (.fork (.fork (.fork .leaf .leaf) (.fork (.swap (.fork .leaf (.fork (.fork .leaf .leaf) (.fork .leaf (.fork (.fork (.fork .leaf (.swap (.fork .leaf .leaf))) (.swap (.fork (.fork .leaf (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)) .leaf))) (.fork .leaf .leaf)))))) (.fork .leaf .leaf))) .leaf) (.fork (.swap (.fork (.swap (.fork .leaf .leaf)) .leaf)) .leaf))) (.fork (.fork (.fork (.fork (.fork .leaf (.fork .leaf (.fork (.fork .leaf .leaf) (.fork .leaf (.fork (.fork (.fork .leaf (.swap (.fork .leaf .leaf))) (.swap (.fork (.fork .leaf (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)) .leaf))) (.fork .leaf .leaf)))))) (.fork .leaf (.swap (.fork .leaf .leaf)))) (.fork (.swap (.fork .leaf .leaf)) .leaf)) (.fork .leaf .leaf)) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf (.fork .leaf (.fork (.fork .leaf .leaf) (.fork .leaf (.fork (.fork .leaf .leaf) .leaf))))) (.fork .leaf .leaf)) (.fork (.swap (.fork .leaf .leaf)) .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)))

def V4c : List (List Int) := [[29900050616484, -570988823064066, 9054535269745359, -22424837401214154, 16000000000000000], [-570988823064066, -5247485186294430, 3744050319518202, 0, 0], [9054535269745359, 3744050319518202, 0, 0, 0], [-22424837401214154, 0, 0, 0, 0], [16000000000000000, 0, 0, 0, 0]]

theorem V_4_nonneg (u v : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ evalMono2Z 4 V4c u v := by
  have hsquare : Square 4 V4c := by
    unfold Square; constructor
    · rfl
    · intro i hi; interval_cases i <;> rfl
  have hchk : check2Z plan_V4c (bern2Z 4 V4c) = true := by decide +kernel
  have h := check2Z_sound plan_V4c (bern2Z 4 V4c) 4 (square_bern2Z hsquare) hchk u v hu0 hu1 hv0 hv1
  rw [bernEval2_bern2Z 4 (by norm_num) (by norm_num) hsquare u v] at h
  have hfac : (0:ℝ) < (Lbin 4 : ℝ) * (Lbin 4 : ℝ) := by norm_num [Lbin]
  exact nonneg_of_mul_nonneg_right h hfac


end Sphere.Proofs.M412Cert
end
