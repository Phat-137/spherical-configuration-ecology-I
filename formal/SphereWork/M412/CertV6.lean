import SphereWork.M412.Mono
import SphereWork.M412.Mono2

set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable section
open scoped BigOperators
namespace Sphere.Proofs.M412Cert
open Sphere.Work.M412
private def plan_V6c : Plan2 := (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf (.fork .leaf (.fork (.swap (.fork .leaf (.fork (.fork .leaf (.fork .leaf (.swap (.fork .leaf (.fork .leaf (.fork .leaf (.fork (.fork .leaf .leaf) (.fork .leaf (.fork .leaf .leaf))))))))) (.fork .leaf .leaf)))) (.fork (.swap (.fork .leaf (.swap (.fork .leaf .leaf)))) .leaf)))) .leaf) (.fork .leaf .leaf)) .leaf) .leaf) (.swap (.fork (.fork (.fork (.fork .leaf (.fork .leaf (.swap (.fork .leaf (.fork (.fork .leaf .leaf) (.swap (.fork (.fork .leaf (.fork (.fork (.fork (.fork .leaf .leaf) (.fork .leaf .leaf)) .leaf) .leaf)) .leaf))))))) (.fork .leaf (.swap (.fork .leaf .leaf)))) (.fork .leaf .leaf)) .leaf))) (.fork (.fork (.fork (.fork (.fork .leaf (.fork .leaf (.swap (.fork .leaf (.fork (.fork .leaf .leaf) (.swap (.fork (.fork .leaf (.fork (.fork (.fork (.fork .leaf .leaf) (.fork .leaf .leaf)) .leaf) .leaf)) .leaf))))))) (.fork .leaf (.swap (.fork .leaf .leaf)))) (.fork .leaf .leaf)) .leaf) (.fork (.fork (.fork (.fork (.fork (.fork .leaf (.swap (.fork (.swap (.fork .leaf .leaf)) .leaf))) (.swap (.fork (.fork (.fork .leaf .leaf) (.fork (.fork (.fork (.fork (.swap (.fork (.fork (.fork .leaf .leaf) (.fork .leaf .leaf)) .leaf)) .leaf) .leaf) .leaf) .leaf)) .leaf))) .leaf) .leaf) .leaf) .leaf)))

def V6c : List (List Int) := [[4178428842200017815, -50343143800777924743, 493034194518755278131, -784919439020535050547, 0, 0, 640000000000000000000], [-50343143800777924743, -275314301365050820926, 186625589021096175063, 0, 0, 0, 0], [493034194518755278131, 186625589021096175063, 0, 0, 0, 0, 0], [-784919439020535050547, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [640000000000000000000, 0, 0, 0, 0, 0, 0]]

theorem V_6_nonneg (u v : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ evalMono2Z 6 V6c u v := by
  have hsquare : Square 6 V6c := by
    unfold Square; constructor
    · rfl
    · intro i hi; interval_cases i <;> rfl
  have hchk : check2Z plan_V6c (bern2Z 6 V6c) = true := by decide +kernel
  have h := check2Z_sound plan_V6c (bern2Z 6 V6c) 6 (square_bern2Z hsquare) hchk u v hu0 hu1 hv0 hv1
  rw [bernEval2_bern2Z 6 (by norm_num) (by norm_num) hsquare u v] at h
  have hfac : (0:ℝ) < (Lbin 6 : ℝ) * (Lbin 6 : ℝ) := by norm_num [Lbin]
  exact nonneg_of_mul_nonneg_right h hfac


end Sphere.Proofs.M412Cert
end
