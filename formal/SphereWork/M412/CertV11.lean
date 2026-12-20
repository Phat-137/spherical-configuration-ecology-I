import SphereWork.M412.Mono
import SphereWork.M412.Mono2

set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable section
open scoped BigOperators
namespace Sphere.Proofs.M412Cert
open Sphere.Work.M412
private def plan_V11c : Plan2 := (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork (.fork (.fork (.fork .leaf .leaf) (.fork .leaf (.fork (.fork .leaf .leaf) .leaf))) .leaf) .leaf))))) .leaf) (.fork .leaf .leaf)) .leaf) .leaf) (.swap (.fork (.fork (.fork (.fork .leaf (.fork .leaf (.swap (.fork .leaf (.fork (.fork .leaf .leaf) (.swap (.fork (.swap (.fork (.fork (.fork (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf .leaf)))) .leaf) (.fork (.swap (.fork .leaf .leaf)) .leaf)) .leaf)) .leaf))))))) .leaf) (.fork .leaf .leaf)) .leaf))) (.fork (.fork (.fork (.fork (.fork .leaf (.fork .leaf (.swap (.fork .leaf (.fork (.fork .leaf .leaf) (.swap (.fork (.swap (.fork (.fork (.fork (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf .leaf)))) .leaf) (.fork (.swap (.fork .leaf .leaf)) .leaf)) .leaf)) .leaf))))))) .leaf) (.fork .leaf .leaf)) .leaf) (.fork (.fork (.fork (.fork (.fork .leaf (.fork .leaf (.fork (.fork (.fork .leaf (.fork .leaf (.fork (.fork .leaf .leaf) (.fork .leaf (.fork (.fork (.fork (.fork .leaf .leaf) (.fork .leaf .leaf)) .leaf) .leaf))))) .leaf) (.fork .leaf .leaf)))) .leaf) .leaf) .leaf) .leaf)))

def V11c : List (List Int) := [[206588419802156259780908627736, -2190677421457297258211703576258, 18757972121596235505821655991944, -25574367185579075002027505289585, 0, 0, 0, 0, 0, 0, 0, 102400000000000000000000000000000], [-2190677421457297258211703576258, -10640798548716158563179621069234, 7086149069723837544382973855181, 0, 0, 0, 0, 0, 0, 0, 0, 0], [18757972121596235505821655991944, 7086149069723837544382973855181, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [-25574367185579075002027505289585, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [102400000000000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

theorem V_11_nonneg (u v : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ evalMono2Z 11 V11c u v := by
  have hsquare : Square 11 V11c := by
    unfold Square; constructor
    · rfl
    · intro i hi; interval_cases i <;> rfl
  have hchk : check2Z plan_V11c (bern2Z 11 V11c) = true := by decide +kernel
  have h := check2Z_sound plan_V11c (bern2Z 11 V11c) 11 (square_bern2Z hsquare) hchk u v hu0 hu1 hv0 hv1
  rw [bernEval2_bern2Z 11 (by norm_num) (by norm_num) hsquare u v] at h
  have hfac : (0:ℝ) < (Lbin 11 : ℝ) * (Lbin 11 : ℝ) := by norm_num [Lbin]
  exact nonneg_of_mul_nonneg_right h hfac


end Sphere.Proofs.M412Cert
end
