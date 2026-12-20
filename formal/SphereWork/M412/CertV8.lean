import SphereWork.M412.Mono
import SphereWork.M412.Mono2

set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable section
open scoped BigOperators
namespace Sphere.Proofs.M412Cert
open Sphere.Work.M412
private def plan_V8c : Plan2 := (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf (.fork .leaf (.fork (.fork .leaf .leaf) (.fork .leaf (.fork (.fork (.fork (.fork .leaf .leaf) (.fork .leaf .leaf)) .leaf) .leaf))))) .leaf) (.fork .leaf .leaf)) .leaf) .leaf) (.swap (.fork (.fork (.fork (.fork .leaf (.fork .leaf (.swap (.fork .leaf (.fork (.fork .leaf .leaf) (.swap (.fork (.fork (.fork .leaf .leaf) (.fork (.fork (.swap (.fork (.fork (.fork .leaf (.fork .leaf .leaf)) (.fork .leaf .leaf)) .leaf)) .leaf) .leaf)) .leaf))))))) (.fork .leaf .leaf)) (.fork .leaf .leaf)) .leaf))) (.fork (.fork (.fork (.fork (.fork .leaf (.fork .leaf (.swap (.fork .leaf (.fork (.fork .leaf .leaf) (.swap (.fork (.fork (.fork .leaf .leaf) (.fork (.fork (.swap (.fork (.fork (.fork .leaf (.fork .leaf .leaf)) (.fork .leaf .leaf)) .leaf)) .leaf) .leaf)) .leaf))))))) (.fork .leaf .leaf)) (.fork .leaf .leaf)) .leaf) (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) (.fork .leaf (.fork (.fork (.fork (.fork .leaf (.swap (.fork .leaf .leaf))) (.swap (.fork (.fork .leaf (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)) .leaf))) .leaf) .leaf))) .leaf) .leaf) .leaf) .leaf)))

def V8c : List (List Int) := [[131459905469317771112346, -1445107361800665117590397, 12885044499335619002526561, -18532465479140290452019926, 0, 0, 0, 0, 25600000000000000000000000], [-1445107361800665117590397, -7279541292242007168783030, 4871047940433744536059578, 0, 0, 0, 0, 0, 0], [12885044499335619002526561, 4871047940433744536059578, 0, 0, 0, 0, 0, 0, 0], [-18532465479140290452019926, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [25600000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0]]

theorem V_8_nonneg (u v : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ evalMono2Z 8 V8c u v := by
  have hsquare : Square 8 V8c := by
    unfold Square; constructor
    · rfl
    · intro i hi; interval_cases i <;> rfl
  have hchk : check2Z plan_V8c (bern2Z 8 V8c) = true := by decide +kernel
  have h := check2Z_sound plan_V8c (bern2Z 8 V8c) 8 (square_bern2Z hsquare) hchk u v hu0 hu1 hv0 hv1
  rw [bernEval2_bern2Z 8 (by norm_num) (by norm_num) hsquare u v] at h
  have hfac : (0:ℝ) < (Lbin 8 : ℝ) * (Lbin 8 : ℝ) := by norm_num [Lbin]
  exact nonneg_of_mul_nonneg_right h hfac


end Sphere.Proofs.M412Cert
end
