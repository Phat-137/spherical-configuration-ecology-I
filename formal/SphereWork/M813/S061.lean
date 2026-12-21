import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S061 : MTree := (.split 47719532 (.split 47262066 (.split 47047887 (.split 46925298 (.split 46863950 .leaf (.split 46894628 .leaf .leaf)) (.split 46986612 (.split 46955960 .leaf .leaf) (.split 47017254 .leaf .leaf))) (.split 47139733 (.split 47078511 .leaf (.split 47109127 .leaf .leaf)) (.split 47200919 (.split 47170330 .leaf .leaf) (.split 47231497 .leaf .leaf)))) (.split 47475802 (.split 47353722 (.split 47292627 .leaf (.split 47323179 .leaf .leaf)) (.split 47414780 (.split 47384255 .leaf .leaf) (.split 47445295 .leaf .leaf))) (.split 47597739 (.split 47536789 (.split 47506300 .leaf .leaf) (.split 47567269 .leaf .leaf)) (.split 47658653 (.split 47628200 .leaf .leaf) (.split 47689096 .leaf .leaf))))) (.split 48174990 (.split 47932327 (.split 47810783 (.split 47749958 .leaf (.split 47780375 .leaf .leaf)) (.split 47871573 (.split 47841183 .leaf .leaf) (.split 47901954 .leaf .leaf))) (.split 48053729 (.split 47993045 (.split 47962691 .leaf .leaf) (.split 48023392 .leaf .leaf)) (.split 48114377 (.split 48084058 .leaf .leaf) (.split 48144688 .leaf .leaf)))) (.split 48386860 (.split 48265845 (.split 48205284 .leaf (.split 48235570 .leaf .leaf)) (.split 48326370 (.split 48296112 .leaf .leaf) (.split 48356620 .leaf .leaf))) (.split 48507737 (.split 48447316 (.split 48417092 .leaf .leaf) (.split 48477531 .leaf .leaf)) (.split 48568123 (.split 48537935 .leaf .leaf) (.split 48598302 .leaf .leaf))))))

private theorem ok_S061 : checkMTree witness_S061 46833262 48628473 = true := by
  decide +kernel

theorem sound_S061 {v : ℝ} (hv : (46833262 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (48628473 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S061 hv

end Sphere.Work.M813
