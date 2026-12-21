import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S123 : MTree := (.split 131374920 (.split 131081183 (.split 130944072 (.split 130865712 (.split 130826530 .leaf (.split 130846121 .leaf .leaf)) (.split 130904893 (.split 130885303 .leaf .leaf) (.split 130924483 .leaf .leaf))) (.split 131002837 (.split 130963661 .leaf (.split 130983249 .leaf .leaf)) (.split 131042011 (.split 131022424 .leaf .leaf) (.split 131061597 .leaf .leaf)))) (.split 131218273 (.split 131139939 (.split 131100769 .leaf (.split 131120354 .leaf .leaf)) (.split 131179107 (.split 131159523 .leaf .leaf) (.split 131198690 .leaf .leaf))) (.split 131296601 (.split 131257439 (.split 131237856 .leaf .leaf) (.split 131277020 .leaf .leaf)) (.split 131335761 (.split 131316181 .leaf .leaf) (.split 131355341 .leaf .leaf))))) (.split 131668553 (.split 131511962 (.split 131433655 (.split 131394499 .leaf (.split 131414077 .leaf .leaf)) (.split 131472809 (.split 131453233 .leaf .leaf) (.split 131492386 .leaf .leaf))) (.split 131590261 (.split 131551112 (.split 131531537 .leaf .leaf) (.split 131570686 .leaf .leaf)) (.split 131629408 (.split 131609834 .leaf .leaf) (.split 131648980 .leaf .leaf)))) (.split 131805550 (.split 131727269 (.split 131688125 .leaf (.split 131707697 .leaf .leaf)) (.split 131766410 (.split 131746840 .leaf .leaf) (.split 131785980 .leaf .leaf))) (.split 131883824 (.split 131844688 (.split 131825119 .leaf .leaf) (.split 131864257 .leaf .leaf)) (.split 131922960 (.split 131903392 .leaf .leaf) (.split 131942527 .leaf .leaf))))))

private theorem ok_S123 : checkMTree witness_S123 130806937 131962093 = true := by
  decide +kernel

theorem sound_S123 {v : ℝ} (hv : (130806937 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (131962093 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S123 hv

end Sphere.Work.M813
