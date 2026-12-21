import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S131 : MTree := (.split 140597266 (.split 140305649 (.split 140169549 (.split 140091775 (.split 140052887 .leaf (.split 140072331 .leaf .leaf)) (.split 140130663 (.split 140111219 .leaf .leaf) (.split 140150106 .leaf .leaf))) (.split 140227878 (.split 140188992 .leaf (.split 140208435 .leaf .leaf)) (.split 140266763 (.split 140247321 .leaf .leaf) (.split 140286206 .leaf .leaf)))) (.split 140441742 (.split 140363975 (.split 140325091 .leaf (.split 140344533 .leaf .leaf)) (.split 140402858 (.split 140383417 .leaf .leaf) (.split 140422300 .leaf .leaf))) (.split 140519505 (.split 140480624 (.split 140461183 .leaf .leaf) (.split 140500065 .leaf .leaf)) (.split 140558386 (.split 140538945 .leaf .leaf) (.split 140577826 .leaf .leaf))))) (.split 140888848 (.split 140733343 (.split 140655586 (.split 140616706 .leaf (.split 140636146 .leaf .leaf)) (.split 140694465 (.split 140675025 .leaf .leaf) (.split 140713904 .leaf .leaf))) (.split 140811097 (.split 140772220 (.split 140752782 .leaf .leaf) (.split 140791658 .leaf .leaf)) (.split 140849971 (.split 140830534 .leaf .leaf) (.split 140869410 .leaf .leaf)))) (.split 141024910 (.split 140947161 (.split 140908285 .leaf (.split 140927723 .leaf .leaf)) (.split 140986035 (.split 140966598 .leaf .leaf) (.split 141005473 .leaf .leaf))) (.split 141102657 (.split 141063784 (.split 141044347 .leaf .leaf) (.split 141083221 .leaf .leaf)) (.split 141141529 (.split 141122093 .leaf .leaf) (.split 141160965 .leaf .leaf))))))

private theorem ok_S131 : checkMTree witness_S131 140033443 141180402 = true := by
  decide +kernel

theorem sound_S131 {v : ℝ} (hv : (140033443 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (141180402 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S131 hv

end Sphere.Work.M813
