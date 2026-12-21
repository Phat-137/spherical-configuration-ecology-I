import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S127 : MTree := (.split 136004041 (.split 135711639 (.split 135555663 (.split 135477669 (.split 135438669 .leaf (.split 135458169 .leaf .leaf)) (.split 135516666 (.split 135497167 .leaf .leaf) (.split 135536165 .leaf .leaf))) (.split 135633654 (.split 135594659 (.split 135575161 .leaf .leaf) (.split 135614156 .leaf .leaf)) (.split 135672647 (.split 135653151 .leaf .leaf) (.split 135692143 .leaf .leaf)))) (.split 135848102 (.split 135770125 (.split 135731134 .leaf (.split 135750630 .leaf .leaf)) (.split 135809114 (.split 135789620 .leaf .leaf) (.split 135828609 .leaf .leaf))) (.split 135926074 (.split 135887089 (.split 135867596 .leaf .leaf) (.split 135906582 .leaf .leaf)) (.split 135965058 (.split 135945566 .leaf .leaf) (.split 135984549 .leaf .leaf))))) (.split 136296381 (.split 136140475 (.split 136062515 (.split 136023533 .leaf (.split 136043024 .leaf .leaf)) (.split 136101496 (.split 136082006 .leaf .leaf) (.split 136120985 .leaf .leaf))) (.split 136218429 (.split 136179453 (.split 136159964 .leaf .leaf) (.split 136198941 .leaf .leaf)) (.split 136257405 (.split 136237917 .leaf .leaf) (.split 136276893 .leaf .leaf)))) (.split 136432783 (.split 136354841 (.split 136315868 .leaf (.split 136335354 .leaf .leaf)) (.split 136393813 (.split 136374327 .leaf .leaf) (.split 136413299 .leaf .leaf))) (.split 136510723 (.split 136471753 (.split 136452268 .leaf .leaf) (.split 136491238 .leaf .leaf)) (.split 136549690 (.split 136530206 .leaf .leaf) (.split 136569174 .leaf .leaf))))))

private theorem ok_S127 : checkMTree witness_S127 135419169 136588657 = true := by
  decide +kernel

theorem sound_S127 {v : ℝ} (hv : (135419169 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (136588657 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S127 hv

end Sphere.Work.M813
