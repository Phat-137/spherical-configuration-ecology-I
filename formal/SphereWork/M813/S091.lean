import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S091 : MTree := (.split 92612866 (.split 92282761 (.split 92128528 (.split 92040340 (.split 91996232 .leaf (.split 92018287 .leaf .leaf)) (.split 92084439 (.split 92062391 .leaf .leaf) (.split 92106485 .leaf .leaf))) (.split 92194643 (.split 92150569 .leaf (.split 92172607 .leaf .leaf)) (.split 92238705 (.split 92216675 .leaf .leaf) (.split 92260734 .leaf .leaf)))) (.split 92436878 (.split 92348826 (.split 92304785 .leaf (.split 92326807 .leaf .leaf)) (.split 92392858 (.split 92370843 .leaf .leaf) (.split 92414869 .leaf .leaf))) (.split 92524891 (.split 92480889 (.split 92458885 .leaf .leaf) (.split 92502891 .leaf .leaf)) (.split 92568883 (.split 92546888 .leaf .leaf) (.split 92590876 .leaf .leaf))))) (.split 92942437 (.split 92766731 (.split 92678822 (.split 92634854 .leaf (.split 92656840 .leaf .leaf)) (.split 92722781 (.split 92700802 .leaf .leaf) (.split 92744757 .leaf .leaf))) (.split 92854604 (.split 92810673 (.split 92788703 .leaf .leaf) (.split 92832639 .leaf .leaf)) (.split 92898526 (.split 92876567 .leaf .leaf) (.split 92920483 .leaf .leaf)))) (.split 93096055 (.split 93008287 (.split 92964389 .leaf (.split 92986339 .leaf .leaf)) (.split 93052176 (.split 93030233 .leaf .leaf) (.split 93074116 .leaf .leaf))) (.split 93183786 (.split 93139925 (.split 93117991 .leaf .leaf) (.split 93161857 .leaf .leaf)) (.split 93227638 (.split 93205713 .leaf .leaf) (.split 93249561 .leaf .leaf))))))

private theorem ok_S091 : checkMTree witness_S091 91974174 93271480 = true := by
  decide +kernel

theorem sound_S091 {v : ℝ} (hv : (91974174 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (93271480 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S091 hv

end Sphere.Work.M813
