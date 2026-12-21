import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S129 : MTree := (.split 138302168 (.split 138010225 (.split 137873967 (.split 137796101 (.split 137757166 .leaf (.split 137776634 .leaf .leaf)) (.split 137835034 (.split 137815568 .leaf .leaf) (.split 137854501 .leaf .leaf))) (.split 137932364 (.split 137893433 .leaf (.split 137912898 .leaf .leaf)) (.split 137971294 (.split 137951829 .leaf .leaf) (.split 137990759 .leaf .leaf)))) (.split 138146471 (.split 138068618 (.split 138029689 .leaf (.split 138049154 .leaf .leaf)) (.split 138107544 (.split 138088081 .leaf .leaf) (.split 138127008 .leaf .leaf))) (.split 138224320 (.split 138185396 (.split 138165933 .leaf .leaf) (.split 138204858 .leaf .leaf)) (.split 138263245 (.split 138243783 .leaf .leaf) (.split 138282707 .leaf .leaf))))) (.split 138594065 (.split 138438393 (.split 138360551 (.split 138321629 .leaf (.split 138341090 .leaf .leaf)) (.split 138399473 (.split 138380012 .leaf .leaf) (.split 138418933 .leaf .leaf))) (.split 138516231 (.split 138477313 (.split 138457853 .leaf .leaf) (.split 138496772 .leaf .leaf)) (.split 138555149 (.split 138535690 .leaf .leaf) (.split 138574607 .leaf .leaf)))) (.split 138730265 (.split 138652437 (.split 138613522 .leaf (.split 138632980 .leaf .leaf)) (.split 138691352 (.split 138671894 .leaf .leaf) (.split 138710809 .leaf .leaf))) (.split 138808090 (.split 138769178 (.split 138749722 .leaf .leaf) (.split 138788634 .leaf .leaf)) (.split 138847001 (.split 138827546 .leaf .leaf) (.split 138866457 .leaf .leaf))))))

private theorem ok_S129 : checkMTree witness_S129 137737698 138885912 = true := by
  decide +kernel

theorem sound_S129 {v : ℝ} (hv : (137737698 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (138885912 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S129 hv

end Sphere.Work.M813
