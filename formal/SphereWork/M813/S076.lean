import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S076 : MTree := (.split 71956299 (.split 71582661 (.split 71407957 (.split 71308029 (.split 71258038 .leaf (.split 71283036 .leaf .leaf)) (.split 71358001 (.split 71333017 .leaf .leaf) (.split 71382982 .leaf .leaf))) (.split 71482857 (.split 71432928 .leaf (.split 71457895 .leaf .leaf)) (.split 71532769 (.split 71507815 .leaf .leaf) (.split 71557717 .leaf .leaf)))) (.split 71757148 (.split 71657467 (.split 71607601 .leaf (.split 71632536 .leaf .leaf)) (.split 71707316 (.split 71682394 .leaf .leaf) (.split 71732234 .leaf .leaf))) (.split 71856759 (.split 71806963 (.split 71782058 .leaf .leaf) (.split 71831863 .leaf .leaf)) (.split 71906538 (.split 71881651 .leaf .leaf) (.split 71931421 .leaf .leaf))))) (.split 72328956 (.split 72130327 (.split 72030909 (.split 71981173 .leaf (.split 72006043 .leaf .leaf)) (.split 72080627 (.split 72055770 .leaf .leaf) (.split 72105479 .leaf .leaf))) (.split 72229677 (.split 72180010 (.split 72155171 .leaf .leaf) (.split 72204846 .leaf .leaf)) (.split 72279326 (.split 72254504 .leaf .leaf) (.split 72304143 .leaf .leaf)))) (.split 72502534 (.split 72403371 (.split 72353766 .leaf (.split 72378570 .leaf .leaf)) (.split 72452962 (.split 72428168 .leaf .leaf) (.split 72477750 .leaf .leaf))) (.split 72601626 (.split 72552088 (.split 72527313 .leaf .leaf) (.split 72576859 .leaf .leaf)) (.split 72651146 (.split 72626388 .leaf .leaf) (.split 72675900 .leaf .leaf))))))

private theorem ok_S076 : checkMTree witness_S076 71233036 72700650 = true := by
  decide +kernel

theorem sound_S076 {v : ℝ} (hv : (71233036 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (72700650 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S076 hv

end Sphere.Work.M813
