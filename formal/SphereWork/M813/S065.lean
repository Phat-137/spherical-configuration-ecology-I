import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S065 : MTree := (.split 54698446 (.split 54269676 (.split 54069023 (.split 53954200 (.split 53896746 .leaf (.split 53925476 .leaf .leaf)) (.split 54011625 (.split 53982916 .leaf .leaf) (.split 54040328 .leaf .leaf))) (.split 54155060 (.split 54097710 .leaf (.split 54126388 .leaf .leaf)) (.split 54212383 (.split 54183724 .leaf .leaf) (.split 54241033 .leaf .leaf)))) (.split 54469972 (.split 54355561 (.split 54298311 .leaf (.split 54326940 .leaf .leaf)) (.split 54412781 (.split 54384175 .leaf .leaf) (.split 54441380 .leaf .leaf))) (.split 54584266 (.split 54527133 (.split 54498556 .leaf .leaf) (.split 54555703 .leaf .leaf)) (.split 54641370 (.split 54612822 .leaf .leaf) (.split 54669912 .leaf .leaf))))) (.split 55125593 (.split 54897982 (.split 54784004 (.split 54726972 .leaf (.split 54755492 .leaf .leaf)) (.split 54841007 (.split 54812509 .leaf .leaf) (.split 54869498 .leaf .leaf))) (.split 55011846 (.split 54954928 (.split 54926458 .leaf .leaf) (.split 54983391 .leaf .leaf)) (.split 55068734 (.split 55040294 .leaf .leaf) (.split 55097167 .leaf .leaf)))) (.split 55324379 (.split 55210830 (.split 55154012 .leaf (.split 55182424 .leaf .leaf)) (.split 55267618 (.split 55239228 .leaf .leaf) (.split 55296002 .leaf .leaf))) (.split 55437815 (.split 55381111 (.split 55352749 .leaf .leaf) (.split 55409467 .leaf .leaf)) (.split 55494490 (.split 55466156 .leaf .leaf) (.split 55522818 .leaf .leaf))))))

private theorem ok_S065 : checkMTree witness_S065 53868006 55551139 = true := by
  decide +kernel

theorem sound_S065 {v : ℝ} (hv : (53868006 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (55551139 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S065 hv

end Sphere.Work.M813
