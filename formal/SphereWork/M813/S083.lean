import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S083 : MTree := (.split 81915741 (.split 81565695 (.split 81402084 (.split 81308521 (.split 81261720 .leaf (.split 81285122 .leaf .leaf)) (.split 81355309 (.split 81331917 .leaf .leaf) (.split 81378698 .leaf .leaf))) (.split 81472223 (.split 81425467 .leaf (.split 81448847 .leaf .leaf)) (.split 81518966 (.split 81495596 .leaf .leaf) (.split 81542333 .leaf .leaf)))) (.split 81729143 (.split 81635764 (.split 81589055 .leaf (.split 81612411 .leaf .leaf)) (.split 81682460 (.split 81659114 .leaf .leaf) (.split 81705803 .leaf .leaf))) (.split 81822469 (.split 81775812 (.split 81752479 .leaf .leaf) (.split 81799142 .leaf .leaf)) (.split 81869111 (.split 81845792 .leaf .leaf) (.split 81892427 .leaf .leaf))))) (.split 82265052 (.split 82078842 (.split 81985661 (.split 81939050 .leaf (.split 81962357 .leaf .leaf)) (.split 82032258 (.split 82008961 .leaf .leaf) (.split 82055552 .leaf .leaf))) (.split 82171973 (.split 82125414 (.split 82102129 .leaf .leaf) (.split 82148695 .leaf .leaf)) (.split 82218518 (.split 82195247 .leaf .leaf) (.split 82241787 .leaf .leaf)))) (.split 82427815 (.split 82334827 (.split 82288313 .leaf (.split 82311571 .leaf .leaf)) (.split 82381327 (.split 82358079 .leaf .leaf) (.split 82404572 .leaf .leaf))) (.split 82520751 (.split 82474290 (.split 82451054 .leaf .leaf) (.split 82497522 .leaf .leaf)) (.split 82567200 (.split 82543977 .leaf .leaf) (.split 82590419 .leaf .leaf))))))

private theorem ok_S083 : checkMTree witness_S083 81238315 82613635 = true := by
  decide +kernel

theorem sound_S083 {v : ℝ} (hv : (81238315 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (82613635 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S083 hv

end Sphere.Work.M813
