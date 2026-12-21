import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S008 : MTree := (.split 6319638 (.split 6286595 (.split 6271286 (.split 6262571 (.split 6258223 .leaf (.split 6260397 .leaf .leaf)) (.split 6266925 (.split 6264748 .leaf .leaf) (.split 6269105 .leaf .leaf))) (.split 6277839 (.split 6273470 .leaf (.split 6275654 .leaf .leaf)) (.split 6282213 (.split 6280026 .leaf .leaf) (.split 6284404 .leaf .leaf)))) (.split 6301975 (.split 6293178 (.split 6288788 .leaf (.split 6290981 .leaf .leaf)) (.split 6297574 (.split 6295375 .leaf .leaf) (.split 6299773 .leaf .leaf))) (.split 6310794 (.split 6306381 (.split 6304178 .leaf .leaf) (.split 6308586 .leaf .leaf)) (.split 6315214 (.split 6313004 .leaf .leaf) (.split 6317426 .leaf .leaf))))) (.split 6353013 (.split 6335170 (.split 6326285 (.split 6321852 .leaf (.split 6324069 .leaf .leaf)) (.split 6330724 (.split 6328504 .leaf .leaf) (.split 6332946 .leaf .leaf))) (.split 6344079 (.split 6339623 (.split 6337395 .leaf .leaf) (.split 6341851 .leaf .leaf)) (.split 6348543 (.split 6346311 .leaf .leaf) (.split 6350779 .leaf .leaf)))) (.split 6368703 (.split 6359727 (.split 6355249 .leaf (.split 6357487 .leaf .leaf)) (.split 6364211 (.split 6361968 .leaf .leaf) (.split 6366456 .leaf .leaf))) (.split 6377701 (.split 6373200 (.split 6370951 .leaf .leaf) (.split 6375450 .leaf .leaf)) (.split 6382210 (.split 6379955 .leaf .leaf) (.split 6384466 .leaf .leaf))))))

private theorem ok_S008 : checkMTree witness_S008 6256051 6386724 = true := by
  decide +kernel

theorem sound_S008 {v : ℝ} (hv : (6256051 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (6386724 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S008 hv

end Sphere.Work.M813
