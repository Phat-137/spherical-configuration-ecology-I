import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S010 : MTree := (.split 6591565 (.split 6555771 (.split 6539193 (.split 6529757 (.split 6525048 .leaf (.split 6527401 .leaf .leaf)) (.split 6534472 (.split 6532114 .leaf .leaf) (.split 6536832 .leaf .leaf))) (.split 6546288 (.split 6541556 .leaf (.split 6543922 .leaf .leaf)) (.split 6551027 (.split 6548658 .leaf .leaf) (.split 6553398 .leaf .leaf)))) (.split 6572429 (.split 6562900 (.split 6558145 .leaf (.split 6560522 .leaf .leaf)) (.split 6567661 (.split 6565280 .leaf .leaf) (.split 6570045 .leaf .leaf))) (.split 6581984 (.split 6577203 (.split 6574815 .leaf .leaf) (.split 6579593 .leaf .leaf)) (.split 6586771 (.split 6584377 .leaf .leaf) (.split 6589167 .leaf .leaf))))) (.split 6627734 (.split 6608399 (.split 6598770 (.split 6593965 .leaf (.split 6596367 .leaf .leaf)) (.split 6603582 (.split 6601176 .leaf .leaf) (.split 6605989 .leaf .leaf))) (.split 6618053 (.split 6613222 (.split 6610810 .leaf .leaf) (.split 6615636 .leaf .leaf)) (.split 6622890 (.split 6620471 .leaf .leaf) (.split 6625312 .leaf .leaf)))) (.split 6644741 (.split 6635014 (.split 6630158 .leaf (.split 6632585 .leaf .leaf)) (.split 6639873 (.split 6637442 .leaf .leaf) (.split 6642307 .leaf .leaf))) (.split 6654497 (.split 6649617 (.split 6647178 .leaf .leaf) (.split 6652056 .leaf .leaf)) (.split 6659384 (.split 6656940 .leaf .leaf) (.split 6661830 .leaf .leaf))))))

private theorem ok_S010 : checkMTree witness_S010 6522696 6664278 = true := by
  decide +kernel

theorem sound_S010 {v : ℝ} (hv : (6522696 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (6664278 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S010 hv

end Sphere.Work.M813
