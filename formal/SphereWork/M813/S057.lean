import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S057 : MTree := (.split 40273981 (.split 39785006 (.split 39556649 (.split 39426133 (.split 39360871 .leaf (.split 39393502 .leaf .leaf)) (.split 39491393 (.split 39458764 .leaf .leaf) (.split 39524022 .leaf .leaf))) (.split 39654525 (.split 39589276 .leaf (.split 39621901 .leaf .leaf)) (.split 39719768 (.split 39687148 .leaf .leaf) (.split 39752388 .leaf .leaf)))) (.split 40013273 (.split 39882849 (.split 39817622 .leaf (.split 39850236 .leaf .leaf)) (.split 39948066 (.split 39915458 .leaf .leaf) (.split 39980670 .leaf .leaf))) (.split 40143653 (.split 40078469 (.split 40045872 .leaf .leaf) (.split 40111063 .leaf .leaf)) (.split 40208824 (.split 40176240 .leaf .leaf) (.split 40241405 .leaf .leaf))))) (.split 40762130 (.split 40501913 (.split 40371690 (.split 40306554 .leaf (.split 40339124 .leaf .leaf)) (.split 40436810 (.split 40404252 .leaf .leaf) (.split 40469364 .leaf .leaf))) (.split 40632062 (.split 40566997 (.split 40534457 .leaf .leaf) (.split 40599532 .leaf .leaf)) (.split 40697106 (.split 40664586 .leaf .leaf) (.split 40729622 .leaf .leaf)))) (.split 40989539 (.split 40859625 (.split 40794634 .leaf (.split 40827133 .leaf .leaf)) (.split 40924594 (.split 40892113 .leaf .leaf) (.split 40957069 .leaf .leaf))) (.split 41119352 (.split 41054459 (.split 41022002 .leaf .leaf) (.split 41086909 .leaf .leaf)) (.split 41184217 (.split 41151787 .leaf .leaf) (.split 41216638 .leaf .leaf))))))

private theorem ok_S057 : checkMTree witness_S057 39328239 41249053 = true := by
  decide +kernel

theorem sound_S057 {v : ℝ} (hv : (39328239 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (41249053 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S057 hv

end Sphere.Work.M813
