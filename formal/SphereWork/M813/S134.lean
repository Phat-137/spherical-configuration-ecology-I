import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S134 : MTree := (.split 144036420 (.split 143745058 (.split 143609088 (.split 143531388 (.split 143492538 .leaf (.split 143511963 .leaf .leaf)) (.split 143570238 (.split 143550814 .leaf .leaf) (.split 143589663 .leaf .leaf))) (.split 143667362 (.split 143628513 .leaf (.split 143647938 .leaf .leaf)) (.split 143706210 (.split 143686786 .leaf .leaf) (.split 143725634 .leaf .leaf)))) (.split 143881028 (.split 143803331 (.split 143764482 .leaf (.split 143783907 .leaf .leaf)) (.split 143842180 (.split 143822755 .leaf .leaf) (.split 143861604 .leaf .leaf))) (.split 143958724 (.split 143919877 (.split 143900452 .leaf .leaf) (.split 143939300 .leaf .leaf)) (.split 143997572 (.split 143978148 .leaf .leaf) (.split 144016996 .leaf .leaf))))) (.split 144327771 (.split 144172386 (.split 144094691 (.split 144055843 .leaf (.split 144075267 .leaf .leaf)) (.split 144133539 (.split 144114115 .leaf .leaf) (.split 144152962 .leaf .leaf))) (.split 144250079 (.split 144211232 (.split 144191809 .leaf .leaf) (.split 144230656 .leaf .leaf)) (.split 144288925 (.split 144269502 .leaf .leaf) (.split 144308348 .leaf .leaf)))) (.split 144463732 (.split 144386040 (.split 144347193 .leaf (.split 144366616 .leaf .leaf)) (.split 144424886 (.split 144405463 .leaf .leaf) (.split 144444310 .leaf .leaf))) (.split 144541425 (.split 144502578 (.split 144483155 .leaf .leaf) (.split 144522001 .leaf .leaf)) (.split 144580271 (.split 144560848 .leaf .leaf) (.split 144599694 .leaf .leaf))))))

private theorem ok_S134 : checkMTree witness_S134 143473113 144619117 = true := by
  decide +kernel

theorem sound_S134 {v : ℝ} (hv : (143473113 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (144619117 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S134 hv

end Sphere.Work.M813
