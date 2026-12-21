import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S097 : MTree := (.split 100280652 (.split 99961845 (.split 99812922 (.split 99727783 (.split 99685202 .leaf (.split 99706493 .leaf .leaf)) (.split 99770356 (.split 99749071 .leaf .leaf) (.split 99791640 .leaf .leaf))) (.split 99876757 (.split 99834203 .leaf (.split 99855481 .leaf .leaf)) (.split 99919305 (.split 99898032 .leaf .leaf) (.split 99940576 .leaf .leaf)))) (.split 100110675 (.split 100025641 (.split 99983112 .leaf (.split 100004378 .leaf .leaf)) (.split 100068161 (.split 100046902 .leaf .leaf) (.split 100089419 .leaf .leaf))) (.split 100195679 (.split 100153181 (.split 100131929 .leaf .leaf) (.split 100174431 .leaf .leaf)) (.split 100238170 (.split 100216925 .leaf .leaf) (.split 100259412 .leaf .leaf))))) (.split 100599039 (.split 100429283 (.split 100344362 (.split 100301891 .leaf (.split 100323127 .leaf .leaf)) (.split 100386827 (.split 100365595 .leaf .leaf) (.split 100408056 .leaf .leaf))) (.split 100514175 (.split 100471733 (.split 100450509 .leaf .leaf) (.split 100492955 .leaf .leaf)) (.split 100556611 (.split 100535394 .leaf .leaf) (.split 100577826 .leaf .leaf)))) (.split 100747478 (.split 100662666 (.split 100620250 .leaf (.split 100641459 .leaf .leaf)) (.split 100705075 (.split 100683872 .leaf .leaf) (.split 100726277 .leaf .leaf))) (.split 100832259 (.split 100789873 (.split 100768676 .leaf .leaf) (.split 100811067 .leaf .leaf)) (.split 100874639 (.split 100853450 .leaf .leaf) (.split 100895827 .leaf .leaf))))))

private theorem ok_S097 : checkMTree witness_S097 99663909 100917012 = true := by
  decide +kernel

theorem sound_S097 {v : ℝ} (hv : (99663909 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (100917012 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S097 hv

end Sphere.Work.M813
