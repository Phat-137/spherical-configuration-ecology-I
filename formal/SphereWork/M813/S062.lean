import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S062 : MTree := (.split 49499702 (.split 49049965 (.split 48839429 (.split 48718936 (.split 48658635 .leaf (.split 48688790 .leaf .leaf)) (.split 48779201 (.split 48749073 .leaf .leaf) (.split 48809319 .leaf .leaf))) (.split 48929711 (.split 48869533 .leaf (.split 48899626 .leaf .leaf)) (.split 48989855 (.split 48959788 .leaf .leaf) (.split 49019914 .leaf .leaf)))) (.split 49260083 (.split 49140068 (.split 49080008 .leaf (.split 49110042 .leaf .leaf)) (.split 49200092 (.split 49170084 .leaf .leaf) (.split 49230092 .leaf .leaf))) (.split 49379961 (.split 49320039 (.split 49290065 .leaf .leaf) (.split 49350004 .leaf .leaf)) (.split 49439848 (.split 49409909 .leaf .leaf) (.split 49469779 .leaf .leaf))))) (.split 49947539 (.split 49708929 (.split 49589420 (.split 49529617 .leaf (.split 49559522 .leaf .leaf)) (.split 49649191 (.split 49619310 .leaf .leaf) (.split 49679064 .leaf .leaf))) (.split 49828301 (.split 49768632 (.split 49738784 .leaf .leaf) (.split 49798471 .leaf .leaf)) (.split 49887937 (.split 49858123 .leaf .leaf) (.split 49917743 .leaf .leaf)))) (.split 50155889 (.split 50036880 (.split 49977328 .leaf (.split 50007108 .leaf .leaf)) (.split 50096401 (.split 50066645 .leaf .leaf) (.split 50126149 .leaf .leaf))) (.split 50274762 (.split 50215342 (.split 50185620 .leaf .leaf) (.split 50245056 .leaf .leaf)) (.split 50334149 (.split 50304459 .leaf .leaf) (.split 50363830 .leaf .leaf))))))

private theorem ok_S062 : checkMTree witness_S062 48628473 50393503 = true := by
  decide +kernel

theorem sound_S062 {v : ℝ} (hv : (48628473 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (50393503 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S062 hv

end Sphere.Work.M813
