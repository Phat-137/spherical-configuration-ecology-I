import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S101 : MTree := (.split 105244053 (.split 104931360 (.split 104785316 (.split 104701826 (.split 104660071 .leaf (.split 104680949 .leaf .leaf)) (.split 104743574 (.split 104722701 .leaf .leaf) (.split 104764446 .leaf .leaf))) (.split 104847916 (.split 104806185 .leaf (.split 104827052 .leaf .leaf)) (.split 104889641 (.split 104868779 .leaf .leaf) (.split 104910501 .leaf .leaf)))) (.split 105077327 (.split 104993928 (.split 104952218 .leaf (.split 104973074 .leaf .leaf)) (.split 105035632 (.split 105014781 .leaf .leaf) (.split 105056480 .leaf .leaf))) (.split 105160703 (.split 105119018 (.split 105098173 .leaf .leaf) (.split 105139862 .leaf .leaf)) (.split 105202381 (.split 105181542 .leaf .leaf) (.split 105223217 .leaf .leaf))))) (.split 105556392 (.split 105389856 (.split 105306549 (.split 105264887 .leaf (.split 105285718 .leaf .leaf)) (.split 105348206 (.split 105327378 .leaf .leaf) (.split 105369032 .leaf .leaf))) (.split 105473136 (.split 105431499 (.split 105410678 .leaf .leaf) (.split 105452318 .leaf .leaf)) (.split 105514767 (.split 105493952 .leaf .leaf) (.split 105535580 .leaf .leaf)))) (.split 105702030 (.split 105618818 (.split 105577203 .leaf (.split 105598011 .leaf .leaf)) (.split 105660427 (.split 105639623 .leaf .leaf) (.split 105681229 .leaf .leaf))) (.split 105785216 (.split 105743626 (.split 105722829 .leaf .leaf) (.split 105764423 .leaf .leaf)) (.split 105826800 (.split 105806009 .leaf .leaf) (.split 105847590 .leaf .leaf))))))

private theorem ok_S101 : checkMTree witness_S101 104639192 105868378 = true := by
  decide +kernel

theorem sound_S101 {v : ℝ} (hv : (104639192 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (105868378 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S101 hv

end Sphere.Work.M813
