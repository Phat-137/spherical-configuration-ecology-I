import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S039 : MTree := (.split 15980868 (.split 15805811 (.split 15713733 (.split 15668025 (.split 15645254 .leaf (.split 15656633 .leaf .leaf)) (.split 15690852 (.split 15679432 .leaf .leaf) (.split 15702286 .leaf .leaf))) (.split 15759661 (.split 15736668 (.split 15725193 .leaf .leaf) (.split 15748157 .leaf .leaf)) (.split 15782708 (.split 15771178 .leaf .leaf) (.split 15794253 .leaf .leaf)))) (.split 15887111 (.split 15840569 (.split 15817383 .leaf (.split 15828970 .leaf .leaf)) (.split 15863812 (.split 15852184 .leaf .leaf) (.split 15875454 .leaf .leaf))) (.split 15933875 (.split 15910466 (.split 15898781 .leaf .leaf) (.split 15922164 .leaf .leaf)) (.split 15957343 (.split 15945602 .leaf .leaf) (.split 15969098 .leaf .leaf))))) (.split 16159134 (.split 16063655 (.split 16016261 (.split 15992650 .leaf (.split 16004449 .leaf .leaf)) (.split 16039928 (.split 16028088 .leaf .leaf) (.split 16051784 .leaf .leaf))) (.split 16111278 (.split 16087437 (.split 16075539 .leaf .leaf) (.split 16099350 .leaf .leaf)) (.split 16135177 (.split 16123221 .leaf .leaf) (.split 16147147 .leaf .leaf)))) (.split 16243436 (.split 16195174 (.split 16171132 .leaf (.split 16183146 .leaf .leaf)) (.split 16219275 (.split 16207218 .leaf .leaf) (.split 16231349 .leaf .leaf))) (.split 16291933 (.split 16267656 (.split 16255538 .leaf .leaf) (.split 16279788 .leaf .leaf)) (.split 16316270 (.split 16304094 .leaf .leaf) (.split 16328462 .leaf .leaf))))))

private theorem ok_S039 : checkMTree witness_S039 15633890 16340668 = true := by
  decide +kernel

theorem sound_S039 {v : ℝ} (hv : (15633890 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (16340668 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S039 hv

end Sphere.Work.M813
