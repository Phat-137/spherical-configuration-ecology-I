import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S116 : MTree := (.split 123222485 (.split 122925018 (.split 122786140 (.split 122706765 (.split 122667073 .leaf (.split 122686920 .leaf .leaf)) (.split 122746454 (.split 122726610 .leaf .leaf) (.split 122766298 .leaf .leaf))) (.split 122845664 (.split 122805982 .leaf (.split 122825823 .leaf .leaf)) (.split 122885342 (.split 122865503 .leaf .leaf) (.split 122905180 .leaf .leaf)))) (.split 123063856 (.split 122984525 (.split 122944854 .leaf (.split 122964690 .leaf .leaf)) (.split 123024192 (.split 123004359 .leaf .leaf) (.split 123044024 .leaf .leaf))) (.split 123143177 (.split 123103518 (.split 123083687 .leaf .leaf) (.split 123123348 .leaf .leaf)) (.split 123182833 (.split 123163005 .leaf .leaf) (.split 123202660 .leaf .leaf))))) (.split 123519784 (.split 123361245 (.split 123281958 (.split 123242311 .leaf (.split 123262135 .leaf .leaf)) (.split 123321602 (.split 123301781 .leaf .leaf) (.split 123341424 .leaf .leaf))) (.split 123440520 (.split 123400884 (.split 123381065 .leaf .leaf) (.split 123420702 .leaf .leaf)) (.split 123480153 (.split 123460337 .leaf .leaf) (.split 123499969 .leaf .leaf)))) (.split 123658466 (.split 123579223 (.split 123539598 .leaf (.split 123559411 .leaf .leaf)) (.split 123618846 (.split 123599035 .leaf .leaf) (.split 123638656 .leaf .leaf))) (.split 123737696 (.split 123698083 (.split 123678275 .leaf .leaf) (.split 123717890 .leaf .leaf)) (.split 123777306 (.split 123757502 .leaf .leaf) (.split 123797111 .leaf .leaf))))))

private theorem ok_S116 : checkMTree witness_S116 122647226 123816915 = true := by
  decide +kernel

theorem sound_S116 {v : ℝ} (hv : (122647226 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (123816915 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S116 hv

end Sphere.Work.M813
