import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S050 : MTree := (.split 27712316 (.split 27327272 (.split 27149672 (.split 27048781 (.split 26998498 .leaf (.split 27023626 .leaf .leaf)) (.split 27099171 (.split 27073963 .leaf .leaf) (.split 27124408 .leaf .leaf))) (.split 27225623 (.split 27174961 .leaf (.split 27200278 .leaf .leaf)) (.split 27276393 (.split 27250995 .leaf .leaf) (.split 27301820 .leaf .leaf)))) (.split 27506201 (.split 27403793 (.split 27352752 .leaf (.split 27378260 .leaf .leaf)) (.split 27454943 (.split 27429355 .leaf .leaf) (.split 27480559 .leaf .leaf))) (.split 27609042 (.split 27557567 (.split 27531871 .leaf .leaf) (.split 27583292 .leaf .leaf)) (.split 27660625 (.split 27634820 .leaf .leaf) (.split 27686457 .leaf .leaf))))) (.split 28103439 (.split 27894085 (.split 27790055 (.split 27738202 .leaf (.split 27764115 .leaf .leaf)) (.split 27842016 (.split 27816022 .leaf .leaf) (.split 27868037 .leaf .leaf))) (.split 27998547 (.split 27946262 (.split 27920159 .leaf .leaf) (.split 27972391 .leaf .leaf)) (.split 28050939 (.split 28024730 .leaf .leaf) (.split 28077176 .leaf .leaf)))) (.split 28288039 (.split 28182393 (.split 28129730 .leaf (.split 28156048 .leaf .leaf)) (.split 28235162 (.split 28208764 .leaf .leaf) (.split 28261587 .leaf .leaf))) (.split 28394114 (.split 28341023 (.split 28314518 .leaf .leaf) (.split 28367555 .leaf .leaf)) (.split 28447313 (.split 28420701 .leaf .leaf) (.split 28473952 .leaf .leaf))))))

private theorem ok_S050 : checkMTree witness_S050 26973398 28500619 = true := by
  decide +kernel

theorem sound_S050 {v : ℝ} (hv : (26973398 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (28500619 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S050 hv

end Sphere.Work.M813
