import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S105 : MTree := (.split 110139874 (.split 109832361 (.split 109688753 (.split 109606662 (.split 109565608 .leaf (.split 109586136 .leaf .leaf)) (.split 109647709 (.split 109627186 .leaf .leaf) (.split 109668231 .leaf .leaf))) (.split 109750307 (.split 109709272 .leaf (.split 109729790 .leaf .leaf)) (.split 109791336 (.split 109770822 .leaf .leaf) (.split 109811849 .leaf .leaf)))) (.split 109975903 (.split 109893888 (.split 109852871 .leaf (.split 109873380 .leaf .leaf)) (.split 109934899 (.split 109914394 .leaf .leaf) (.split 109955401 .leaf .leaf))) (.split 110057898 (.split 110016903 (.split 109996404 .leaf .leaf) (.split 110037401 .leaf .leaf)) (.split 110098889 (.split 110078394 .leaf .leaf) (.split 110119382 .leaf .leaf))))) (.split 110447089 (.split 110283278 (.split 110201341 (.split 110160365 .leaf (.split 110180854 .leaf .leaf)) (.split 110242312 (.split 110221827 .leaf .leaf) (.split 110262796 .leaf .leaf))) (.split 110365194 (.split 110324239 (.split 110303759 .leaf .leaf) (.split 110344717 .leaf .leaf)) (.split 110406144 (.split 110385670 .leaf .leaf) (.split 110426617 .leaf .leaf)))) (.split 110590353 (.split 110508496 (.split 110467559 .leaf (.split 110488028 .leaf .leaf)) (.split 110549427 (.split 110528962 .leaf .leaf) (.split 110569891 .leaf .leaf))) (.split 110672191 (.split 110631275 (.split 110610815 .leaf .leaf) (.split 110651734 .leaf .leaf)) (.split 110713102 (.split 110692647 .leaf .leaf) (.split 110733556 .leaf .leaf))))))

private theorem ok_S105 : checkMTree witness_S105 109545079 110754008 = true := by
  decide +kernel

theorem sound_S105 {v : ℝ} (hv : (109545079 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (110754008 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S105 hv

end Sphere.Work.M813
