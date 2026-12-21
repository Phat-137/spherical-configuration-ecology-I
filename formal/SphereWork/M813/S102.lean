import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S102 : MTree := (.split 106470565 (.split 106159248 (.split 106013851 (.split 105930733 (.split 105889164 .leaf (.split 105909949 .leaf .leaf)) (.split 105972295 (.split 105951515 .leaf .leaf) (.split 105993074 .leaf .leaf))) (.split 106076174 (.split 106034627 .leaf (.split 106055401 .leaf .leaf)) (.split 106117714 (.split 106096944 .leaf .leaf) (.split 106138482 .leaf .leaf)))) (.split 106304571 (.split 106221538 (.split 106180014 .leaf (.split 106200777 .leaf .leaf)) (.split 106263058 (.split 106242299 .leaf .leaf) (.split 106283815 .leaf .leaf))) (.split 106387579 (.split 106346078 (.split 106325325 .leaf .leaf) (.split 106366829 .leaf .leaf)) (.split 106429075 (.split 106408328 .leaf .leaf) (.split 106449821 .leaf .leaf))))) (.split 106781540 (.split 106615729 (.split 106532787 (.split 106491307 .leaf (.split 106512048 .leaf .leaf)) (.split 106574261 (.split 106553525 .leaf .leaf) (.split 106594996 .leaf .leaf))) (.split 106698647 (.split 106657191 (.split 106636460 .leaf .leaf) (.split 106677920 .leaf .leaf)) (.split 106740096 (.split 106719373 .leaf .leaf) (.split 106760819 .leaf .leaf)))) (.split 106926546 (.split 106843695 (.split 106802260 .leaf (.split 106822978 .leaf .leaf)) (.split 106885123 (.split 106864409 .leaf .leaf) (.split 106905835 .leaf .leaf))) (.split 107009374 (.split 106967963 (.split 106947256 .leaf .leaf) (.split 106988669 .leaf .leaf)) (.split 107050779 (.split 107030078 .leaf .leaf) (.split 107071479 .leaf .leaf))))))

private theorem ok_S102 : checkMTree witness_S102 105868378 107092178 = true := by
  decide +kernel

theorem sound_S102 {v : ℝ} (hv : (105868378 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (107092178 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S102 hv

end Sphere.Work.M813
