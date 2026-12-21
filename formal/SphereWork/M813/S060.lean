import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S060 : MTree := (.split 45908321 (.split 45442682 (.split 45224651 (.split 45099849 (.split 45037391 .leaf (.split 45068625 .leaf .leaf)) (.split 45162269 (.split 45131064 .leaf .leaf) (.split 45193465 .leaf .leaf))) (.split 45318150 (.split 45255827 .leaf (.split 45286994 .leaf .leaf)) (.split 45380435 (.split 45349299 .leaf .leaf) (.split 45411562 .leaf .leaf)))) (.split 45660247 (.split 45535981 (.split 45473791 .leaf (.split 45504890 .leaf .leaf)) (.split 45598133 (.split 45567062 .leaf .leaf) (.split 45629195 .leaf .leaf))) (.split 45784361 (.split 45722323 (.split 45691289 .leaf .leaf) (.split 45753347 .leaf .leaf)) (.split 45846360 (.split 45815365 .leaf .leaf) (.split 45877345 .leaf .leaf))))) (.split 46371834 (.split 46124888 (.split 46001192 (.split 45939287 .leaf (.split 45970245 .leaf .leaf)) (.split 46063058 (.split 46032130 .leaf .leaf) (.split 46093978 .leaf .leaf))) (.split 46248435 (.split 46186680 (.split 46155789 .leaf .leaf) (.split 46217562 .leaf .leaf)) (.split 46310154 (.split 46279299 .leaf .leaf) (.split 46340999 .leaf .leaf)))) (.split 46587425 (.split 46464286 (.split 46402661 .leaf (.split 46433478 .leaf .leaf)) (.split 46525875 (.split 46495085 .leaf .leaf) (.split 46556654 .leaf .leaf))) (.split 46710416 (.split 46648938 (.split 46618186 .leaf .leaf) (.split 46679681 .leaf .leaf)) (.split 46771857 (.split 46741141 .leaf .leaf) (.split 46802564 .leaf .leaf))))))

private theorem ok_S060 : checkMTree witness_S060 45006147 46833262 = true := by
  decide +kernel

theorem sound_S060 {v : ℝ} (hv : (45006147 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (46833262 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S060 hv

end Sphere.Work.M813
