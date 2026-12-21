import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S032 : MTree := (.split 12114500 (.split 12005233 (.split 11954837 (.split 11926204 (.split 11911933 .leaf (.split 11919065 .leaf .leaf)) (.split 11940507 (.split 11933352 .leaf .leaf) (.split 11947668 .leaf .leaf))) (.split 11976390 (.split 11962014 .leaf (.split 11969197 .leaf .leaf)) (.split 11990796 (.split 11983590 .leaf .leaf) (.split 11998011 .leaf .leaf)))) (.split 12056006 (.split 12026946 (.split 12012463 .leaf (.split 12019700 .leaf .leaf)) (.split 12041460 (.split 12034201 .leaf .leaf) (.split 12048730 .leaf .leaf))) (.split 12085189 (.split 12070583 (.split 12063290 .leaf .leaf) (.split 12077881 .leaf .leaf)) (.split 12099828 (.split 12092505 .leaf .leaf) (.split 12107160 .leaf .leaf))))) (.split 12225527 (.split 12166089 (.split 12136563 (.split 12121846 .leaf (.split 12129200 .leaf .leaf)) (.split 12151309 (.split 12143933 .leaf .leaf) (.split 12158695 .leaf .leaf))) (.split 12195744 (.split 12180900 (.split 12173491 .leaf .leaf) (.split 12188318 .leaf .leaf)) (.split 12210619 (.split 12203177 .leaf .leaf) (.split 12218069 .leaf .leaf)))) (.split 12277954 (.split 12247946 (.split 12232991 .leaf (.split 12240465 .leaf .leaf)) (.split 12262932 (.split 12255435 .leaf .leaf) (.split 12270438 .leaf .leaf))) (.split 12308090 (.split 12293006 (.split 12285476 .leaf .leaf) (.split 12300544 .leaf .leaf)) (.split 12323207 (.split 12315644 .leaf .leaf) (.split 12330777 .leaf .leaf))))))

private theorem ok_S032 : checkMTree witness_S032 11904809 12338357 = true := by
  decide +kernel

theorem sound_S032 {v : ℝ} (hv : (11904809 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (12338357 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S032 hv

end Sphere.Work.M813
