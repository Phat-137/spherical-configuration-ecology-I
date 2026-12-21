import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S099 : MTree := (.split 102774314 (.split 102458692 (.split 102311270 (.split 102226989 (.split 102184838 .leaf (.split 102205914 .leaf .leaf)) (.split 102269133 (.split 102248062 .leaf .leaf) (.split 102290203 .leaf .leaf))) (.split 102374460 (.split 102332335 .leaf (.split 102353398 .leaf .leaf)) (.split 102416580 (.split 102395520 .leaf .leaf) (.split 102437637 .leaf .leaf)))) (.split 102606030 (.split 102521848 (.split 102479746 .leaf (.split 102500798 .leaf .leaf)) (.split 102563943 (.split 102542896 .leaf .leaf) (.split 102584987 .leaf .leaf))) (.split 102690185 (.split 102648111 (.split 102627071 .leaf .leaf) (.split 102669149 .leaf .leaf)) (.split 102732253 (.split 102711220 .leaf .leaf) (.split 102753284 .leaf .leaf))))) (.split 103089549 (.split 102921472 (.split 102837391 (.split 102795341 .leaf (.split 102816367 .leaf .leaf)) (.split 102879435 (.split 102858414 .leaf .leaf) (.split 102900454 .leaf .leaf))) (.split 103005525 (.split 102963502 (.split 102942488 .leaf .leaf) (.split 102984514 .leaf .leaf)) (.split 103047540 (.split 103026534 .leaf .leaf) (.split 103068545 .leaf .leaf)))) (.split 103236529 (.split 103152550 (.split 103110550 .leaf (.split 103131550 .leaf .leaf)) (.split 103194543 (.split 103173547 .leaf .leaf) (.split 103215536 .leaf .leaf))) (.split 103320480 (.split 103278508 (.split 103257519 .leaf .leaf) (.split 103299495 .leaf .leaf)) (.split 103362446 (.split 103341464 .leaf .leaf) (.split 103383426 .leaf .leaf))))))

private theorem ok_S099 : checkMTree witness_S099 102163759 103404404 = true := by
  decide +kernel

theorem sound_S099 {v : ℝ} (hv : (102163759 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (103404404 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S099 hv

end Sphere.Work.M813
