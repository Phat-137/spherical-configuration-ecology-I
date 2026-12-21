import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S103 : MTree := (.split 107712462 (.split 107402486 (.split 107237030 (.split 107154265 (.split 107112875 .leaf (.split 107133571 .leaf .leaf)) (.split 107195650 (.split 107174958 .leaf .leaf) (.split 107216341 .leaf .leaf))) (.split 107319769 (.split 107278403 (.split 107257718 .leaf .leaf) (.split 107299087 .leaf .leaf)) (.split 107361131 (.split 107340451 .leaf .leaf) (.split 107381809 .leaf .leaf)))) (.split 107547183 (.split 107464507 (.split 107423161 .leaf (.split 107443834 .leaf .leaf)) (.split 107505848 (.split 107485178 .leaf .leaf) (.split 107526516 .leaf .leaf))) (.split 107629833 (.split 107588511 (.split 107567847 .leaf .leaf) (.split 107609172 .leaf .leaf)) (.split 107671151 (.split 107650492 .leaf .leaf) (.split 107691807 .leaf .leaf))))) (.split 108022112 (.split 107857005 (.split 107774417 (.split 107733115 .leaf (.split 107753767 .leaf .leaf)) (.split 107815713 (.split 107795066 .leaf .leaf) (.split 107836360 .leaf .leaf))) (.split 107939571 (.split 107898291 (.split 107877649 .leaf .leaf) (.split 107918931 .leaf .leaf)) (.split 107980844 (.split 107960208 .leaf .leaf) (.split 108001479 .leaf .leaf)))) (.split 108166502 (.split 108084002 (.split 108042743 .leaf (.split 108063373 .leaf .leaf)) (.split 108125255 (.split 108104629 .leaf .leaf) (.split 108145879 .leaf .leaf))) (.split 108248981 (.split 108207745 (.split 108187124 .leaf .leaf) (.split 108228364 .leaf .leaf)) (.split 108290212 (.split 108269597 .leaf .leaf) (.split 108310825 .leaf .leaf))))))

private theorem ok_S103 : checkMTree witness_S103 107092178 108331437 = true := by
  decide +kernel

theorem sound_S103 {v : ℝ} (hv : (107092178 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (108331437 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S103 hv

end Sphere.Work.M813
