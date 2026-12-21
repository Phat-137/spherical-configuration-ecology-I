import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S037 : MTree := (.split 14674815 (.split 14522867 (.split 14452864 (.split 14413118 (.split 14393315 .leaf (.split 14403211 .leaf .leaf)) (.split 14432968 (.split 14423038 .leaf .leaf) (.split 14442911 .leaf .leaf))) (.split 14482796 (.split 14462830 .leaf (.split 14472806 .leaf .leaf)) (.split 14502809 (.split 14492796 .leaf .leaf) (.split 14512831 .leaf .leaf)))) (.split 14593444 (.split 14553043 (.split 14532913 .leaf (.split 14542972 .leaf .leaf)) (.split 14573221 (.split 14563126 .leaf .leaf) (.split 14583326 .leaf .leaf))) (.split 14634033 (.split 14613715 (.split 14603575 .leaf .leaf) (.split 14623868 .leaf .leaf)) (.split 14654400 (.split 14644211 .leaf .leaf) (.split 14664601 .leaf .leaf))))) (.split 14829457 (.split 14746640 (.split 14705526 (.split 14685040 .leaf (.split 14695277 .leaf .leaf)) (.split 14726058 (.split 14715787 .leaf .leaf) (.split 14736343 .leaf .leaf))) (.split 14787950 (.split 14767272 (.split 14756950 .leaf .leaf) (.split 14777605 .leaf .leaf)) (.split 14808680 (.split 14798308 .leaf .leaf) (.split 14819063 .leaf .leaf)))) (.split 14902563 (.split 14860716 (.split 14839865 .leaf (.split 14850285 .leaf .leaf)) (.split 14881615 (.split 14871160 .leaf .leaf) (.split 14892082 .leaf .leaf))) (.split 14944610 (.split 14923561 (.split 14913057 .leaf .leaf) (.split 14934079 .leaf .leaf)) (.split 14965709 (.split 14955155 .leaf .leaf) (.split 14976276 .leaf .leaf))))))

private theorem ok_S037 : checkMTree witness_S037 14383431 14986855 = true := by
  decide +kernel

theorem sound_S037 {v : ℝ} (hv : (14383431 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (14986855 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S037 hv

end Sphere.Work.M813
