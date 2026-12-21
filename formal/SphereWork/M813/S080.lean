import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S080 : MTree := (.split 77736276 (.split 77376971 (.split 77209005 (.split 77112945 (.split 77064891 .leaf (.split 77088920 .leaf .leaf)) (.split 77160983 (.split 77136966 .leaf .leaf) (.split 77184996 .leaf .leaf))) (.split 77281013 (.split 77233010 .leaf (.split 77257014 .leaf .leaf)) (.split 77329000 (.split 77305009 .leaf .leaf) (.split 77352987 .leaf .leaf)))) (.split 77544750 (.split 77448899 (.split 77400951 .leaf (.split 77424927 .leaf .leaf)) (.split 77496832 (.split 77472867 .leaf .leaf) (.split 77520793 .leaf .leaf))) (.split 77640543 (.split 77592653 (.split 77568704 .leaf .leaf) (.split 77616600 .leaf .leaf)) (.split 77688417 (.split 77664482 .leaf .leaf) (.split 77712348 .leaf .leaf))))) (.split 78094755 (.split 77903669 (.split 77808038 (.split 77760200 .leaf (.split 77784121 .leaf .leaf)) (.split 77855861 (.split 77831951 .leaf .leaf) (.split 77879767 .leaf .leaf))) (.split 77999242 (.split 77951463 (.split 77927568 .leaf .leaf) (.split 77975354 .leaf .leaf)) (.split 78047006 (.split 78023126 .leaf .leaf) (.split 78070882 .leaf .leaf)))) (.split 78261765 (.split 78166353 (.split 78118625 .leaf (.split 78142490 .leaf .leaf)) (.split 78214067 (.split 78190211 .leaf .leaf) (.split 78237918 .leaf .leaf))) (.split 78357121 (.split 78309450 (.split 78285609 .leaf .leaf) (.split 78333287 .leaf .leaf)) (.split 78404776 (.split 78380950 .leaf .leaf) (.split 78428599 .leaf .leaf))))))

private theorem ok_S080 : checkMTree witness_S080 77040859 78452418 = true := by
  decide +kernel

theorem sound_S080 {v : ℝ} (hv : (77040859 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (78452418 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S080 hv

end Sphere.Work.M813
