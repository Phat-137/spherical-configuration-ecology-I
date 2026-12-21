import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S092 : MTree := (.split 93906148 (.split 93578113 (.split 93424852 (.split 93337225 (.split 93293397 .leaf (.split 93315312 .leaf .leaf)) (.split 93381043 (.split 93359135 .leaf .leaf) (.split 93402949 .leaf .leaf))) (.split 93490550 (.split 93446753 .leaf (.split 93468653 .leaf .leaf)) (.split 93534336 (.split 93512444 .leaf .leaf) (.split 93556226 .leaf .leaf)))) (.split 93731260 (.split 93643762 (.split 93599998 .leaf (.split 93621881 .leaf .leaf)) (.split 93687515 (.split 93665640 .leaf .leaf) (.split 93709389 .leaf .leaf))) (.split 93818721 (.split 93774995 (.split 93753129 .leaf .leaf) (.split 93796859 .leaf .leaf)) (.split 93862439 (.split 93840581 .leaf .leaf) (.split 93884295 .leaf .leaf))))) (.split 94233668 (.split 94059054 (.split 93971692 (.split 93927998 .leaf (.split 93949847 .leaf .leaf)) (.split 94015377 (.split 93993535 .leaf .leaf) (.split 94037217 .leaf .leaf))) (.split 94146380 (.split 94102721 (.split 94080888 .leaf .leaf) (.split 94124552 .leaf .leaf)) (.split 94190028 (.split 94168205 .leaf .leaf) (.split 94211849 .leaf .leaf)))) (.split 94386336 (.split 94299110 (.split 94255484 .leaf (.split 94277298 .leaf .leaf)) (.split 94342728 (.split 94320920 .leaf .leaf) (.split 94364533 .leaf .leaf))) (.split 94473526 (.split 94429935 (.split 94408136 .leaf .leaf) (.split 94451731 .leaf .leaf)) (.split 94517107 (.split 94495318 .leaf .leaf) (.split 94538895 .leaf .leaf))))))

private theorem ok_S092 : checkMTree witness_S092 93271480 94560681 = true := by
  decide +kernel

theorem sound_S092 {v : ℝ} (hv : (93271480 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (94560681 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S092 hv

end Sphere.Work.M813
