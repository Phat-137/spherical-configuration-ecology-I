import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S086 : MTree := (.split 85992755 (.split 85650923 (.split 85491176 (.split 85399827 (.split 85354134 .leaf (.split 85376982 .leaf .leaf)) (.split 85445508 (.split 85422669 .leaf .leaf) (.split 85468344 .leaf .leaf))) (.split 85559656 (.split 85514005 .leaf (.split 85536832 .leaf .leaf)) (.split 85605296 (.split 85582477 .leaf .leaf) (.split 85628111 .leaf .leaf)))) (.split 85810528 (.split 85719343 (.split 85673732 .leaf (.split 85696539 .leaf .leaf)) (.split 85764941 (.split 85742144 .leaf .leaf) (.split 85787736 .leaf .leaf))) (.split 85901664 (.split 85856102 (.split 85833317 .leaf .leaf) (.split 85878884 .leaf .leaf)) (.split 85947215 (.split 85924441 .leaf .leaf) (.split 85969987 .leaf .leaf))))) (.split 86333937 (.split 86152054 (.split 86061044 (.split 86015521 .leaf (.split 86038284 .leaf .leaf)) (.split 86106555 (.split 86083801 .leaf .leaf) (.split 86129305 .leaf .leaf))) (.split 86243018 (.split 86197541 (.split 86174798 .leaf .leaf) (.split 86220281 .leaf .leaf)) (.split 86288483 (.split 86265751 .leaf .leaf) (.split 86311212 .leaf .leaf)))) (.split 86492934 (.split 86402097 (.split 86356659 .leaf (.split 86379380 .leaf .leaf)) (.split 86447521 (.split 86424811 .leaf .leaf) (.split 86470229 .leaf .leaf))) (.split 86583727 (.split 86538336 (.split 86515637 .leaf .leaf) (.split 86561033 .leaf .leaf)) (.split 86629106 (.split 86606418 .leaf .leaf) (.split 86651791 .leaf .leaf))))))

private theorem ok_S086 : checkMTree witness_S086 85331284 86674474 = true := by
  decide +kernel

theorem sound_S086 {v : ℝ} (hv : (85331284 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (86674474 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S086 hv

end Sphere.Work.M813
