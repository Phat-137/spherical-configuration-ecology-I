import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S058 : MTree := (.split 42185452 (.split 41702050 (.split 41475752 (.split 41346256 (.split 41281462 .leaf (.split 41313863 .leaf .leaf)) (.split 41411022 (.split 41378642 .leaf .leaf) (.split 41443391 .leaf .leaf))) (.split 41572788 (.split 41508106 .leaf (.split 41540451 .leaf .leaf)) (.split 41637437 (.split 41605116 .leaf .leaf) (.split 41669748 .leaf .leaf)))) (.split 41927913 (.split 41798905 (.split 41734344 .leaf (.split 41766629 .leaf .leaf)) (.split 41863428 (.split 41831171 .leaf .leaf) (.split 41895675 .leaf .leaf))) (.split 42056765 (.split 41992358 (.split 41960140 .leaf .leaf) (.split 42024567 .leaf .leaf)) (.split 42121129 (.split 42088952 .leaf .leaf) (.split 42153296 .leaf .leaf))))) (.split 42666531 (.split 42410251 (.split 42281858 (.split 42217598 .leaf (.split 42249734 .leaf .leaf)) (.split 42346076 (.split 42313973 .leaf .leaf) (.split 42378168 .leaf .leaf))) (.split 42538475 (.split 42474384 (.split 42442323 .leaf .leaf) (.split 42506434 .leaf .leaf)) (.split 42602523 (.split 42570503 .leaf .leaf) (.split 42634533 .leaf .leaf)))) (.split 42890226 (.split 42762462 (.split 42698519 .leaf (.split 42730495 .leaf .leaf)) (.split 42826364 (.split 42794418 .leaf .leaf) (.split 42858300 .leaf .leaf))) (.split 43017826 (.split 42954046 (.split 42922141 .leaf .leaf) (.split 42985941 .leaf .leaf)) (.split 43081564 (.split 43049700 .leaf .leaf) (.split 43113418 .leaf .leaf))))))

private theorem ok_S058 : checkMTree witness_S058 41249053 43145260 = true := by
  decide +kernel

theorem sound_S058 {v : ℝ} (hv : (41249053 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (43145260 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S058 hv

end Sphere.Work.M813
