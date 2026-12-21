import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S034 : MTree := (.split 13038645 (.split 12914448 (.split 12857188 (.split 12824665 (.split 12808458 .leaf (.split 12816557 .leaf .leaf)) (.split 12840909 (.split 12832783 .leaf .leaf) (.split 12849044 .leaf .leaf))) (.split 12881674 (.split 12865342 .leaf (.split 12873503 .leaf .leaf)) (.split 12898043 (.split 12889854 .leaf .leaf) (.split 12906241 .leaf .leaf)))) (.split 12972150 (.split 12939122 (.split 12922664 .leaf (.split 12930889 .leaf .leaf)) (.split 12955619 (.split 12947366 .leaf .leaf) (.split 12963879 .leaf .leaf))) (.split 13005323 (.split 12988718 (.split 12980430 .leaf .leaf) (.split 12997015 .leaf .leaf)) (.split 13021966 (.split 13013640 .leaf .leaf) (.split 13030300 .leaf .leaf))))) (.split 13164928 (.split 13097314 (.split 13063734 (.split 13046998 .leaf (.split 13055361 .leaf .leaf)) (.split 13080505 (.split 13072115 .leaf .leaf) (.split 13088905 .leaf .leaf))) (.split 13131046 (.split 13114161 (.split 13105733 .leaf .leaf) (.split 13122599 .leaf .leaf)) (.split 13147967 (.split 13139501 .leaf .leaf) (.split 13156443 .leaf .leaf)))) (.split 13224587 (.split 13190440 (.split 13173422 .leaf (.split 13181926 .leaf .leaf)) (.split 13207495 (.split 13198963 .leaf .leaf) (.split 13216037 .leaf .leaf))) (.split 13258888 (.split 13241718 (.split 13233148 .leaf .leaf) (.split 13250298 .leaf .leaf)) (.split 13276097 (.split 13267487 .leaf .leaf) (.split 13284716 .leaf .leaf))))))

private theorem ok_S034 : checkMTree witness_S034 12800367 13293343 = true := by
  decide +kernel

theorem sound_S034 {v : ℝ} (hv : (12800367 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (13293343 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S034 hv

end Sphere.Work.M813
