import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S031 : MTree := (.split 11694534 (.split 11591847 (.split 11537734 (.split 11510845 (.split 11497443 .leaf (.split 11504141 .leaf .leaf)) (.split 11524277 (.split 11517558 .leaf .leaf) (.split 11531002 .leaf .leaf))) (.split 11564736 (.split 11551220 (.split 11544474 .leaf .leaf) (.split 11557974 .leaf .leaf)) (.split 11578277 (.split 11571502 .leaf .leaf) (.split 11585058 .leaf .leaf)))) (.split 11639569 (.split 11612257 (.split 11598643 .leaf (.split 11605447 .leaf .leaf)) (.split 11625898 (.split 11619074 .leaf .leaf) (.split 11632730 .leaf .leaf))) (.split 11666995 (.split 11653267 (.split 11646415 .leaf .leaf) (.split 11660126 .leaf .leaf)) (.split 11680750 (.split 11673869 .leaf .leaf) (.split 11687638 .leaf .leaf))))) (.split 11798845 (.split 11743009 (.split 11715266 (.split 11701437 .leaf (.split 11708348 .leaf .leaf)) (.split 11729124 (.split 11722192 .leaf .leaf) (.split 11736062 .leaf .leaf))) (.split 11770869 (.split 11756924 (.split 11749963 .leaf .leaf) (.split 11763894 .leaf .leaf)) (.split 11784841 (.split 11777851 .leaf .leaf) (.split 11791838 .leaf .leaf)))) (.split 11848087 (.split 11819905 (.split 11805857 .leaf (.split 11812876 .leaf .leaf)) (.split 11833979 (.split 11826938 .leaf .leaf) (.split 11841030 .leaf .leaf))) (.split 11876388 (.split 11862222 (.split 11855151 .leaf .leaf) (.split 11869301 .leaf .leaf)) (.split 11890583 (.split 11883481 .leaf .leaf) (.split 11897691 .leaf .leaf))))))

private theorem ok_S031 : checkMTree witness_S031 11490752 11904809 = true := by
  decide +kernel

theorem sound_S031 {v : ℝ} (hv : (11490752 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (11904809 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S031 hv

end Sphere.Work.M813
