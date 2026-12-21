import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S035 : MTree := (.split 13547828 (.split 13415160 (.split 13354013 (.split 13319286 (.split 13301981 .leaf (.split 13310628 .leaf .leaf)) (.split 13336629 (.split 13327953 .leaf .leaf) (.split 13345315 .leaf .leaf))) (.split 13380159 (.split 13362718 .leaf (.split 13371433 .leaf .leaf)) (.split 13397640 (.split 13388896 .leaf .leaf) (.split 13406395 .leaf .leaf)))) (.split 13476793 (.split 13441515 (.split 13423935 .leaf (.split 13432720 .leaf .leaf)) (.split 13459134 (.split 13450319 .leaf .leaf) (.split 13467957 .leaf .leaf))) (.split 13512230 (.split 13494491 (.split 13485636 .leaf .leaf) (.split 13503355 .leaf .leaf)) (.split 13530009 (.split 13521113 .leaf .leaf) (.split 13538913 .leaf .leaf))))) (.split 13682767 (.split 13610514 (.split 13574632 (.split 13556752 .leaf (.split 13565687 .leaf .leaf)) (.split 13592552 (.split 13583587 .leaf .leaf) (.split 13601528 .leaf .leaf))) (.split 13646557 (.split 13628514 (.split 13619509 .leaf .leaf) (.split 13637531 .leaf .leaf)) (.split 13664641 (.split 13655595 .leaf .leaf) (.split 13673699 .leaf .leaf)))) (.split 13746531 (.split 13710031 (.split 13691845 .leaf (.split 13700933 .leaf .leaf)) (.split 13728260 (.split 13719141 .leaf .leaf) (.split 13737390 .leaf .leaf))) (.split 13783194 (.split 13764842 (.split 13755682 .leaf .leaf) (.split 13774014 .leaf .leaf)) (.split 13801589 (.split 13792387 .leaf .leaf) (.split 13810802 .leaf .leaf))))))

private theorem ok_S035 : checkMTree witness_S035 13293343 13820026 = true := by
  decide +kernel

theorem sound_S035 {v : ℝ} (hv : (13293343 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (13820026 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S035 hv

end Sphere.Work.M813
