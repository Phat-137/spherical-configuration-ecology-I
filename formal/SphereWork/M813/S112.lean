import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S112 : MTree := (.split 118521068 (.split 118220593 (.split 118080296 (.split 118000106 (.split 117960007 .leaf (.split 117980057 .leaf .leaf)) (.split 118040203 (.split 118020155 .leaf .leaf) (.split 118060250 .leaf .leaf))) (.split 118140429 (.split 118100341 .leaf (.split 118120386 .leaf .leaf)) (.split 118180512 (.split 118160471 .leaf .leaf) (.split 118200553 .leaf .leaf)))) (.split 118360841 (.split 118280706 (.split 118240632 .leaf (.split 118260669 .leaf .leaf)) (.split 118320775 (.split 118300741 .leaf .leaf) (.split 118340809 .leaf .leaf))) (.split 118440963 (.split 118400905 (.split 118380874 .leaf .leaf) (.split 118420935 .leaf .leaf)) (.split 118481018 (.split 118460991 .leaf .leaf) (.split 118501043 .leaf .leaf))))) (.split 118821331 (.split 118661218 (.split 118581138 (.split 118541093 .leaf (.split 118561116 .leaf .leaf)) (.split 118621180 (.split 118601160 .leaf .leaf) (.split 118641199 .leaf .leaf))) (.split 118741283 (.split 118701252 (.split 118681235 .leaf .leaf) (.split 118721268 .leaf .leaf)) (.split 118781308 (.split 118761296 .leaf .leaf) (.split 118801320 .leaf .leaf)))) (.split 118961383 (.split 118881359 (.split 118841341 .leaf (.split 118861350 .leaf .leaf)) (.split 118921373 (.split 118901366 .leaf .leaf) (.split 118941378 .leaf .leaf))) (.split 119041390 (.split 119001388 (.split 118981386 .leaf .leaf) (.split 119021389 .leaf .leaf)) (.split 119081389 (.split 119061390 .leaf .leaf) (.split 119101387 .leaf .leaf))))))

private theorem ok_S112 : checkMTree witness_S112 117939955 119121384 = true := by
  decide +kernel

theorem sound_S112 {v : ℝ} (hv : (117939955 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (119121384 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S112 hv

end Sphere.Work.M813
