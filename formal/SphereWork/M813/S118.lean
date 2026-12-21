import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S118 : MTree := (.split 125556883 (.split 125260670 (.split 125122387 (.split 125043353 (.split 125003832 .leaf (.split 125023593 .leaf .leaf)) (.split 125082872 (.split 125063113 .leaf .leaf) (.split 125102630 .leaf .leaf))) (.split 125181654 (.split 125142143 .leaf (.split 125161899 .leaf .leaf)) (.split 125221163 (.split 125201409 .leaf .leaf) (.split 125240917 .leaf .leaf)))) (.split 125398921 (.split 125319925 (.split 125280422 .leaf (.split 125300174 .leaf .leaf)) (.split 125359424 (.split 125339675 .leaf .leaf) (.split 125379173 .leaf .leaf))) (.split 125477907 (.split 125438415 (.split 125418668 .leaf .leaf) (.split 125458161 .leaf .leaf)) (.split 125517397 (.split 125497653 .leaf .leaf) (.split 125537140 .leaf .leaf))))) (.split 125852948 (.split 125695065 (.split 125616108 (.split 125576625 .leaf (.split 125596367 .leaf .leaf)) (.split 125655589 (.split 125635849 .leaf .leaf) (.split 125675327 .leaf .leaf))) (.split 125774012 (.split 125734540 (.split 125714803 .leaf .leaf) (.split 125754276 .leaf .leaf)) (.split 125813481 (.split 125793747 .leaf .leaf) (.split 125833215 .leaf .leaf)))) (.split 125991062 (.split 125912144 (.split 125872680 .leaf (.split 125892412 .leaf .leaf)) (.split 125951604 (.split 125931874 .leaf .leaf) (.split 125971333 .leaf .leaf))) (.split 126069970 (.split 126030518 (.split 126010791 .leaf .leaf) (.split 126050245 .leaf .leaf)) (.split 126109421 (.split 126089696 .leaf .leaf) (.split 126129144 .leaf .leaf))))))

private theorem ok_S118 : checkMTree witness_S118 124984071 126148867 = true := by
  decide +kernel

theorem sound_S118 {v : ℝ} (hv : (124984071 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (126148867 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S118 hv

end Sphere.Work.M813
