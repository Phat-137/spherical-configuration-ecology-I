import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S068 : MTree := (.split 59640786 (.split 59229920 (.split 59037699 (.split 58927717 (.split 58872689 .leaf (.split 58900206 .leaf .leaf)) (.split 58982721 (.split 58955222 .leaf .leaf) (.split 59010214 .leaf .leaf))) (.split 59120117 (.split 59065178 .leaf (.split 59092650 .leaf .leaf)) (.split 59175031 (.split 59147577 .leaf .leaf) (.split 59202479 .leaf .leaf)))) (.split 59421832 (.split 59312207 (.split 59257356 .leaf (.split 59284785 .leaf .leaf)) (.split 59367032 (.split 59339623 .leaf .leaf) (.split 59394435 .leaf .leaf))) (.split 59531359 (.split 59476608 (.split 59449223 .leaf .leaf) (.split 59503986 .leaf .leaf)) (.split 59586085 (.split 59558725 .leaf .leaf) (.split 59613438 .leaf .leaf))))) (.split 60050254 (.split 59832045 (.split 59722793 (.split 59668128 .leaf (.split 59695464 .leaf .leaf)) (.split 59777432 (.split 59750115 .leaf .leaf) (.split 59804742 .leaf .leaf))) (.split 59941199 (.split 59886634 (.split 59859343 .leaf .leaf) (.split 59913920 .leaf .leaf)) (.split 59995738 (.split 59968471 .leaf .leaf) (.split 60022999 .leaf .leaf)))) (.split 60240864 (.split 60131981 (.split 60077503 .leaf (.split 60104745 .leaf .leaf)) (.split 60186436 (.split 60159212 .leaf .leaf) (.split 60213653 .leaf .leaf))) (.split 60349648 (.split 60295268 (.split 60268069 .leaf .leaf) (.split 60322461 .leaf .leaf)) (.split 60404004 (.split 60376829 .leaf .leaf) (.split 60431173 .leaf .leaf))))))

private theorem ok_S068 : checkMTree witness_S068 58845164 60458335 = true := by
  decide +kernel

theorem sound_S068 {v : ℝ} (hv : (58845164 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (60458335 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S068 hv

end Sphere.Work.M813
