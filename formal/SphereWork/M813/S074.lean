import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S074 : MTree := (.split 68989677 (.split 68607947 (.split 68429438 (.split 68327327 (.split 68276242 .leaf (.split 68301787 .leaf .leaf)) (.split 68378391 (.split 68352861 .leaf .leaf) (.split 68403917 .leaf .leaf))) (.split 68505971 (.split 68454953 .leaf (.split 68480464 .leaf .leaf)) (.split 68556968 (.split 68531471 .leaf .leaf) (.split 68582460 .leaf .leaf)))) (.split 68786221 (.split 68684379 (.split 68633429 .leaf (.split 68658906 .leaf .leaf)) (.split 68735309 (.split 68709847 .leaf .leaf) (.split 68760768 .leaf .leaf))) (.split 68887986 (.split 68837114 (.split 68811670 .leaf .leaf) (.split 68862552 .leaf .leaf)) (.split 68938842 (.split 68913416 .leaf .leaf) (.split 68964262 .leaf .leaf))))) (.split 69370337 (.split 69167452 (.split 69065894 (.split 69015087 .leaf (.split 69040494 .leaf .leaf)) (.split 69116682 (.split 69091290 .leaf .leaf) (.split 69142069 .leaf .leaf))) (.split 69268932 (.split 69218200 (.split 69192828 .leaf .leaf) (.split 69243568 .leaf .leaf)) (.split 69319644 (.split 69294291 .leaf .leaf) (.split 69344993 .leaf .leaf)))) (.split 69547618 (.split 69446343 (.split 69395677 .leaf (.split 69421012 .leaf .leaf)) (.split 69496989 (.split 69471668 .leaf .leaf) (.split 69522306 .leaf .leaf))) (.split 69648819 (.split 69598229 (.split 69572926 .leaf .leaf) (.split 69623526 .leaf .leaf)) (.split 69699391 (.split 69674107 .leaf .leaf) (.split 69724670 .leaf .leaf))))))

private theorem ok_S074 : checkMTree witness_S074 68250694 69749945 = true := by
  decide +kernel

theorem sound_S074 {v : ℝ} (hv : (68250694 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (69749945 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S074 hv

end Sphere.Work.M813
