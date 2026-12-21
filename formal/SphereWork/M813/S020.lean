import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S020 : MTree := (.split 8367827 (.split 8311840 (.split 8285953 (.split 8271227 (.split 8263883 .leaf (.split 8267555 .leaf .leaf)) (.split 8278584 (.split 8274905 .leaf .leaf) (.split 8282268 .leaf .leaf))) (.split 8297029 (.split 8289641 .leaf (.split 8293334 .leaf .leaf)) (.split 8304428 (.split 8300727 .leaf .leaf) (.split 8308133 .leaf .leaf)))) (.split 8337880 (.split 8322979 (.split 8315550 .leaf (.split 8319264 .leaf .leaf)) (.split 8330423 (.split 8326700 .leaf .leaf) (.split 8334151 .leaf .leaf))) (.split 8352829 (.split 8345348 (.split 8341613 .leaf .leaf) (.split 8349087 .leaf .leaf)) (.split 8360321 (.split 8356573 .leaf .leaf) (.split 8364072 .leaf .leaf))))) (.split 8424509 (.split 8394187 (.split 8379104 (.split 8371582 .leaf (.split 8375342 .leaf .leaf)) (.split 8386639 (.split 8382871 .leaf .leaf) (.split 8390410 .leaf .leaf))) (.split 8409321 (.split 8401748 (.split 8397964 .leaf .leaf) (.split 8405533 .leaf .leaf)) (.split 8416910 (.split 8413113 .leaf .leaf) (.split 8420707 .leaf .leaf)))) (.split 8451206 (.split 8435932 (.split 8428313 .leaf (.split 8432122 .leaf .leaf)) (.split 8443563 (.split 8439747 .leaf .leaf) (.split 8447382 .leaf .leaf))) (.split 8466532 (.split 8458862 (.split 8455032 .leaf .leaf) (.split 8462695 .leaf .leaf)) (.split 8474214 (.split 8470370 .leaf .leaf) (.split 8478060 .leaf .leaf))))))

private theorem ok_S020 : checkMTree witness_S020 8260216 8481910 = true := by
  decide +kernel

theorem sound_S020 {v : ℝ} (hv : (8260216 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (8481910 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S020 hv

end Sphere.Work.M813
