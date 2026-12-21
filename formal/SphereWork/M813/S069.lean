import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S069 : MTree := (.split 61243429 (.split 60837977 (.split 60648303 (.split 60539786 (.split 60485491 .leaf (.split 60512642 .leaf .leaf)) (.split 60594056 (.split 60566924 .leaf .leaf) (.split 60621182 .leaf .leaf))) (.split 60729629 (.split 60675418 .leaf (.split 60702526 .leaf .leaf)) (.split 60783815 (.split 60756725 .leaf .leaf) (.split 60810899 .leaf .leaf)))) (.split 61027356 (.split 60919176 (.split 60865049 .leaf (.split 60892115 .leaf .leaf)) (.split 60973278 (.split 60946231 .leaf .leaf) (.split 61000320 .leaf .leaf))) (.split 61135440 (.split 61081410 (.split 61054386 .leaf .leaf) (.split 61108428 .leaf .leaf)) (.split 61189446 (.split 61162446 .leaf .leaf) (.split 61216441 .leaf .leaf))))) (.split 61647545 (.split 61432182 (.split 61324359 (.split 61270412 .leaf (.split 61297389 .leaf .leaf)) (.split 61378282 (.split 61351324 .leaf .leaf) (.split 61405235 .leaf .leaf))) (.split 61539912 (.split 61486058 (.split 61459124 .leaf .leaf) (.split 61512988 .leaf .leaf)) (.split 61593740 (.split 61566829 .leaf .leaf) (.split 61620646 .leaf .leaf)))) (.split 61835681 (.split 61728210 (.split 61674440 .leaf (.split 61701328 .leaf .leaf)) (.split 61781958 (.split 61755087 .leaf .leaf) (.split 61808823 .leaf .leaf))) (.split 61943058 (.split 61889381 (.split 61862534 .leaf .leaf) (.split 61916222 .leaf .leaf)) (.split 61996712 (.split 61969889 .leaf .leaf) (.split 62023531 .leaf .leaf))))))

private theorem ok_S069 : checkMTree witness_S069 60458335 62050344 = true := by
  decide +kernel

theorem sound_S069 {v : ℝ} (hv : (60458335 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (62050344 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S069 hv

end Sphere.Work.M813
