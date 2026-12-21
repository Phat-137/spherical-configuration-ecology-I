import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S056 : MTree := (.split 38349698 (.split 37861310 (.split 37633748 (.split 37503834 (.split 37438913 .leaf (.split 37471371 .leaf .leaf)) (.split 37568779 (.split 37536304 .leaf .leaf) (.split 37601262 .leaf .leaf))) (.split 37731243 (.split 37666242 .leaf (.split 37698740 .leaf .leaf)) (.split 37796267 (.split 37763752 .leaf .leaf) (.split 37828786 .leaf .leaf)))) (.split 38089111 (.split 37958912 (.split 37893839 .leaf (.split 37926373 .leaf .leaf)) (.split 38024003 (.split 37991456 .leaf .leaf) (.split 38056555 .leaf .leaf))) (.split 38219376 (.split 38154236 (.split 38121671 .leaf .leaf) (.split 38186803 .leaf .leaf)) (.split 38284531 (.split 38251951 .leaf .leaf) (.split 38317114 .leaf .leaf))))) (.split 38838799 (.split 38577880 (.split 38447474 (.split 38382286 .leaf (.split 38414879 .leaf .leaf)) (.split 38512671 (.split 38480072 .leaf .leaf) (.split 38545274 .leaf .leaf))) (.split 38708324 (.split 38643097 (.split 38610487 .leaf .leaf) (.split 38675710 .leaf .leaf)) (.split 38773558 (.split 38740940 .leaf .leaf) (.split 38806178 .leaf .leaf)))) (.split 39067186 (.split 38936673 (.split 38871422 .leaf (.split 38904047 .leaf .leaf)) (.split 39001928 (.split 38969301 .leaf .leaf) (.split 39034557 .leaf .leaf))) (.split 39197711 (.split 39132448 (.split 39099816 .leaf .leaf) (.split 39165080 .leaf .leaf)) (.split 39262976 (.split 39230344 .leaf .leaf) (.split 39295608 .leaf .leaf))))))

private theorem ok_S056 : checkMTree witness_S056 37406462 39328239 = true := by
  decide +kernel

theorem sound_S056 {v : ℝ} (hv : (37406462 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (39328239 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S056 hv

end Sphere.Work.M813
