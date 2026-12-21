import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S082 : MTree := (.split 80534587 (.split 80181573 (.split 80016572 (.split 79922210 (.split 79875008 .leaf (.split 79898611 .leaf .leaf)) (.split 79969398 (.split 79945806 .leaf .leaf) (.split 79992987 .leaf .leaf))) (.split 80087308 (.split 80040154 .leaf (.split 80063733 .leaf .leaf)) (.split 80134447 (.split 80110879 .leaf .leaf) (.split 80158012 .leaf .leaf)))) (.split 80346409 (.split 80252238 (.split 80205132 .leaf (.split 80228687 .leaf .leaf)) (.split 80299330 (.split 80275786 .leaf .leaf) (.split 80322871 .leaf .leaf))) (.split 80440525 (.split 80393473 (.split 80369943 .leaf .leaf) (.split 80417000 .leaf .leaf)) (.split 80487563 (.split 80464046 .leaf .leaf) (.split 80511077 .leaf .leaf))))) (.split 80886830 (.split 80699062 (.split 80605096 (.split 80558094 .leaf (.split 80581597 .leaf .leaf)) (.split 80652086 (.split 80628593 .leaf .leaf) (.split 80675575 .leaf .leaf))) (.split 80792972 (.split 80746023 (.split 80722544 .leaf .leaf) (.split 80769499 .leaf .leaf)) (.split 80839907 (.split 80816441 .leaf .leaf) (.split 80863371 .leaf .leaf)))) (.split 81050950 (.split 80957188 (.split 80910286 .leaf (.split 80933739 .leaf .leaf)) (.split 81004076 (.split 80980633 .leaf .leaf) (.split 81027515 .leaf .leaf))) (.split 81144660 (.split 81097812 (.split 81074383 .leaf .leaf) (.split 81121238 .leaf .leaf)) (.split 81191493 (.split 81168078 .leaf .leaf) (.split 81214906 .leaf .leaf))))))

private theorem ok_S082 : checkMTree witness_S082 79851402 81238315 = true := by
  decide +kernel

theorem sound_S082 {v : ℝ} (hv : (79851402 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (81238315 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S082 hv

end Sphere.Work.M813
