import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S063 : MTree := (.split 51279918 (.split 50837624 (.split 50600988 (.split 50482475 (.split 50423168 .leaf (.split 50452826 .leaf .leaf)) (.split 50541748 (.split 50512115 .leaf .leaf) (.split 50571372 .leaf .leaf))) (.split 50719370 (.split 50660196 (.split 50630597 .leaf .leaf) (.split 50689787 .leaf .leaf)) (.split 50778512 (.split 50748944 .leaf .leaf) (.split 50808072 .leaf .leaf)))) (.split 51044256 (.split 50926229 (.split 50867167 .leaf (.split 50896702 .leaf .leaf)) (.split 50985259 (.split 50955748 .leaf .leaf) (.split 51014761 .leaf .leaf))) (.split 51162151 (.split 51103219 (.split 51073742 .leaf .leaf) (.split 51132689 .leaf .leaf)) (.split 51221051 (.split 51191605 .leaf .leaf) (.split 51250488 .leaf .leaf))))) (.split 51720416 (.split 51485707 (.split 51368161 (.split 51309341 .leaf (.split 51338755 .leaf .leaf)) (.split 51426951 (.split 51397560 .leaf .leaf) (.split 51456332 .leaf .leaf))) (.split 51603124 (.split 51544431 (.split 51515073 .leaf .leaf) (.split 51573782 .leaf .leaf)) (.split 51661786 (.split 51632458 .leaf .leaf) (.split 51691105 .leaf .leaf)))) (.split 51925370 (.split 51808301 (.split 51749719 .leaf (.split 51779014 .leaf .leaf)) (.split 51866852 (.split 51837580 .leaf .leaf) (.split 51896115 .leaf .leaf))) (.split 52042318 (.split 51983860 (.split 51954618 .leaf .leaf) (.split 52013093 .leaf .leaf)) (.split 52100744 (.split 52071535 .leaf .leaf) (.split 52129945 .leaf .leaf))))))

private theorem ok_S063 : checkMTree witness_S063 50393503 52159139 = true := by
  decide +kernel

theorem sound_S063 {v : ℝ} (hv : (50393503 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (52159139 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S063 hv

end Sphere.Work.M813
