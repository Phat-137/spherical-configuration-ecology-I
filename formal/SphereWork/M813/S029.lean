import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S029 : MTree := (.split 10921858 (.split 10830918 (.split 10788947 (.split 10765093 (.split 10753201 .leaf (.split 10759144 .leaf .leaf)) (.split 10777009 (.split 10771048 .leaf .leaf) (.split 10782974 .leaf .leaf))) (.split 10806898 (.split 10794924 .leaf (.split 10800908 .leaf .leaf)) (.split 10818896 (.split 10812893 .leaf .leaf) (.split 10824903 .leaf .leaf)))) (.split 10873188 (.split 10848998 (.split 10836938 .leaf (.split 10842965 .leaf .leaf)) (.split 10861081 (.split 10855036 .leaf .leaf) (.split 10867131 .leaf .leaf))) (.split 10897474 (.split 10885318 (.split 10879250 .leaf .leaf) (.split 10891393 .leaf .leaf)) (.split 10909654 (.split 10903561 .leaf .leaf) (.split 10915753 .leaf .leaf))))) (.split 11014177 (.split 10964765 (.split 10940209 (.split 10927969 .leaf (.split 10934086 .leaf .leaf)) (.split 10952475 (.split 10946340 .leaf .leaf) (.split 10958618 .leaf .leaf))) (.split 10989420 (.split 10977080 (.split 10970920 .leaf .leaf) (.split 10983247 .leaf .leaf)) (.split 11001787 (.split 10995600 .leaf .leaf) (.split 11007978 .leaf .leaf)))) (.split 11057737 (.split 11032807 (.split 11020381 .leaf (.split 11026590 .leaf .leaf)) (.split 11045259 (.split 11039030 .leaf .leaf) (.split 11051494 .leaf .leaf))) (.split 11082768 (.split 11070240 (.split 11063985 .leaf .leaf) (.split 11076501 .leaf .leaf)) (.split 11095322 (.split 11089042 .leaf .leaf) (.split 11101608 .leaf .leaf))))))

private theorem ok_S029 : checkMTree witness_S029 10747264 11107901 = true := by
  decide +kernel

theorem sound_S029 {v : ℝ} (hv : (10747264 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (11107901 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S029 hv

end Sphere.Work.M813
