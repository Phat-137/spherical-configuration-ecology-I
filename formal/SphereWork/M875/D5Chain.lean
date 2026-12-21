import SphereWork.M875.D5Steps

namespace Sphere.Work.M875

theorem chainD5
    (h0 : sumStepF d5a1 (certChunk1 (Grouped.part cert5 0 5)) d5eq5 = true)
    (h5 : sumStepF d5eq5 (certChunk1 (Grouped.part cert5 5 4)) d5eq9 = true)
    (h9 : sumStepF d5eq9 (certChunk1 (Grouped.part cert5 9 4)) d5eq13 = true)
    (h13 : sumStepF d5eq13 (certChunk1 (Grouped.part cert5 13 4)) d5eq17 = true)
    (h17 : sumStepF d5eq17 (certChunk1 (Grouped.part cert5 17 3)) d5eq20 = true)
    (h20 : sumStepF d5eq20 (certChunk1 (Grouped.part cert5 20 3)) d5a2 = true) :
    sumStepF d5a1 (certChunk1 cert5) d5a2 = true := by
  apply Grouped.finish _ _ _ (by decide)
  have hparts : certChunk1 cert5 = certChunk1 (Grouped.part cert5 0 5) ++ certChunk1 (Grouped.part cert5 5 4) ++ certChunk1 (Grouped.part cert5 9 4) ++ certChunk1 (Grouped.part cert5 13 4) ++ certChunk1 (Grouped.part cert5 17 3) ++ certChunk1 (Grouped.part cert5 20 3) := by rfl
  rw [hparts]
  simp only [List.map_append, List.foldl_append]
  rw [Grouped.step d5a1 d5eq5 (Grouped.part cert5 0 5) (by decide) (by decide) h0,
      Grouped.step d5eq5 d5eq9 (Grouped.part cert5 5 4) (by decide) (by decide) h5,
      Grouped.step d5eq9 d5eq13 (Grouped.part cert5 9 4) (by decide) (by decide) h9,
      Grouped.step d5eq13 d5eq17 (Grouped.part cert5 13 4) (by decide) (by decide) h13,
      Grouped.step d5eq17 d5eq20 (Grouped.part cert5 17 3) (by decide) (by decide) h17,
      Grouped.step d5eq20 d5a2 (Grouped.part cert5 20 3) (by decide) (by decide) h20]

end Sphere.Work.M875
