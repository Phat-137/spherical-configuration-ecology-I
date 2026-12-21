import SphereWork.M875.D6Steps

namespace Sphere.Work.M875

theorem chainD6
    (h0 : sumStepF d6a1 (certChunk1 (Grouped.part cert6 0 5)) d6eq5 = true)
    (h5 : sumStepF d6eq5 (certChunk1 (Grouped.part cert6 5 4)) d6eq9 = true)
    (h9 : sumStepF d6eq9 (certChunk1 (Grouped.part cert6 9 4)) d6eq13 = true)
    (h13 : sumStepF d6eq13 (certChunk1 (Grouped.part cert6 13 4)) d6eq17 = true)
    (h17 : sumStepF d6eq17 (certChunk1 (Grouped.part cert6 17 3)) d6eq20 = true)
    (h20 : sumStepF d6eq20 (certChunk1 (Grouped.part cert6 20 3)) d6a2 = true) :
    sumStepF d6a1 (certChunk1 cert6) d6a2 = true := by
  apply Grouped.finish _ _ _ (by decide)
  have hparts : certChunk1 cert6 = certChunk1 (Grouped.part cert6 0 5) ++ certChunk1 (Grouped.part cert6 5 4) ++ certChunk1 (Grouped.part cert6 9 4) ++ certChunk1 (Grouped.part cert6 13 4) ++ certChunk1 (Grouped.part cert6 17 3) ++ certChunk1 (Grouped.part cert6 20 3) := by rfl
  rw [hparts]
  simp only [List.map_append, List.foldl_append]
  rw [Grouped.step d6a1 d6eq5 (Grouped.part cert6 0 5) (by decide) (by decide) h0,
      Grouped.step d6eq5 d6eq9 (Grouped.part cert6 5 4) (by decide) (by decide) h5,
      Grouped.step d6eq9 d6eq13 (Grouped.part cert6 9 4) (by decide) (by decide) h9,
      Grouped.step d6eq13 d6eq17 (Grouped.part cert6 13 4) (by decide) (by decide) h13,
      Grouped.step d6eq17 d6eq20 (Grouped.part cert6 17 3) (by decide) (by decide) h17,
      Grouped.step d6eq20 d6a2 (Grouped.part cert6 20 3) (by decide) (by decide) h20]

end Sphere.Work.M875
