import SphereWork.M875.D5Steps

namespace Sphere.Work.M875

private def scaleW : ℕ := 7095169722940340979178396890689952087657403206337666556727850487934775710757386989898158661536622399571108253686383062383424004135459
private def scaleD : ℕ := 462096694655081745000000000000000000000

private lemma checked : IntegerStep.check scaleW scaleD d5eq17 (Grouped.part cert5 17 3) d5eq20 = true := by
  decide +kernel

theorem okD5Eq17 : sumStepF d5eq17 (certChunk1 (Grouped.part cert5 17 3)) d5eq20 = true :=
  IntegerStep.sound scaleW scaleD (by decide) (by decide) _ _ _ checked

end Sphere.Work.M875
