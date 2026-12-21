import SphereWork.M875.D5Steps

namespace Sphere.Work.M875

private def scaleW : ℕ := 1367875404461218619467591457622894175372547369642889253273154133012295298006051087314084954990673298548507471310272423825607095457
private def scaleD : ℕ := 285344708949512977537500000000000000000000

private lemma checked : IntegerStep.check scaleW scaleD d5eq20 (Grouped.part cert5 20 3) d5a2 = true := by
  decide +kernel

theorem okD5Eq20 : sumStepF d5eq20 (certChunk1 (Grouped.part cert5 20 3)) d5a2 = true :=
  IntegerStep.sound scaleW scaleD (by decide) (by decide) _ _ _ checked

end Sphere.Work.M875
