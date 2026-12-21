import SphereWork.M875.D5Steps

namespace Sphere.Work.M875

private def scaleW : ℕ := 2365056574313446993059465630229984029219134402112555518909283495978258570252462329966052887178874133190369417895461020794474668045153
private def scaleD : ℕ := 462096694655081745000000000000000000000

private lemma checked : IntegerStep.check scaleW scaleD d5a1 (Grouped.part cert5 0 5) d5eq5 = true := by
  decide +kernel

theorem okD5Eq0 : sumStepF d5a1 (certChunk1 (Grouped.part cert5 0 5)) d5eq5 = true :=
  IntegerStep.sound scaleW scaleD (by decide) (by decide) _ _ _ checked

end Sphere.Work.M875
