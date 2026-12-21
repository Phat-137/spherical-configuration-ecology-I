import SphereWork.M875.IntegerStep
import SphereWork.M875.D6Data
import SphereWork.M875.D6Accs

namespace Sphere.Work.M875

-- W is the lcm of all 46 denominators in cert6.eq (both coordinates).
-- D is lcm(42 * 200^16, d / gcd(d,W) for d in the denominators of d6a1,d6a2).
-- IntegerStep.check verifies these choices independently before accumulation.
private def weightScale : ℕ :=
  498691799008716975041341361216260861992101221496125930956064402897533377919353759022328073238642378486490342534973977567478381007284876583161938866381553471757227955724260568868905110010435714506521266328149772395570030472959933487240351475325252792501330532595146353801117

private def rowScale : ℕ :=
  328668060771900125466193884597288751419283358903513658163200000000000000000000000000000000

private lemma integer_verified :
    IntegerStep.check weightScale rowScale d6a1 cert6 d6a2 = true := by
  decide +kernel

lemma cert6_d6s1_ok : sumStepF d6a1 (certChunk1 cert6) d6a2 = true :=
  IntegerStep.sound weightScale rowScale (by decide) (by decide) d6a1 cert6 d6a2 integer_verified

end Sphere.Work.M875
