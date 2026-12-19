import SphereWork.M721.FastCover

namespace Sphere.Proofs.M721Work.TickForce.FastCover.Mid0
open Sphere.Proofs.M721Work.TickForce HintedCover

def b600 : PackedBox := ⟨⟨121118077712,121977071175⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e600 : MidExclWitness := ⟨⟨633703734129,634080770810⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok600 : middleExcludedW b600.view e600 = true := by decide +kernel
theorem c600 : Cover false b600 := .exclMid b600 e600 rfl ok600
def b603 : PackedBox := ⟨⟨120259084250,121977071175⟩,⟨274877906750,412316860312⟩,⟨(-109951162800),0⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e603 : MidExclWitness := ⟨⟨633336776498,634090989330⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok603 : middleExcludedW b603.view e603 = true := by decide +kernel
theorem c603 : Cover false b603 := .exclMid b603 e603 rfl ok603
def b608 : PackedBox := ⟨⟨120259084250,121118077712⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e608 : MidExclWitness := ⟨⟨633357383005,633734516592⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok608 : middleExcludedW b608.view e608 = true := by decide +kernel
theorem c608 : Cover false b608 := .exclMid b608 e608 rfl ok608
def b615 : PackedBox := ⟨⟨121118077712,121977071175⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e615 : MidExclWitness := ⟨⟨633336776498,633719180129⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok615 : middleExcludedW b615.view e615 = true := by decide +kernel
theorem c615 : Cover false b615 := .exclMid b615 e615 rfl ok615
def b623 : PackedBox := ⟨⟨120259084250,121118077712⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e623 : MidExclWitness := ⟨⟨634080770805,634447261780⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok623 : middleExcludedW b623.view e623 = true := by decide +kernel
theorem c623 : Cover false b623 := .exclMid b623 e623 rfl ok623
def b626 : PackedBox := ⟨⟨121118077712,121977071175⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e626 : MidExclWitness := ⟨⟨634070479390,634442155410⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok626 : middleExcludedW b626.view e626 = true := by decide +kernel
theorem c626 : Cover false b626 := .exclMid b626 e626 rfl ok626
def b639 : PackedBox := ⟨⟨121977071175,123695058100⟩,⟨274877906750,412316860312⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e639 : MidExclWitness := ⟨⟨633295124548,634070479395⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok639 : middleExcludedW b639.view e639 = true := by decide +kernel
theorem c639 : Cover false b639 := .exclMid b639 e639 rfl ok639
def b642 : PackedBox := ⟨⟨121977071175,122836064637⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e642 : MidExclWitness := ⟨⟨633316023683,633703734135⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok642 : middleExcludedW b642.view e642 = true := by decide +kernel
theorem c642 : Cover false b642 := .exclMid b642 e642 rfl ok642
def b644 : PackedBox := ⟨⟨121977071175,122836064637⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e644 : MidExclWitness := ⟨⟨633688178595,634070479395⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok644 : middleExcludedW b644.view e644 = true := by decide +kernel
theorem c644 : Cover false b644 := .exclMid b644 e644 rfl ok644
def b647 : PackedBox := ⟨⟨122836064637,123695058100⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e647 : MidExclWitness := ⟨⟨633295124548,633688178601⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok647 : middleExcludedW b647.view e647 = true := by decide +kernel
theorem c647 : Cover false b647 := .exclMid b647 e647 rfl ok647
def b649 : PackedBox := ⟨⟨122836064637,123695058100⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e649 : MidExclWitness := ⟨⟨633672513514,634060115080⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok649 : middleExcludedW b649.view e649 = true := by decide +kernel
theorem c649 : Cover false b649 := .exclMid b649 e649 rfl ok649
def b652 : PackedBox := ⟨⟨121977071175,123695058100⟩,⟨274877906750,412316860312⟩,⟨(-109951162800),0⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e652 : MidExclWitness := ⟨⟨633295124548,634070479395⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok652 : middleExcludedW b652.view e652 = true := by decide +kernel
theorem c652 : Cover false b652 := .exclMid b652 e652 rfl ok652
def b657 : PackedBox := ⟨⟨121977071175,122836064637⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e657 : MidExclWitness := ⟨⟨633316023683,633703734135⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok657 : middleExcludedW b657.view e657 = true := by decide +kernel
theorem c657 : Cover false b657 := .exclMid b657 e657 rfl ok657
def b664 : PackedBox := ⟨⟨122836064637,123695058100⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e664 : MidExclWitness := ⟨⟨633295124548,633688178601⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok664 : middleExcludedW b664.view e664 = true := by decide +kernel
theorem c664 : Cover false b664 := .exclMid b664 e664 rfl ok664
def b672 : PackedBox := ⟨⟨121977071175,122836064637⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e672 : MidExclWitness := ⟨⟨634060115075,634437012653⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok672 : middleExcludedW b672.view e672 = true := by decide +kernel
theorem c672 : Cover false b672 := .exclMid b672 e672 rfl ok672
def b675 : PackedBox := ⟨⟨122836064637,123695058100⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e675 : MidExclWitness := ⟨⟨634049677856,634431833511⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok675 : middleExcludedW b675.view e675 = true := by decide +kernel
theorem c675 : Cover false b675 := .exclMid b675 e675 rfl ok675
def b771 : PackedBox := ⟨⟨123695058100,125413045025⟩,⟨274877906750,412316860312⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e771 : MidExclWitness := ⟨⟨633252887256,634049677861⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok771 : middleExcludedW b771.view e771 = true := by decide +kernel
theorem c771 : Cover false b771 := .exclMid b771 e771 rfl ok771
def b774 : PackedBox := ⟨⟨123695058100,124554051562⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e774 : MidExclWitness := ⟨⟨633274079077,633672513519⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok774 : middleExcludedW b774.view e774 = true := by decide +kernel
theorem c774 : Cover false b774 := .exclMid b774 e774 rfl ok774
def b776 : PackedBox := ⟨⟨123695058100,124554051562⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e776 : MidExclWitness := ⟨⟨633656738877,634049677861⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok776 : middleExcludedW b776.view e776 = true := by decide +kernel
theorem c776 : Cover false b776 := .exclMid b776 e776 rfl ok776
def b779 : PackedBox := ⟨⟨124554051562,125413045025⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e779 : MidExclWitness := ⟨⟨633252887256,633656738883⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok779 : middleExcludedW b779.view e779 = true := by decide +kernel
theorem c779 : Cover false b779 := .exclMid b779 e779 rfl ok779
def b781 : PackedBox := ⟨⟨124554051562,125413045025⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e781 : MidExclWitness := ⟨⟨633640854676,634039167737⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok781 : middleExcludedW b781.view e781 = true := by decide +kernel
theorem c781 : Cover false b781 := .exclMid b781 e781 rfl ok781
def b784 : PackedBox := ⟨⟨123695058100,125413045025⟩,⟨274877906750,412316860312⟩,⟨(-109951162800),0⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e784 : MidExclWitness := ⟨⟨633252887256,634049677861⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok784 : middleExcludedW b784.view e784 = true := by decide +kernel
theorem c784 : Cover false b784 := .exclMid b784 e784 rfl ok784
def b789 : PackedBox := ⟨⟨123695058100,124554051562⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e789 : MidExclWitness := ⟨⟨633274079077,633672513519⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok789 : middleExcludedW b789.view e789 = true := by decide +kernel
theorem c789 : Cover false b789 := .exclMid b789 e789 rfl ok789
def b796 : PackedBox := ⟨⟨124554051562,125413045025⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e796 : MidExclWitness := ⟨⟨633252887256,633656738883⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok796 : middleExcludedW b796.view e796 = true := by decide +kernel
theorem c796 : Cover false b796 := .exclMid b796 e796 rfl ok796
def b804 : PackedBox := ⟨⟨123695058100,124554051562⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e804 : MidExclWitness := ⟨⟨634039167730,634426617981⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok804 : middleExcludedW b804.view e804 = true := by decide +kernel
theorem c804 : Cover false b804 := .exclMid b804 e804 rfl ok804
def b807 : PackedBox := ⟨⟨124554051562,125413045025⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e807 : MidExclWitness := ⟨⟨634028584695,634421366063⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok807 : middleExcludedW b807.view e807 = true := by decide +kernel
theorem c807 : Cover false b807 := .exclMid b807 e807 rfl ok807
def b820 : PackedBox := ⟨⟨125413045025,127131031950⟩,⟨274877906750,412316860312⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e820 : MidExclWitness := ⟨⟨633210064505,634028584701⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok820 : middleExcludedW b820.view e820 = true := by decide +kernel
theorem c820 : Cover false b820 := .exclMid b820 e820 rfl ok820
def b823 : PackedBox := ⟨⟨125413045025,126272038487⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e823 : MidExclWitness := ⟨⟨633231549070,633640854681⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok823 : middleExcludedW b823.view e823 = true := by decide +kernel
theorem c823 : Cover false b823 := .exclMid b823 e823 rfl ok823
def b825 : PackedBox := ⟨⟨125413045025,126272038487⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e825 : MidExclWitness := ⟨⟨633624860903,634028584701⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok825 : middleExcludedW b825.view e825 = true := by decide +kernel
theorem c825 : Cover false b825 := .exclMid b825 e825 rfl ok825
def b828 : PackedBox := ⟨⟨126272038487,127131031950⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e828 : MidExclWitness := ⟨⟨633210064505,633624860908⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok828 : middleExcludedW b828.view e828 = true := by decide +kernel
theorem c828 : Cover false b828 := .exclMid b828 e828 rfl ok828
def b830 : PackedBox := ⟨⟨126272038487,127131031950⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e830 : MidExclWitness := ⟨⟨633608757550,634017928751⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok830 : middleExcludedW b830.view e830 = true := by decide +kernel
theorem c830 : Cover false b830 := .exclMid b830 e830 rfl ok830
def b833 : PackedBox := ⟨⟨125413045025,127131031950⟩,⟨274877906750,412316860312⟩,⟨(-109951162800),0⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e833 : MidExclWitness := ⟨⟨633210064505,634028584701⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok833 : middleExcludedW b833.view e833 = true := by decide +kernel
theorem c833 : Cover false b833 := .exclMid b833 e833 rfl ok833
def b838 : PackedBox := ⟨⟨125413045025,126272038487⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e838 : MidExclWitness := ⟨⟨633231549070,633640854681⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok838 : middleExcludedW b838.view e838 = true := by decide +kernel
theorem c838 : Cover false b838 := .exclMid b838 e838 rfl ok838
def b845 : PackedBox := ⟨⟨126272038487,127131031950⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e845 : MidExclWitness := ⟨⟨633210064505,633624860908⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok845 : middleExcludedW b845.view e845 = true := by decide +kernel
theorem c845 : Cover false b845 := .exclMid b845 e845 rfl ok845
def b853 : PackedBox := ⟨⟨125413045025,126272038487⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e853 : MidExclWitness := ⟨⟨634017928745,634416077754⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok853 : middleExcludedW b853.view e853 = true := by decide +kernel
theorem c853 : Cover false b853 := .exclMid b853 e853 rfl ok853
def b856 : PackedBox := ⟨⟨126272038487,127131031950⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e856 : MidExclWitness := ⟨⟨634007199877,634410753056⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok856 : middleExcludedW b856.view e856 = true := by decide +kernel
theorem c856 : Cover false b856 := .exclMid b856 e856 rfl ok856
def b942 : PackedBox := ⟨⟨127131031950,128849018875⟩,⟨274877906750,412316860312⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e942 : MidExclWitness := ⟨⟨633166656176,634007199883⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok942 : middleExcludedW b942.view e942 = true := by decide +kernel
theorem c942 : Cover false b942 := .exclMid b942 e942 rfl ok942
def b945 : PackedBox := ⟨⟨127131031950,127990025412⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e945 : MidExclWitness := ⟨⟨633188433546,633608757555⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok945 : middleExcludedW b945.view e945 = true := by decide +kernel
theorem c945 : Cover false b945 := .exclMid b945 e945 rfl ok945
def b947 : PackedBox := ⟨⟨127131031950,127990025412⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e947 : MidExclWitness := ⟨⟨633592544607,634007199883⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok947 : middleExcludedW b947.view e947 = true := by decide +kernel
theorem c947 : Cover false b947 := .exclMid b947 e947 rfl ok947
def b950 : PackedBox := ⟨⟨127990025412,128849018875⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e950 : MidExclWitness := ⟨⟨633166656176,633592544613⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok950 : middleExcludedW b950.view e950 = true := by decide +kernel
theorem c950 : Cover false b950 := .exclMid b950 e950 rfl ok950
def b952 : PackedBox := ⟨⟨127990025412,128849018875⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e952 : MidExclWitness := ⟨⟨633576222068,633996398094⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok952 : middleExcludedW b952.view e952 = true := by decide +kernel
theorem c952 : Cover false b952 := .exclMid b952 e952 rfl ok952
def b955 : PackedBox := ⟨⟨127131031950,128849018875⟩,⟨274877906750,412316860312⟩,⟨(-109951162800),0⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e955 : MidExclWitness := ⟨⟨633166656176,634007199883⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok955 : middleExcludedW b955.view e955 = true := by decide +kernel
theorem c955 : Cover false b955 := .exclMid b955 e955 rfl ok955
def b960 : PackedBox := ⟨⟨127131031950,127990025412⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e960 : MidExclWitness := ⟨⟨633188433546,633608757555⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok960 : middleExcludedW b960.view e960 = true := by decide +kernel
theorem c960 : Cover false b960 := .exclMid b960 e960 rfl ok960
def b967 : PackedBox := ⟨⟨127990025412,128849018875⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e967 : MidExclWitness := ⟨⟨633166656176,633592544613⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok967 : middleExcludedW b967.view e967 = true := by decide +kernel
theorem c967 : Cover false b967 := .exclMid b967 e967 rfl ok967
def b975 : PackedBox := ⟨⟨127131031950,127990025412⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e975 : MidExclWitness := ⟨⟨633996398088,634405391967⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok975 : middleExcludedW b975.view e975 = true := by decide +kernel
theorem c975 : Cover false b975 := .exclMid b975 e975 rfl ok975
def b978 : PackedBox := ⟨⟨127990025412,128849018875⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e978 : MidExclWitness := ⟨⟨633985523374,634399994485⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok978 : middleExcludedW b978.view e978 = true := by decide +kernel
theorem c978 : Cover false b978 := .exclMid b978 e978 rfl ok978
def b991 : PackedBox := ⟨⟨128849018875,130567005800⟩,⟨274877906750,412316860312⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e991 : MidExclWitness := ⟨⟨633122662148,633985523380⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok991 : middleExcludedW b991.view e991 = true := by decide +kernel
theorem c991 : Cover false b991 := .exclMid b991 e991 rfl ok991
def b994 : PackedBox := ⟨⟨128849018875,129708012337⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e994 : MidExclWitness := ⟨⟨633144732382,633576222074⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok994 : middleExcludedW b994.view e994 = true := by decide +kernel
theorem c994 : Cover false b994 := .exclMid b994 e994 rfl ok994
def b996 : PackedBox := ⟨⟨128849018875,129708012337⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e996 : MidExclWitness := ⟨⟨633559789923,633985523380⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok996 : middleExcludedW b996.view e996 = true := by decide +kernel
theorem c996 : Cover false b996 := .exclMid b996 e996 rfl ok996
def b999 : PackedBox := ⟨⟨129708012337,130567005800⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e999 : MidExclWitness := ⟨⟨633122662148,633559789929⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok999 : middleExcludedW b999.view e999 = true := by decide +kernel
theorem c999 : Cover false b999 := .exclMid b999 e999 rfl ok999
def b1001 : PackedBox := ⟨⟨129708012337,130567005800⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e1001 : MidExclWitness := ⟨⟨633543248164,633974575736⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok1001 : middleExcludedW b1001.view e1001 = true := by decide +kernel
theorem c1001 : Cover false b1001 := .exclMid b1001 e1001 rfl ok1001
def b1004 : PackedBox := ⟨⟨128849018875,130567005800⟩,⟨274877906750,412316860312⟩,⟨(-109951162800),0⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e1004 : MidExclWitness := ⟨⟨633122662148,633985523380⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok1004 : middleExcludedW b1004.view e1004 = true := by decide +kernel
theorem c1004 : Cover false b1004 := .exclMid b1004 e1004 rfl ok1004
def b1020 : PackedBox := ⟨⟨128849018875,129708012337⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e1020 : MidExclWitness := ⟨⟨633974575730,634394560611⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok1020 : middleExcludedW b1020.view e1020 = true := by decide +kernel
theorem c1020 : Cover false b1020 := .exclMid b1020 e1020 rfl ok1020
def b1023 : PackedBox := ⟨⟨129708012337,130567005800⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e1023 : MidExclWitness := ⟨⟨633963555155,634389090342⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok1023 : middleExcludedW b1023.view e1023 = true := by decide +kernel
theorem c1023 : Cover false b1023 := .exclMid b1023 e1023 rfl ok1023
def b1102 : PackedBox := ⟨⟨130567005800,132284992725⟩,⟨274877906750,412316860312⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e1102 : MidExclWitness := ⟨⟨633078082300,633963555160⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok1102 : middleExcludedW b1102.view e1102 = true := by decide +kernel
theorem c1102 : Cover false b1102 := .exclMid b1102 e1102 rfl ok1102
def b1105 : PackedBox := ⟨⟨130567005800,131425999262⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e1105 : MidExclWitness := ⟨⟨633100445459,633543248170⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok1105 : middleExcludedW b1105.view e1105 = true := by decide +kernel
theorem c1105 : Cover false b1105 := .exclMid b1105 e1105 rfl ok1105
def b1107 : PackedBox := ⟨⟨130567005800,131425999262⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e1107 : MidExclWitness := ⟨⟨633526596782,633963555160⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok1107 : middleExcludedW b1107.view e1107 = true := by decide +kernel
theorem c1107 : Cover false b1107 := .exclMid b1107 e1107 rfl ok1107
def b1110 : PackedBox := ⟨⟨131425999262,132284992725⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e1110 : MidExclWitness := ⟨⟨633078082300,633526596788⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok1110 : middleExcludedW b1110.view e1110 = true := by decide +kernel
theorem c1110 : Cover false b1110 := .exclMid b1110 e1110 rfl ok1110
def b1112 : PackedBox := ⟨⟨131425999262,132284992725⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e1112 : MidExclWitness := ⟨⟨633509835769,633952461647⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok1112 : middleExcludedW b1112.view e1112 = true := by decide +kernel
theorem c1112 : Cover false b1112 := .exclMid b1112 e1112 rfl ok1112
def b1115 : PackedBox := ⟨⟨130567005800,132284992725⟩,⟨274877906750,412316860312⟩,⟨(-109951162800),0⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e1115 : MidExclWitness := ⟨⟨633078082300,633963555160⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok1115 : middleExcludedW b1115.view e1115 = true := by decide +kernel
theorem c1115 : Cover false b1115 := .exclMid b1115 e1115 rfl ok1115
def b1129 : PackedBox := ⟨⟨132284992725,134002979650⟩,⟨274877906750,412316860312⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e1129 : MidExclWitness := ⟨⟨633032916507,633941295195⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok1129 : middleExcludedW b1129.view e1129 = true := by decide +kernel
theorem c1129 : Cover false b1129 := .exclMid b1129 e1129 rfl ok1129
def b1131 : PackedBox := ⟨⟨132284992725,134002979650⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e1131 : MidExclWitness := ⟨⟨633032916507,633509835775⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok1131 : middleExcludedW b1131.view e1131 = true := by decide +kernel
theorem c1131 : Cover false b1131 := .exclMid b1131 e1131 rfl ok1131
def b1134 : PackedBox := ⟨⟨132284992725,133143986187⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e1134 : MidExclWitness := ⟨⟨633492965116,633941295195⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok1134 : middleExcludedW b1134.view e1134 = true := by decide +kernel
theorem c1134 : Cover false b1134 := .exclMid b1134 e1134 rfl ok1134
def b1137 : PackedBox := ⟨⟨133143986187,134002979650⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e1137 : MidExclWitness := ⟨⟨633475984814,633930055797⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok1137 : middleExcludedW b1137.view e1137 = true := by decide +kernel
theorem c1137 : Cover false b1137 := .exclMid b1137 e1137 rfl ok1137
end Sphere.Proofs.M721Work.TickForce.FastCover.Mid0
