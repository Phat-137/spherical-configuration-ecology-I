import SphereWork.M721.FastCover

namespace Sphere.Proofs.M721Work.TickForce.FastCover.Mid0
open Sphere.Proofs.M721Work.TickForce HintedCover

def b10 : PackedBox := ⟨⟨109951162700,111669149625⟩,⟨274877906750,412316860312⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e10 : MidExclWitness := ⟨⟨633574402363,634207926924⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok10 : middleExcludedW b10.view e10 = true := by decide +kernel
theorem c10 : Cover false b10 := .exclMid b10 e10 rfl ok10
def b13 : PackedBox := ⟨⟨109951162700,110810156162⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e13 : MidExclWitness := ⟨⟨633593254275,633910013530⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok13 : middleExcludedW b13.view e13 = true := by decide +kernel
theorem c13 : Cover false b13 := .exclMid b13 e13 rfl ok13
def b15 : PackedBox := ⟨⟨109951162700,110810156162⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e15 : MidExclWitness := ⟨⟨633895990836,634207926924⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok15 : middleExcludedW b15.view e15 = true := by decide +kernel
theorem c15 : Cover false b15 := .exclMid b15 e15 rfl ok15
def b18 : PackedBox := ⟨⟨110810156162,111669149625⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e18 : MidExclWitness := ⟨⟨633574402363,633895990841⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok18 : middleExcludedW b18.view e18 = true := by decide +kernel
theorem c18 : Cover false b18 := .exclMid b18 e18 rfl ok18
def b20 : PackedBox := ⟨⟨110810156162,111669149625⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e20 : MidExclWitness := ⟨⟨633881858706,634198582889⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok20 : middleExcludedW b20.view e20 = true := by decide +kernel
theorem c20 : Cover false b20 := .exclMid b20 e20 rfl ok20
def b23 : PackedBox := ⟨⟨109951162700,111669149625⟩,⟨274877906750,412316860312⟩,⟨(-109951162800),0⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e23 : MidExclWitness := ⟨⟨633574402363,634207926924⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok23 : middleExcludedW b23.view e23 = true := by decide +kernel
theorem c23 : Cover false b23 := .exclMid b23 e23 rfl ok23
def b28 : PackedBox := ⟨⟨109951162700,110810156162⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e28 : MidExclWitness := ⟨⟨633593254275,633910013530⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok28 : middleExcludedW b28.view e28 = true := by decide +kernel
theorem c28 : Cover false b28 := .exclMid b28 e28 rfl ok28
def b35 : PackedBox := ⟨⟨110810156162,111669149625⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e35 : MidExclWitness := ⟨⟨633574402363,633895990841⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok35 : middleExcludedW b35.view e35 = true := by decide +kernel
theorem c35 : Cover false b35 := .exclMid b35 e35 rfl ok35
def b43 : PackedBox := ⟨⟨109951162700,110810156162⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e43 : MidExclWitness := ⟨⟨634198582885,634505700440⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok43 : middleExcludedW b43.view e43 = true := by decide +kernel
theorem c43 : Cover false b43 := .exclMid b43 e43 rfl ok43
def b46 : PackedBox := ⟨⟨110810156162,111669149625⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e46 : MidExclWitness := ⟨⟨634189165995,634501030632⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok46 : middleExcludedW b46.view e46 = true := by decide +kernel
theorem c46 : Cover false b46 := .exclMid b46 e46 rfl ok46
def b59 : PackedBox := ⟨⟨111669149625,113387136550⟩,⟨274877906750,412316860312⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e59 : MidExclWitness := ⟨⟨633536260098,634189166001⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok59 : middleExcludedW b59.view e59 = true := by decide +kernel
theorem c59 : Cover false b59 := .exclMid b59 e59 rfl ok59
def b62 : PackedBox := ⟨⟨111669149625,112528143087⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e62 : MidExclWitness := ⟨⟨633555404308,633881858712⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok62 : middleExcludedW b62.view e62 = true := by decide +kernel
theorem c62 : Cover false b62 := .exclMid b62 e62 rfl ok62
def b64 : PackedBox := ⟨⟨111669149625,112528143087⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e64 : MidExclWitness := ⟨⟨633867617130,634189166001⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok64 : middleExcludedW b64.view e64 = true := by decide +kernel
theorem c64 : Cover false b64 := .exclMid b64 e64 rfl ok64
def b67 : PackedBox := ⟨⟨112528143087,113387136550⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e67 : MidExclWitness := ⟨⟨633536260098,633867617136⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok67 : middleExcludedW b67.view e67 = true := by decide +kernel
theorem c67 : Cover false b67 := .exclMid b67 e67 rfl ok67
def b69 : PackedBox := ⟨⟨112528143087,113387136550⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e69 : MidExclWitness := ⟨⟨633853266100,634179676252⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok69 : middleExcludedW b69.view e69 = true := by decide +kernel
theorem c69 : Cover false b69 := .exclMid b69 e69 rfl ok69
def b72 : PackedBox := ⟨⟨111669149625,113387136550⟩,⟨274877906750,412316860312⟩,⟨(-109951162800),0⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e72 : MidExclWitness := ⟨⟨633536260098,634189166001⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok72 : middleExcludedW b72.view e72 = true := by decide +kernel
theorem c72 : Cover false b72 := .exclMid b72 e72 rfl ok72
def b77 : PackedBox := ⟨⟨111669149625,112528143087⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e77 : MidExclWitness := ⟨⟨633555404308,633881858712⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok77 : middleExcludedW b77.view e77 = true := by decide +kernel
theorem c77 : Cover false b77 := .exclMid b77 e77 rfl ok77
def b84 : PackedBox := ⟨⟨112528143087,113387136550⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e84 : MidExclWitness := ⟨⟨633536260098,633867617136⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok84 : middleExcludedW b84.view e84 = true := by decide +kernel
theorem c84 : Cover false b84 := .exclMid b84 e84 rfl ok84
def b92 : PackedBox := ⟨⟨111669149625,112528143087⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e92 : MidExclWitness := ⟨⟨634179676248,634496324450⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok92 : middleExcludedW b92.view e92 = true := by decide +kernel
theorem c92 : Cover false b92 := .exclMid b92 e92 rfl ok92
def b95 : PackedBox := ⟨⟨112528143087,113387136550⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e95 : MidExclWitness := ⟨⟨634170113637,634491581891⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok95 : middleExcludedW b95.view e95 = true := by decide +kernel
theorem c95 : Cover false b95 := .exclMid b95 e95 rfl ok95
def b209 : PackedBox := ⟨⟨113387136550,115105123475⟩,⟨274877906750,412316860312⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e209 : MidExclWitness := ⟨⟨633497533160,634170113643⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok209 : middleExcludedW b209.view e209 = true := by decide +kernel
theorem c209 : Cover false b209 := .exclMid b209 e209 rfl ok209
def b212 : PackedBox := ⟨⟨113387136550,114246130012⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e212 : MidExclWitness := ⟨⟨633516969720,633853266105⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok212 : middleExcludedW b212.view e212 = true := by decide +kernel
theorem c212 : Cover false b212 := .exclMid b212 e212 rfl ok212
def b214 : PackedBox := ⟨⟨113387136550,114246130012⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e214 : MidExclWitness := ⟨⟨633838805607,634170113643⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok214 : middleExcludedW b214.view e214 = true := by decide +kernel
theorem c214 : Cover false b214 := .exclMid b214 e214 rfl ok214
def b217 : PackedBox := ⟨⟨114246130012,115105123475⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e217 : MidExclWitness := ⟨⟨633497533160,633838805612⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok217 : middleExcludedW b217.view e217 = true := by decide +kernel
theorem c217 : Cover false b217 := .exclMid b217 e217 rfl ok217
def b219 : PackedBox := ⟨⟨114246130012,115105123475⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e219 : MidExclWitness := ⟨⟨633824235645,634160478167⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok219 : middleExcludedW b219.view e219 = true := by decide +kernel
theorem c219 : Cover false b219 := .exclMid b219 e219 rfl ok219
def b222 : PackedBox := ⟨⟨113387136550,115105123475⟩,⟨274877906750,412316860312⟩,⟨(-109951162800),0⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e222 : MidExclWitness := ⟨⟨633497533160,634170113643⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok222 : middleExcludedW b222.view e222 = true := by decide +kernel
theorem c222 : Cover false b222 := .exclMid b222 e222 rfl ok222
def b227 : PackedBox := ⟨⟨113387136550,114246130012⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e227 : MidExclWitness := ⟨⟨633516969720,633853266105⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok227 : middleExcludedW b227.view e227 = true := by decide +kernel
theorem c227 : Cover false b227 := .exclMid b227 e227 rfl ok227
def b234 : PackedBox := ⟨⟨114246130012,115105123475⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e234 : MidExclWitness := ⟨⟨633497533160,633838805612⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok234 : middleExcludedW b234.view e234 = true := by decide +kernel
theorem c234 : Cover false b234 := .exclMid b234 e234 rfl ok234
def b242 : PackedBox := ⟨⟨113387136550,114246130012⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e242 : MidExclWitness := ⟨⟨634160478163,634486802954⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok242 : middleExcludedW b242.view e242 = true := by decide +kernel
theorem c242 : Cover false b242 := .exclMid b242 e242 rfl ok242
def b245 : PackedBox := ⟨⟨114246130012,115105123475⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e245 : MidExclWitness := ⟨⟨634150769819,634481987639⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok245 : middleExcludedW b245.view e245 = true := by decide +kernel
theorem c245 : Cover false b245 := .exclMid b245 e245 rfl ok245
def b258 : PackedBox := ⟨⟨115105123475,116823110400⟩,⟨274877906750,412316860312⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e258 : MidExclWitness := ⟨⟨633458221440,634150769824⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok258 : middleExcludedW b258.view e258 = true := by decide +kernel
theorem c258 : Cover false b258 := .exclMid b258 e258 rfl ok258
def b261 : PackedBox := ⟨⟨115105123475,115964116937⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e261 : MidExclWitness := ⟨⟨633477950405,633824235650⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok261 : middleExcludedW b261.view e261 = true := by decide +kernel
theorem c261 : Cover false b261 := .exclMid b261 e261 rfl ok261
def b263 : PackedBox := ⟨⟨115105123475,115964116937⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e263 : MidExclWitness := ⟨⟨633809556206,634150769824⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok263 : middleExcludedW b263.view e263 = true := by decide +kernel
theorem c263 : Cover false b263 := .exclMid b263 e263 rfl ok263
def b266 : PackedBox := ⟨⟨115964116937,116823110400⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e266 : MidExclWitness := ⟨⟨633458221440,633809556211⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok266 : middleExcludedW b266.view e266 = true := by decide +kernel
theorem c266 : Cover false b266 := .exclMid b266 e266 rfl ok266
def b268 : PackedBox := ⟨⟨115964116937,116823110400⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e268 : MidExclWitness := ⟨⟨633794767282,634140988608⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok268 : middleExcludedW b268.view e268 = true := by decide +kernel
theorem c268 : Cover false b268 := .exclMid b268 e268 rfl ok268
def b271 : PackedBox := ⟨⟨115105123475,116823110400⟩,⟨274877906750,412316860312⟩,⟨(-109951162800),0⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e271 : MidExclWitness := ⟨⟨633458221440,634150769824⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok271 : middleExcludedW b271.view e271 = true := by decide +kernel
theorem c271 : Cover false b271 := .exclMid b271 e271 rfl ok271
def b276 : PackedBox := ⟨⟨115105123475,115964116937⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e276 : MidExclWitness := ⟨⟨633477950405,633824235650⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok276 : middleExcludedW b276.view e276 = true := by decide +kernel
theorem c276 : Cover false b276 := .exclMid b276 e276 rfl ok276
def b283 : PackedBox := ⟨⟨115964116937,116823110400⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e283 : MidExclWitness := ⟨⟨633458221440,633809556211⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok283 : middleExcludedW b283.view e283 = true := by decide +kernel
theorem c283 : Cover false b283 := .exclMid b283 e283 rfl ok283
def b291 : PackedBox := ⟨⟨115105123475,115964116937⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e291 : MidExclWitness := ⟨⟨634140988603,634477135947⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok291 : middleExcludedW b291.view e291 = true := by decide +kernel
theorem c291 : Cover false b291 := .exclMid b291 e291 rfl ok291
def b294 : PackedBox := ⟨⟨115964116937,116823110400⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e294 : MidExclWitness := ⟨⟨634131134511,634472247873⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok294 : middleExcludedW b294.view e294 = true := by decide +kernel
theorem c294 : Cover false b294 := .exclMid b294 e294 rfl ok294
def b403 : PackedBox := ⟨⟨116823110400,118541097325⟩,⟨274877906750,412316860312⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e403 : MidExclWitness := ⟨⟨633418324831,634131134517⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok403 : middleExcludedW b403.view e403 = true := by decide +kernel
theorem c403 : Cover false b403 := .exclMid b403 e403 rfl ok403
def b406 : PackedBox := ⟨⟨116823110400,117682103862⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e406 : MidExclWitness := ⟨⟨633438346254,633794767287⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok406 : middleExcludedW b406.view e406 = true := by decide +kernel
theorem c406 : Cover false b406 := .exclMid b406 e406 rfl ok406
def b408 : PackedBox := ⟨⟨116823110400,117682103862⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e408 : MidExclWitness := ⟨⟨633779868866,634131134517⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok408 : middleExcludedW b408.view e408 = true := by decide +kernel
theorem c408 : Cover false b408 := .exclMid b408 e408 rfl ok408
def b411 : PackedBox := ⟨⟨117682103862,118541097325⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e411 : MidExclWitness := ⟨⟨633418324831,633779868871⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok411 : middleExcludedW b411.view e411 = true := by decide +kernel
theorem c411 : Cover false b411 := .exclMid b411 e411 rfl ok411
def b413 : PackedBox := ⟨⟨117682103862,118541097325⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e413 : MidExclWitness := ⟨⟨633764860950,634121207547⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok413 : middleExcludedW b413.view e413 = true := by decide +kernel
theorem c413 : Cover false b413 := .exclMid b413 e413 rfl ok413
def b416 : PackedBox := ⟨⟨116823110400,118541097325⟩,⟨274877906750,412316860312⟩,⟨(-109951162800),0⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e416 : MidExclWitness := ⟨⟨633418324831,634131134517⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok416 : middleExcludedW b416.view e416 = true := by decide +kernel
theorem c416 : Cover false b416 := .exclMid b416 e416 rfl ok416
def b421 : PackedBox := ⟨⟨116823110400,117682103862⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e421 : MidExclWitness := ⟨⟨633438346254,633794767287⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok421 : middleExcludedW b421.view e421 = true := by decide +kernel
theorem c421 : Cover false b421 := .exclMid b421 e421 rfl ok421
def b428 : PackedBox := ⟨⟨117682103862,118541097325⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e428 : MidExclWitness := ⟨⟨633418324831,633779868871⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok428 : middleExcludedW b428.view e428 = true := by decide +kernel
theorem c428 : Cover false b428 := .exclMid b428 e428 rfl ok428
def b436 : PackedBox := ⟨⟨116823110400,117682103862⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e436 : MidExclWitness := ⟨⟨634121207541,634467323419⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok436 : middleExcludedW b436.view e436 = true := by decide +kernel
theorem c436 : Cover false b436 := .exclMid b436 e436 rfl ok436
def b439 : PackedBox := ⟨⟨117682103862,118541097325⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e439 : MidExclWitness := ⟨⟨634111207689,634462362583⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok439 : middleExcludedW b439.view e439 = true := by decide +kernel
theorem c439 : Cover false b439 := .exclMid b439 e439 rfl ok439
def b452 : PackedBox := ⟨⟨118541097325,120259084250⟩,⟨274877906750,412316860312⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e452 : MidExclWitness := ⟨⟨633377843221,634111207695⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok452 : middleExcludedW b452.view e452 = true := by decide +kernel
theorem c452 : Cover false b452 := .exclMid b452 e452 rfl ok452
def b455 : PackedBox := ⟨⟨118541097325,119400090787⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e455 : MidExclWitness := ⟨⟨633398157158,633764860955⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok455 : middleExcludedW b455.view e455 = true := by decide +kernel
theorem c455 : Cover false b455 := .exclMid b455 e455 rfl ok455
def b457 : PackedBox := ⟨⟨118541097325,119400090787⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e457 : MidExclWitness := ⟨⟨633749743526,634111207695⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok457 : middleExcludedW b457.view e457 = true := by decide +kernel
theorem c457 : Cover false b457 := .exclMid b457 e457 rfl ok457
def b460 : PackedBox := ⟨⟨119400090787,120259084250⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e460 : MidExclWitness := ⟨⟨633377843221,633749743531⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok460 : middleExcludedW b460.view e460 = true := by decide +kernel
theorem c460 : Cover false b460 := .exclMid b460 e460 rfl ok460
def b462 : PackedBox := ⟨⟨119400090787,120259084250⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e462 : MidExclWitness := ⟨⟨633734516587,634101134957⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok462 : middleExcludedW b462.view e462 = true := by decide +kernel
theorem c462 : Cover false b462 := .exclMid b462 e462 rfl ok462
def b465 : PackedBox := ⟨⟨118541097325,120259084250⟩,⟨274877906750,412316860312⟩,⟨(-109951162800),0⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e465 : MidExclWitness := ⟨⟨633377843221,634111207695⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok465 : middleExcludedW b465.view e465 = true := by decide +kernel
theorem c465 : Cover false b465 := .exclMid b465 e465 rfl ok465
def b470 : PackedBox := ⟨⟨118541097325,119400090787⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e470 : MidExclWitness := ⟨⟨633398157158,633764860955⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok470 : middleExcludedW b470.view e470 = true := by decide +kernel
theorem c470 : Cover false b470 := .exclMid b470 e470 rfl ok470
def b477 : PackedBox := ⟨⟨119400090787,120259084250⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e477 : MidExclWitness := ⟨⟨633377843221,633749743531⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok477 : middleExcludedW b477.view e477 = true := by decide +kernel
theorem c477 : Cover false b477 := .exclMid b477 e477 rfl ok477
def b485 : PackedBox := ⟨⟨118541097325,119400090787⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e485 : MidExclWitness := ⟨⟨634101134952,634457365366⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok485 : middleExcludedW b485.view e485 = true := by decide +kernel
theorem c485 : Cover false b485 := .exclMid b485 e485 rfl ok485
def b488 : PackedBox := ⟨⟨119400090787,120259084250⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e488 : MidExclWitness := ⟨⟨634090989325,634452331765⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok488 : middleExcludedW b488.view e488 = true := by decide +kernel
theorem c488 : Cover false b488 := .exclMid b488 e488 rfl ok488
def b590 : PackedBox := ⟨⟨120259084250,121977071175⟩,⟨274877906750,412316860312⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e590 : MidExclWitness := ⟨⟨633336776498,634090989330⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok590 : middleExcludedW b590.view e590 = true := by decide +kernel
theorem c590 : Cover false b590 := .exclMid b590 e590 rfl ok590
def b593 : PackedBox := ⟨⟨120259084250,121118077712⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e593 : MidExclWitness := ⟨⟨633357383005,633734516592⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok593 : middleExcludedW b593.view e593 = true := by decide +kernel
theorem c593 : Cover false b593 := .exclMid b593 e593 rfl ok593
def b595 : PackedBox := ⟨⟨120259084250,121118077712⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e595 : MidExclWitness := ⟨⟨633719180123,634090989330⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok595 : middleExcludedW b595.view e595 = true := by decide +kernel
theorem c595 : Cover false b595 := .exclMid b595 e595 rfl ok595
def b598 : PackedBox := ⟨⟨121118077712,121977071175⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e598 : MidExclWitness := ⟨⟨633336776498,633719180129⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok598 : middleExcludedW b598.view e598 = true := by decide +kernel
theorem c598 : Cover false b598 := .exclMid b598 e598 rfl ok598
end Sphere.Proofs.M721Work.TickForce.FastCover.Mid0
