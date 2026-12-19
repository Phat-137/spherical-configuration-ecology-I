import SphereWork.M721.FastCover

namespace Sphere.Proofs.M721Work.TickForce.FastCover.Mid5
open Sphere.Proofs.M721Work.TickForce HintedCover

def b8 : PackedBox := ⟨⟨247390116075,254262063806⟩,⟨274877906750,412316860312⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e8 : MidExclWitness := ⟨⟨628406018079,631783314412⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok8 : middleExcludedW b8.view e8 = true := by decide +kernel
theorem c8 : Cover false b8 := .exclMid b8 e8 rfl ok8
def b11 : PackedBox := ⟨⟨247390116075,250826089940⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e11 : MidExclWitness := ⟨⟨628578600710,630267877925⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok11 : middleExcludedW b11.view e11 = true := by decide +kernel
theorem c11 : Cover false b11 := .exclMid b11 e11 rfl ok11
def b13 : PackedBox := ⟨⟨247390116075,250826089940⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e13 : MidExclWitness := ⟨⟨630140548808,631783314412⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok13 : middleExcludedW b13.view e13 = true := by decide +kernel
theorem c13 : Cover false b13 := .exclMid b13 e13 rfl ok13
def b16 : PackedBox := ⟨⟨250826089940,254262063806⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e16 : MidExclWitness := ⟨⟨628406018079,630140548822⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok16 : middleExcludedW b16.view e16 = true := by decide +kernel
theorem c16 : Cover false b16 := .exclMid b16 e16 rfl ok16
def b18 : PackedBox := ⟨⟨250826089940,254262063806⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e18 : MidExclWitness := ⟨⟨630011437173,631698634836⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok18 : middleExcludedW b18.view e18 = true := by decide +kernel
theorem c18 : Cover false b18 := .exclMid b18 e18 rfl ok18
def b21 : PackedBox := ⟨⟨247390116075,254262063806⟩,⟨274877906750,412316860312⟩,⟨(-109951162800),0⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e21 : MidExclWitness := ⟨⟨628406018079,631783314412⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok21 : middleExcludedW b21.view e21 = true := by decide +kernel
theorem c21 : Cover false b21 := .exclMid b21 e21 rfl ok21
def b26 : PackedBox := ⟨⟨247390116075,250826089940⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e26 : MidExclWitness := ⟨⟨628578600710,630267877925⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok26 : middleExcludedW b26.view e26 = true := by decide +kernel
theorem c26 : Cover false b26 := .exclMid b26 e26 rfl ok26
def b33 : PackedBox := ⟨⟨250826089940,254262063806⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e33 : MidExclWitness := ⟨⟨628406018079,630140548822⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok33 : middleExcludedW b33.view e33 = true := by decide +kernel
theorem c33 : Cover false b33 := .exclMid b33 e33 rfl ok33
def b41 : PackedBox := ⟨⟨247390116075,250826089940⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e41 : MidExclWitness := ⟨⟨631698634821,633295124561⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok41 : middleExcludedW b41.view e41 = true := by decide +kernel
theorem c41 : Cover false b41 := .exclMid b41 e41 rfl ok41
def b44 : PackedBox := ⟨⟨250826089940,254262063806⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e44 : MidExclWitness := ⟨⟨631612775661,633252887270⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok44 : middleExcludedW b44.view e44 = true := by decide +kernel
theorem c44 : Cover false b44 := .exclMid b44 e44 rfl ok44
def b57 : PackedBox := ⟨⟨254262063806,261134011537⟩,⟨274877906750,412316860312⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e57 : MidExclWitness := ⟨⟨628053661478,631612775676⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok57 : middleExcludedW b57.view e57 = true := by decide +kernel
theorem c57 : Cover false b57 := .exclMid b57 e57 rfl ok57
def b60 : PackedBox := ⟨⟨254262063806,257698037671⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e60 : MidExclWitness := ⟨⟨628231039003,630011437187⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok60 : middleExcludedW b60.view e60 = true := by decide +kernel
theorem c60 : Cover false b60 := .exclMid b60 e60 rfl ok60
def b62 : PackedBox := ⟨⟨254262063806,257698037671⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e62 : MidExclWitness := ⟨⟨629880541908,631612775676⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok62 : middleExcludedW b62.view e62 = true := by decide +kernel
theorem c62 : Cover false b62 := .exclMid b62 e62 rfl ok62
def b65 : PackedBox := ⟨⟨257698037671,261134011537⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e65 : MidExclWitness := ⟨⟨628053661478,629880541923⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok65 : middleExcludedW b65.view e65 = true := by decide +kernel
theorem c65 : Cover false b65 := .exclMid b65 e65 rfl ok65
def b67 : PackedBox := ⟨⟨257698037671,261134011537⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e67 : MidExclWitness := ⟨⟨629747861904,631525736452⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok67 : middleExcludedW b67.view e67 = true := by decide +kernel
theorem c67 : Cover false b67 := .exclMid b67 e67 rfl ok67
def b70 : PackedBox := ⟨⟨254262063806,261134011537⟩,⟨274877906750,412316860312⟩,⟨(-109951162800),0⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e70 : MidExclWitness := ⟨⟨628053661478,631612775676⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok70 : middleExcludedW b70.view e70 = true := by decide +kernel
theorem c70 : Cover false b70 := .exclMid b70 e70 rfl ok70
def b75 : PackedBox := ⟨⟨254262063806,257698037671⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e75 : MidExclWitness := ⟨⟨628231039003,630011437187⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok75 : middleExcludedW b75.view e75 = true := by decide +kernel
theorem c75 : Cover false b75 := .exclMid b75 e75 rfl ok75
def b88 : PackedBox := ⟨⟨254262063806,257698037671⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e88 : MidExclWitness := ⟨⟨631525736437,633210064519⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok88 : middleExcludedW b88.view e88 = true := by decide +kernel
theorem c88 : Cover false b88 := .exclMid b88 e88 rfl ok88
def b91 : PackedBox := ⟨⟨257698037671,261134011537⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e91 : MidExclWitness := ⟨⟨631437516662,633166656189⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok91 : middleExcludedW b91.view e91 = true := by decide +kernel
theorem c91 : Cover false b91 := .exclMid b91 e91 rfl ok91
def b157 : PackedBox := ⟨⟨261134011537,268005959268⟩,⟨274877906750,412316860312⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e157 : MidExclWitness := ⟨⟨627691702923,631437516677⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok157 : middleExcludedW b157.view e157 = true := by decide +kernel
theorem c157 : Cover false b157 := .exclMid b157 e157 rfl ok157
def b159 : PackedBox := ⟨⟨261134011537,268005959268⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e159 : MidExclWitness := ⟨⟨627691702923,629747861919⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok159 : middleExcludedW b159.view e159 = true := by decide +kernel
theorem c159 : Cover false b159 := .exclMid b159 e159 rfl ok159
def b162 : PackedBox := ⟨⟨261134011537,264569985402⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e162 : MidExclWitness := ⟨⟨629613396030,631437516677⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok162 : middleExcludedW b162.view e162 = true := by decide +kernel
theorem c162 : Cover false b162 := .exclMid b162 e162 rfl ok162
def b165 : PackedBox := ⟨⟨264569985402,268005959268⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e165 : MidExclWitness := ⟨⟨629477143142,631348115854⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok165 : middleExcludedW b165.view e165 = true := by decide +kernel
theorem c165 : Cover false b165 := .exclMid b165 e165 rfl ok165
def b168 : PackedBox := ⟨⟨261134011537,268005959268⟩,⟨274877906750,412316860312⟩,⟨(-109951162800),0⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e168 : MidExclWitness := ⟨⟨627691702923,631437516677⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok168 : middleExcludedW b168.view e168 = true := by decide +kernel
theorem c168 : Cover false b168 := .exclMid b168 e168 rfl ok168
def b180 : PackedBox := ⟨⟨268005959268,274877907000⟩,⟨274877906750,412316860312⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e180 : MidExclWitness := ⟨⟨627320125791,631257533482⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok180 : middleExcludedW b180.view e180 = true := by decide +kernel
theorem c180 : Cover false b180 := .exclMid b180 e180 rfl ok180
def b182 : PackedBox := ⟨⟨268005959268,274877907000⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e182 : MidExclWitness := ⟨⟨627320125791,629477143158⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok182 : middleExcludedW b182.view e182 = true := by decide +kernel
theorem c182 : Cover false b182 := .exclMid b182 e182 rfl ok182
def b185 : PackedBox := ⟨⟨268005959268,271441933134⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e185 : MidExclWitness := ⟨⟨629339102080,631257533482⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok185 : middleExcludedW b185.view e185 = true := by decide +kernel
theorem c185 : Cover false b185 := .exclMid b185 e185 rfl ok185
def b188 : PackedBox := ⟨⟨271441933134,274877907000⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e188 : MidExclWitness := ⟨⟨629199271668,631165769053⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok188 : middleExcludedW b188.view e188 = true := by decide +kernel
theorem c188 : Cover false b188 := .exclMid b188 e188 rfl ok188
def b191 : PackedBox := ⟨⟨268005959268,274877907000⟩,⟨274877906750,412316860312⟩,⟨(-109951162800),0⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e191 : MidExclWitness := ⟨⟨627320125791,631257533482⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok191 : middleExcludedW b191.view e191 = true := by decide +kernel
theorem c191 : Cover false b191 := .exclMid b191 e191 rfl ok191
def b205 : PackedBox := ⟨⟨261134011537,268005959268⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e205 : MidExclWitness := ⟨⟨631257533466,633122662161⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok205 : middleExcludedW b205.view e205 = true := by decide +kernel
theorem c205 : Cover false b205 := .exclMid b205 e205 rfl ok205
def b222 : PackedBox := ⟨⟨268005959268,274877907000⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e222 : MidExclWitness := ⟨⟨631072822035,633032916520⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok222 : middleExcludedW b222.view e222 = true := by decide +kernel
theorem c222 : Cover false b222 := .exclMid b222 e222 rfl ok222
end Sphere.Proofs.M721Work.TickForce.FastCover.Mid5
