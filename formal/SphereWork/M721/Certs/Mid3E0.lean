import SphereWork.M721.FastCover

namespace Sphere.Proofs.M721Work.TickForce.FastCover.Mid3
open Sphere.Proofs.M721Work.TickForce HintedCover

def b8 : PackedBox := ⟨⟨192414534725,199286482443⟩,⟨274877906750,412316860312⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e8 : MidExclWitness := ⟨⟨630881039054,632978130458⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok8 : middleExcludedW b8.view e8 = true := by decide +kernel
theorem c8 : Cover false b8 := .exclMid b8 e8 rfl ok8
def b11 : PackedBox := ⟨⟨192414534725,195850508584⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e11 : MidExclWitness := ⟨⟨631015527134,632063552066⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok11 : middleExcludedW b11.view e11 = true := by decide +kernel
theorem c11 : Cover false b11 := .exclMid b11 e11 rfl ok11
def b13 : PackedBox := ⟨⟨192414534725,195850508584⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e13 : MidExclWitness := ⟨⟨631964607326,632978130458⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok13 : middleExcludedW b13.view e13 = true := by decide +kernel
theorem c13 : Cover false b13 := .exclMid b13 e13 rfl ok13
def b15 : PackedBox := ⟨⟨192414534725,195850508584⟩,⟨343597383531,412316860312⟩,⟨(-164926744200),(-109951162800)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e15 : MidExclWitness := ⟨⟨631964607326,632978130458⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok15 : middleExcludedW b15.view e15 = true := by decide +kernel
theorem c15 : Cover false b15 := .exclMid b15 e15 rfl ok15
def b18 : PackedBox := ⟨⟨195850508584,199286482443⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e18 : MidExclWitness := ⟨⟨630881039054,631964607336⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok18 : middleExcludedW b18.view e18 = true := by decide +kernel
theorem c18 : Cover false b18 := .exclMid b18 e18 rfl ok18
def b20 : PackedBox := ⟨⟨195850508584,199286482443⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e20 : MidExclWitness := ⟨⟨631863895454,632912264342⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok20 : middleExcludedW b20.view e20 = true := by decide +kernel
theorem c20 : Cover false b20 := .exclMid b20 e20 rfl ok20
def b22 : PackedBox := ⟨⟨195850508584,199286482443⟩,⟨343597383531,412316860312⟩,⟨(-164926744200),(-109951162800)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e22 : MidExclWitness := ⟨⟨631863895454,632912264342⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok22 : middleExcludedW b22.view e22 = true := by decide +kernel
theorem c22 : Cover false b22 := .exclMid b22 e22 rfl ok22
def b25 : PackedBox := ⟨⟨192414534725,199286482443⟩,⟨274877906750,412316860312⟩,⟨(-109951162800),0⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e25 : MidExclWitness := ⟨⟨630881039054,632978130458⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok25 : middleExcludedW b25.view e25 = true := by decide +kernel
theorem c25 : Cover false b25 := .exclMid b25 e25 rfl ok25
def b30 : PackedBox := ⟨⟨192414534725,195850508584⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e30 : MidExclWitness := ⟨⟨631015527134,632063552066⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok30 : middleExcludedW b30.view e30 = true := by decide +kernel
theorem c30 : Cover false b30 := .exclMid b30 e30 rfl ok30
def b37 : PackedBox := ⟨⟨195850508584,199286482443⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e37 : MidExclWitness := ⟨⟨630881039054,631964607336⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok37 : middleExcludedW b37.view e37 = true := by decide +kernel
theorem c37 : Cover false b37 := .exclMid b37 e37 rfl ok37
def b45 : PackedBox := ⟨⟨192414534725,195850508584⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e45 : MidExclWitness := ⟨⟨632912264332,633891389298⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok45 : middleExcludedW b45.view e45 = true := by decide +kernel
theorem c45 : Cover false b45 := .exclMid b45 e45 rfl ok45
def b47 : PackedBox := ⟨⟨192414534725,195850508584⟩,⟨481036337093,549755813875⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e47 : MidExclWitness := ⟨⟨633858504535,634803334280⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok47 : middleExcludedW b47.view e47 = true := by decide +kernel
theorem c47 : Cover false b47 := .exclMid b47 e47 rfl ok47
def b50 : PackedBox := ⟨⟨195850508584,199286482443⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e50 : MidExclWitness := ⟨⟨632845225406,633858504545⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok50 : middleExcludedW b50.view e50 = true := by decide +kernel
theorem c50 : Cover false b50 := .exclMid b50 e50 rfl ok50
def b52 : PackedBox := ⟨⟨195850508584,199286482443⟩,⟨481036337093,549755813875⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e52 : MidExclWitness := ⟨⟨633825036000,634803334281⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok52 : middleExcludedW b52.view e52 = true := by decide +kernel
theorem c52 : Cover false b52 := .exclMid b52 e52 rfl ok52
def b75 : PackedBox := ⟨⟨199286482443,206158430162⟩,⟨274877906750,412316860312⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e75 : MidExclWitness := ⟨⟨630604956297,632845225416⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok75 : middleExcludedW b75.view e75 = true := by decide +kernel
theorem c75 : Cover false b75 := .exclMid b75 e75 rfl ok75
def b78 : PackedBox := ⟨⟨199286482443,202722456302⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e78 : MidExclWitness := ⟨⟨630744182622,631863895464⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok78 : middleExcludedW b78.view e78 = true := by decide +kernel
theorem c78 : Cover false b78 := .exclMid b78 e78 rfl ok78
def b80 : PackedBox := ⟨⟨199286482443,202722456302⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e80 : MidExclWitness := ⟨⟨631761415595,632845225416⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok80 : middleExcludedW b80.view e80 = true := by decide +kernel
theorem c80 : Cover false b80 := .exclMid b80 e80 rfl ok80
def b82 : PackedBox := ⟨⟨199286482443,202722456302⟩,⟨343597383531,412316860312⟩,⟨(-164926744200),(-109951162800)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e82 : MidExclWitness := ⟨⟨631761415595,632845225416⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok82 : middleExcludedW b82.view e82 = true := by decide +kernel
theorem c82 : Cover false b82 := .exclMid b82 e82 rfl ok82
def b85 : PackedBox := ⟨⟨202722456302,206158430162⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e85 : MidExclWitness := ⟨⟨630604956297,631761415604⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok85 : middleExcludedW b85.view e85 = true := by decide +kernel
theorem c85 : Cover false b85 := .exclMid b85 e85 rfl ok85
def b87 : PackedBox := ⟨⟨202722456302,206158430162⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e87 : MidExclWitness := ⟨⟨631657166888,632777013306⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok87 : middleExcludedW b87.view e87 = true := by decide +kernel
theorem c87 : Cover false b87 := .exclMid b87 e87 rfl ok87
def b89 : PackedBox := ⟨⟨202722456302,206158430162⟩,⟨343597383531,412316860312⟩,⟨(-164926744200),(-109951162800)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e89 : MidExclWitness := ⟨⟨631657166888,632777013306⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok89 : middleExcludedW b89.view e89 = true := by decide +kernel
theorem c89 : Cover false b89 := .exclMid b89 e89 rfl ok89
def b92 : PackedBox := ⟨⟨199286482443,206158430162⟩,⟨274877906750,412316860312⟩,⟨(-109951162800),0⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e92 : MidExclWitness := ⟨⟨630604956297,632845225416⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok92 : middleExcludedW b92.view e92 = true := by decide +kernel
theorem c92 : Cover false b92 := .exclMid b92 e92 rfl ok92
def b97 : PackedBox := ⟨⟨199286482443,202722456302⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e97 : MidExclWitness := ⟨⟨630744182622,631863895464⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok97 : middleExcludedW b97.view e97 = true := by decide +kernel
theorem c97 : Cover false b97 := .exclMid b97 e97 rfl ok97
def b104 : PackedBox := ⟨⟨202722456302,206158430162⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e104 : MidExclWitness := ⟨⟨630604956297,631761415604⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok104 : middleExcludedW b104.view e104 = true := by decide +kernel
theorem c104 : Cover false b104 := .exclMid b104 e104 rfl ok104
def b112 : PackedBox := ⟨⟨199286482443,202722456302⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e112 : MidExclWitness := ⟨⟨632777013297,633825036009⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok112 : middleExcludedW b112.view e112 = true := by decide +kernel
theorem c112 : Cover false b112 := .exclMid b112 e112 rfl ok112
def b114 : PackedBox := ⟨⟨199286482443,202722456302⟩,⟨481036337093,549755813875⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e114 : MidExclWitness := ⟨⟨633790983588,634803334281⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok114 : middleExcludedW b114.view e114 = true := by decide +kernel
theorem c114 : Cover false b114 := .exclMid b114 e114 rfl ok114
def b117 : PackedBox := ⟨⟨202722456302,206158430162⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e117 : MidExclWitness := ⟨⟨632707627624,633790983599⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok117 : middleExcludedW b117.view e117 = true := by decide +kernel
theorem c117 : Cover false b117 := .exclMid b117 e117 rfl ok117
def b172 : PackedBox := ⟨⟨192414534725,195850508584⟩,⟨274877906750,343597383531⟩,⟨0,54975581400⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e172 : MidExclWitness := ⟨⟨631015527134,632063552066⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok172 : middleExcludedW b172.view e172 = true := by decide +kernel
theorem c172 : Cover false b172 := .exclMid b172 e172 rfl ok172
def b177 : PackedBox := ⟨⟨195850508584,199286482443⟩,⟨274877906750,343597383531⟩,⟨0,54975581400⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e177 : MidExclWitness := ⟨⟨630881039054,631964607336⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok177 : middleExcludedW b177.view e177 = true := by decide +kernel
theorem c177 : Cover false b177 := .exclMid b177 e177 rfl ok177
def b263 : PackedBox := ⟨⟨206158430162,213030377881⟩,⟨274877906750,412316860312⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e263 : MidExclWitness := ⟨⟨630319387659,632707627635⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok263 : middleExcludedW b263.view e263 = true := by decide +kernel
theorem c263 : Cover false b263 := .exclMid b263 e263 rfl ok263
def b266 : PackedBox := ⟨⟨206158430162,209594404021⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e266 : MidExclWitness := ⟨⟨630463358509,631657166897⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok266 : middleExcludedW b266.view e266 = true := by decide +kernel
theorem c266 : Cover false b266 := .exclMid b266 e266 rfl ok266
def b268 : PackedBox := ⟨⟨206158430162,209594404021⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e268 : MidExclWitness := ⟨⟨631551148456,632707627635⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok268 : middleExcludedW b268.view e268 = true := by decide +kernel
theorem c268 : Cover false b268 := .exclMid b268 e268 rfl ok268
def b271 : PackedBox := ⟨⟨209594404021,213030377881⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e271 : MidExclWitness := ⟨⟨630319387659,631551148468⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok271 : middleExcludedW b271.view e271 = true := by decide +kernel
theorem c271 : Cover false b271 := .exclMid b271 e271 rfl ok271
def b273 : PackedBox := ⟨⟨209594404021,213030377881⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e273 : MidExclWitness := ⟨⟨631443359411,632637068014⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok273 : middleExcludedW b273.view e273 = true := by decide +kernel
theorem c273 : Cover false b273 := .exclMid b273 e273 rfl ok273
def b276 : PackedBox := ⟨⟨206158430162,213030377881⟩,⟨274877906750,412316860312⟩,⟨(-109951162800),0⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e276 : MidExclWitness := ⟨⟨630319387659,632707627635⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok276 : middleExcludedW b276.view e276 = true := by decide +kernel
theorem c276 : Cover false b276 := .exclMid b276 e276 rfl ok276
def b281 : PackedBox := ⟨⟨206158430162,209594404021⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e281 : MidExclWitness := ⟨⟨630463358509,631657166897⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok281 : middleExcludedW b281.view e281 = true := by decide +kernel
theorem c281 : Cover false b281 := .exclMid b281 e281 rfl ok281
def b288 : PackedBox := ⟨⟨209594404021,213030377881⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e288 : MidExclWitness := ⟨⟨630319387659,631551148468⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok288 : middleExcludedW b288.view e288 = true := by decide +kernel
theorem c288 : Cover false b288 := .exclMid b288 e288 rfl ok288
def b296 : PackedBox := ⟨⟨206158430162,209594404021⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e296 : MidExclWitness := ⟨⟨632637068003,633756347219⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok296 : middleExcludedW b296.view e296 = true := by decide +kernel
theorem c296 : Cover false b296 := .exclMid b296 e296 rfl ok296
def b299 : PackedBox := ⟨⟨209594404021,213030377881⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e299 : MidExclWitness := ⟨⟨632565334041,633721126774⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok299 : middleExcludedW b299.view e299 = true := by decide +kernel
theorem c299 : Cover false b299 := .exclMid b299 e299 rfl ok299
def b312 : PackedBox := ⟨⟨213030377881,219902325600⟩,⟨274877906750,412316860312⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e312 : MidExclWitness := ⟨⟨630024320242,632565334052⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok312 : middleExcludedW b312.view e312 = true := by decide +kernel
theorem c312 : Cover false b312 := .exclMid b312 e312 rfl ok312
def b315 : PackedBox := ⟨⟨213030377881,216466351740⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e315 : MidExclWitness := ⟨⟨630173042122,631443359423⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok315 : middleExcludedW b315.view e315 = true := by decide +kernel
theorem c315 : Cover false b315 := .exclMid b315 e315 rfl ok315
def b317 : PackedBox := ⟨⟨213030377881,216466351740⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e317 : MidExclWitness := ⟨⟨631333798844,632565334052⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok317 : middleExcludedW b317.view e317 = true := by decide +kernel
theorem c317 : Cover false b317 := .exclMid b317 e317 rfl ok317
def b320 : PackedBox := ⟨⟨216466351740,219902325600⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e320 : MidExclWitness := ⟨⟨630024320242,631333798855⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok320 : middleExcludedW b320.view e320 = true := by decide +kernel
theorem c320 : Cover false b320 := .exclMid b320 e320 rfl ok320
def b322 : PackedBox := ⟨⟨216466351740,219902325600⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e322 : MidExclWitness := ⟨⟨631222465833,632492425348⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok322 : middleExcludedW b322.view e322 = true := by decide +kernel
theorem c322 : Cover false b322 := .exclMid b322 e322 rfl ok322
def b325 : PackedBox := ⟨⟨213030377881,219902325600⟩,⟨274877906750,412316860312⟩,⟨(-109951162800),0⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e325 : MidExclWitness := ⟨⟨630024320242,632565334052⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok325 : middleExcludedW b325.view e325 = true := by decide +kernel
theorem c325 : Cover false b325 := .exclMid b325 e325 rfl ok325
def b330 : PackedBox := ⟨⟨213030377881,216466351740⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e330 : MidExclWitness := ⟨⟨630173042122,631443359423⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok330 : middleExcludedW b330.view e330 = true := by decide +kernel
theorem c330 : Cover false b330 := .exclMid b330 e330 rfl ok330
def b337 : PackedBox := ⟨⟨216466351740,219902325600⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e337 : MidExclWitness := ⟨⟨630024320242,631333798855⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok337 : middleExcludedW b337.view e337 = true := by decide +kernel
theorem c337 : Cover false b337 := .exclMid b337 e337 rfl ok337
def b345 : PackedBox := ⟨⟨213030377881,216466351740⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e345 : MidExclWitness := ⟨⟨632492425338,633685322167⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok345 : middleExcludedW b345.view e345 = true := by decide +kernel
theorem c345 : Cover false b345 := .exclMid b345 e345 rfl ok345
def b348 : PackedBox := ⟨⟨216466351740,219902325600⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e348 : MidExclWitness := ⟨⟨632418341487,633648933298⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok348 : middleExcludedW b348.view e348 = true := by decide +kernel
theorem c348 : Cover false b348 := .exclMid b348 e348 rfl ok348
end Sphere.Proofs.M721Work.TickForce.FastCover.Mid3
