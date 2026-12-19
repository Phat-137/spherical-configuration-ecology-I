import SphereWork.M721.FastCover

namespace Sphere.Proofs.M721Work.TickForce.FastCover.Mid6
open Sphere.Proofs.M721Work.TickForce HintedCover

def b7 : PackedBox := ⟨⟨274877906750,288621802225⟩,⟨274877906750,412316860312⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e7 : MidExclWitness := ⟨⟨626548046922,631072822058⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok7 : middleExcludedW b7.view e7 = true := by decide +kernel
theorem c7 : Cover false b7 := .exclMid b7 e7 rfl ok7
def b10 : PackedBox := ⟨⟨274877906750,281749854487⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e10 : MidExclWitness := ⟨⟨626938912997,629199271694⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok10 : middleExcludedW b10.view e10 = true := by decide +kernel
theorem c10 : Cover false b10 := .exclMid b10 e10 rfl ok10
def b12 : PackedBox := ⟨⟨274877906750,281749854487⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e12 : MidExclWitness := ⟨⟨628914238010,631072822058⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok12 : middleExcludedW b12.view e12 = true := by decide +kernel
theorem c12 : Cover false b12 := .exclMid b12 e12 rfl ok12
def b14 : PackedBox := ⟨⟨274877906750,281749854487⟩,⟨343597383531,412316860312⟩,⟨(-164926744200),(-109951162800)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e14 : MidExclWitness := ⟨⟨628914238010,631072822058⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok14 : middleExcludedW b14.view e14 = true := by decide +kernel
theorem c14 : Cover false b14 := .exclMid b14 e14 rfl ok14
def b17 : PackedBox := ⟨⟨281749854487,288621802225⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e17 : MidExclWitness := ⟨⟨626548046922,628914238027⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok17 : middleExcludedW b17.view e17 = true := by decide +kernel
theorem c17 : Cover false b17 := .exclMid b17 e17 rfl ok17
def b19 : PackedBox := ⟨⟨281749854487,288621802225⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e19 : MidExclWitness := ⟨⟨628622032406,630883378237⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok19 : middleExcludedW b19.view e19 = true := by decide +kernel
theorem c19 : Cover false b19 := .exclMid b19 e19 rfl ok19
def b21 : PackedBox := ⟨⟨281749854487,288621802225⟩,⟨343597383531,412316860312⟩,⟨(-164926744200),(-109951162800)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e21 : MidExclWitness := ⟨⟨628622032406,630883378237⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok21 : middleExcludedW b21.view e21 = true := by decide +kernel
theorem c21 : Cover false b21 := .exclMid b21 e21 rfl ok21
def b24 : PackedBox := ⟨⟨274877906750,288621802225⟩,⟨274877906750,412316860312⟩,⟨(-109951162800),0⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e24 : MidExclWitness := ⟨⟨626548046922,631072822058⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok24 : middleExcludedW b24.view e24 = true := by decide +kernel
theorem c24 : Cover false b24 := .exclMid b24 e24 rfl ok24
def b29 : PackedBox := ⟨⟨274877906750,281749854487⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e29 : MidExclWitness := ⟨⟨626938912997,629199271694⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok29 : middleExcludedW b29.view e29 = true := by decide +kernel
theorem c29 : Cover false b29 := .exclMid b29 e29 rfl ok29
def b32 : PackedBox := ⟨⟨274877906750,281749854487⟩,⟨274877906750,343597383531⟩,⟨(-54975581400),0⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e32 : MidExclWitness := ⟨⟨626938912997,629199271694⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok32 : middleExcludedW b32.view e32 = true := by decide +kernel
theorem c32 : Cover false b32 := .exclMid b32 e32 rfl ok32
def b38 : PackedBox := ⟨⟨281749854487,288621802225⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e38 : MidExclWitness := ⟨⟨626548046922,628914238027⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok38 : middleExcludedW b38.view e38 = true := by decide +kernel
theorem c38 : Cover false b38 := .exclMid b38 e38 rfl ok38
def b46 : PackedBox := ⟨⟨274877906750,281749854487⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e46 : MidExclWitness := ⟨⟨630883378220,632940826602⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok46 : middleExcludedW b46.view e46 = true := by decide +kernel
theorem c46 : Cover false b46 := .exclMid b46 e46 rfl ok46
def b48 : PackedBox := ⟨⟨274877906750,281749854487⟩,⟨481036337093,549755813875⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e48 : MidExclWitness := ⟨⟨632846391359,634803334286⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok48 : middleExcludedW b48.view e48 = true := by decide +kernel
theorem c48 : Cover false b48 := .exclMid b48 e48 rfl ok48
def b51 : PackedBox := ⟨⟨281749854487,288621802225⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e51 : MidExclWitness := ⟨⟨630689197743,632846391376⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok51 : middleExcludedW b51.view e51 = true := by decide +kernel
theorem c51 : Cover false b51 := .exclMid b51 e51 rfl ok51
def b53 : PackedBox := ⟨⟨281749854487,288621802225⟩,⟨481036337093,549755813875⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e53 : MidExclWitness := ⟨⟨632749609778,634803334286⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok53 : middleExcludedW b53.view e53 = true := by decide +kernel
theorem c53 : Cover false b53 := .exclMid b53 e53 rfl ok53
def b74 : PackedBox := ⟨⟨288621802225,302365697700⟩,⟨274877906750,412316860312⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e74 : MidExclWitness := ⟨⟨625737282170,630689197761⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok74 : middleExcludedW b74.view e74 = true := by decide +kernel
theorem c74 : Cover false b74 := .exclMid b74 e74 rfl ok74
def b77 : PackedBox := ⟨⟨288621802225,295493749962⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e77 : MidExclWitness := ⟨⟨626147509504,628622032423⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok77 : middleExcludedW b77.view e77 = true := by decide +kernel
theorem c77 : Cover false b77 := .exclMid b77 e77 rfl ok77
def b79 : PackedBox := ⟨⟨288621802225,295493749962⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e79 : MidExclWitness := ⟨⟨628322644859,630689197761⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok79 : middleExcludedW b79.view e79 = true := by decide +kernel
theorem c79 : Cover false b79 := .exclMid b79 e79 rfl ok79
def b81 : PackedBox := ⟨⟨288621802225,295493749962⟩,⟨343597383531,412316860312⟩,⟨(-164926744200),(-109951162800)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e81 : MidExclWitness := ⟨⟨628322644859,630689197761⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok81 : middleExcludedW b81.view e81 = true := by decide +kernel
theorem c81 : Cover false b81 := .exclMid b81 e81 rfl ok81
def b84 : PackedBox := ⟨⟨295493749962,302365697700⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e84 : MidExclWitness := ⟨⟨625737282170,628322644878⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok84 : middleExcludedW b84.view e84 = true := by decide +kernel
theorem c84 : Cover false b84 := .exclMid b84 e84 rfl ok84
def b86 : PackedBox := ⟨⟨295493749962,302365697700⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e86 : MidExclWitness := ⟨⟨628016065099,630490276254⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok86 : middleExcludedW b86.view e86 = true := by decide +kernel
theorem c86 : Cover false b86 := .exclMid b86 e86 rfl ok86
def b88 : PackedBox := ⟨⟨295493749962,302365697700⟩,⟨343597383531,412316860312⟩,⟨(-164926744200),(-109951162800)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e88 : MidExclWitness := ⟨⟨628016065099,630490276254⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok88 : middleExcludedW b88.view e88 = true := by decide +kernel
theorem c88 : Cover false b88 := .exclMid b88 e88 rfl ok88
def b91 : PackedBox := ⟨⟨288621802225,302365697700⟩,⟨274877906750,412316860312⟩,⟨(-109951162800),0⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e91 : MidExclWitness := ⟨⟨625737282170,630689197761⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok91 : middleExcludedW b91.view e91 = true := by decide +kernel
theorem c91 : Cover false b91 := .exclMid b91 e91 rfl ok91
def b96 : PackedBox := ⟨⟨288621802225,295493749962⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e96 : MidExclWitness := ⟨⟨626147509504,628622032423⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok96 : middleExcludedW b96.view e96 = true := by decide +kernel
theorem c96 : Cover false b96 := .exclMid b96 e96 rfl ok96
def b103 : PackedBox := ⟨⟨295493749962,302365697700⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e103 : MidExclWitness := ⟨⟨625737282170,628322644878⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok103 : middleExcludedW b103.view e103 = true := by decide +kernel
theorem c103 : Cover false b103 := .exclMid b103 e103 rfl ok103
def b111 : PackedBox := ⟨⟨288621802225,295493749962⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e111 : MidExclWitness := ⟨⟨630490276236,632749609796⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok111 : middleExcludedW b111.view e111 = true := by decide +kernel
theorem c111 : Cover false b111 := .exclMid b111 e111 rfl ok111
def b113 : PackedBox := ⟨⟨288621802225,295493749962⟩,⟨481036337093,549755813875⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e113 : MidExclWitness := ⟨⟨632650480766,634803334287⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok113 : middleExcludedW b113.view e113 = true := by decide +kernel
theorem c113 : Cover false b113 := .exclMid b113 e113 rfl ok113
def b116 : PackedBox := ⟨⟨295493749962,302365697700⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e116 : MidExclWitness := ⟨⟨630286609209,632650480784⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok116 : middleExcludedW b116.view e116 = true := by decide +kernel
theorem c116 : Cover false b116 := .exclMid b116 e116 rfl ok116
def b173 : PackedBox := ⟨⟨274877906750,281749854487⟩,⟨274877906750,343597383531⟩,⟨0,54975581400⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e173 : MidExclWitness := ⟨⟨626938912997,629199271694⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok173 : middleExcludedW b173.view e173 = true := by decide +kernel
theorem c173 : Cover false b173 := .exclMid b173 e173 rfl ok173
def b178 : PackedBox := ⟨⟨281749854487,288621802225⟩,⟨274877906750,343597383531⟩,⟨0,54975581400⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e178 : MidExclWitness := ⟨⟨626548046922,628914238027⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok178 : middleExcludedW b178.view e178 = true := by decide +kernel
theorem c178 : Cover false b178 := .exclMid b178 e178 rfl ok178
def b200 : PackedBox := ⟨⟨288621802225,295493749962⟩,⟨274877906750,343597383531⟩,⟨0,54975581400⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e200 : MidExclWitness := ⟨⟨626147509504,628622032423⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok200 : middleExcludedW b200.view e200 = true := by decide +kernel
theorem c200 : Cover false b200 := .exclMid b200 e200 rfl ok200
def b205 : PackedBox := ⟨⟨295493749962,302365697700⟩,⟨274877906750,343597383531⟩,⟨0,54975581400⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e205 : MidExclWitness := ⟨⟨625737282170,628322644878⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok205 : middleExcludedW b205.view e205 = true := by decide +kernel
theorem c205 : Cover false b205 := .exclMid b205 e205 rfl ok205
end Sphere.Proofs.M721Work.TickForce.FastCover.Mid6
