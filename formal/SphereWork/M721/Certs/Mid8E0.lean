import SphereWork.M721.FastCover

namespace Sphere.Proofs.M721Work.TickForce.FastCover.Mid8
open Sphere.Proofs.M721Work.TickForce HintedCover

def b7 : PackedBox := ⟨⟨329853488100,343597383600⟩,⟨274877906750,412316860312⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e7 : MidExclWitness := ⟨⟨623071326523,629424392199⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok7 : middleExcludedW b7.view e7 = true := by decide +kernel
theorem c7 : Cover false b7 := .exclMid b7 e7 rfl ok7
def b10 : PackedBox := ⟨⟨329853488100,336725435850⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e10 : MidExclWitness := ⟨⟨623540111616,626717609159⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok10 : middleExcludedW b10.view e10 = true := by decide +kernel
theorem c10 : Cover false b10 := .exclMid b10 e10 rfl ok10
def b13 : PackedBox := ⟨⟨329853488100,336725435850⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e13 : MidExclWitness := ⟨⟨626374904825,629424392199⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok13 : middleExcludedW b13.view e13 = true := by decide +kernel
theorem c13 : Cover false b13 := .exclMid b13 e13 rfl ok13
def b17 : PackedBox := ⟨⟨336725435850,343597383600⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e17 : MidExclWitness := ⟨⟨623071326523,626374904849⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok17 : middleExcludedW b17.view e17 = true := by decide +kernel
theorem c17 : Cover false b17 := .exclMid b17 e17 rfl ok17
def b20 : PackedBox := ⟨⟨336725435850,343597383600⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e20 : MidExclWitness := ⟨⟨626024940997,629196926267⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok20 : middleExcludedW b20.view e20 = true := by decide +kernel
theorem c20 : Cover false b20 := .exclMid b20 e20 rfl ok20
def b24 : PackedBox := ⟨⟨329853488100,343597383600⟩,⟨274877906750,412316860312⟩,⟨(-109951162800),0⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e24 : MidExclWitness := ⟨⟨623071326523,629424392199⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok24 : middleExcludedW b24.view e24 = true := by decide +kernel
theorem c24 : Cover false b24 := .exclMid b24 e24 rfl ok24
def b29 : PackedBox := ⟨⟨329853488100,336725435850⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e29 : MidExclWitness := ⟨⟨623540111616,626717609159⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok29 : middleExcludedW b29.view e29 = true := by decide +kernel
theorem c29 : Cover false b29 := .exclMid b29 e29 rfl ok29
def b36 : PackedBox := ⟨⟨336725435850,343597383600⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e36 : MidExclWitness := ⟨⟨623071326523,626374904849⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok36 : middleExcludedW b36.view e36 = true := by decide +kernel
theorem c36 : Cover false b36 := .exclMid b36 e36 rfl ok36
def b44 : PackedBox := ⟨⟨329853488100,336725435850⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e44 : MidExclWitness := ⟨⟨629196926245,632119584700⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok44 : middleExcludedW b44.view e44 = true := by decide +kernel
theorem c44 : Cover false b44 := .exclMid b44 e44 rfl ok44
def b47 : PackedBox := ⟨⟨336725435850,343597383600⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e47 : MidExclWitness := ⟨⟨628964685468,632006346982⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok47 : middleExcludedW b47.view e47 = true := by decide +kernel
theorem c47 : Cover false b47 := .exclMid b47 e47 rfl ok47
def b60 : PackedBox := ⟨⟨343597383600,357341279100⟩,⟨274877906750,412316860312⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e60 : MidExclWitness := ⟨⟨622104231192,628964685492⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok60 : middleExcludedW b60.view e60 = true := by decide +kernel
theorem c60 : Cover false b60 := .exclMid b60 e60 rfl ok60
def b63 : PackedBox := ⟨⟨343597383600,350469331350⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e63 : MidExclWitness := ⟨⟨622592707281,626024941021⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok63 : middleExcludedW b63.view e63 = true := by decide +kernel
theorem c63 : Cover false b63 := .exclMid b63 e63 rfl ok63
def b66 : PackedBox := ⟨⟨343597383600,350469331350⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e66 : MidExclWitness := ⟨⟨625667705471,628964685492⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok66 : middleExcludedW b66.view e66 = true := by decide +kernel
theorem c66 : Cover false b66 := .exclMid b66 e66 rfl ok66
def b70 : PackedBox := ⟨⟨350469331350,357341279100⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e70 : MidExclWitness := ⟨⟨622104231192,625667705495⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok70 : middleExcludedW b70.view e70 = true := by decide +kernel
theorem c70 : Cover false b70 := .exclMid b70 e70 rfl ok70
def b73 : PackedBox := ⟨⟨350469331350,357341279100⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e73 : MidExclWitness := ⟨⟨625303185782,628727664581⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok73 : middleExcludedW b73.view e73 = true := by decide +kernel
theorem c73 : Cover false b73 := .exclMid b73 e73 rfl ok73
def b77 : PackedBox := ⟨⟨343597383600,357341279100⟩,⟨274877906750,412316860312⟩,⟨(-109951162800),0⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e77 : MidExclWitness := ⟨⟨622104231192,628964685492⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok77 : middleExcludedW b77.view e77 = true := by decide +kernel
theorem c77 : Cover false b77 := .exclMid b77 e77 rfl ok77
def b82 : PackedBox := ⟨⟨343597383600,350469331350⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e82 : MidExclWitness := ⟨⟨622592707281,626024941021⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok82 : middleExcludedW b82.view e82 = true := by decide +kernel
theorem c82 : Cover false b82 := .exclMid b82 e82 rfl ok82
def b89 : PackedBox := ⟨⟨350469331350,357341279100⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e89 : MidExclWitness := ⟨⟨622104231192,625667705495⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok89 : middleExcludedW b89.view e89 = true := by decide +kernel
theorem c89 : Cover false b89 := .exclMid b89 e89 rfl ok89
def b97 : PackedBox := ⟨⟨343597383600,350469331350⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e97 : MidExclWitness := ⟨⟨628727664556,631890753542⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok97 : middleExcludedW b97.view e97 = true := by decide +kernel
theorem c97 : Cover false b97 := .exclMid b97 e97 rfl ok97
def b100 : PackedBox := ⟨⟨350469331350,357341279100⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e100 : MidExclWitness := ⟨⟨628485858100,631772803085⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok100 : middleExcludedW b100.view e100 = true := by decide +kernel
theorem c100 : Cover false b100 := .exclMid b100 e100 rfl ok100
def b153 : PackedBox := ⟨⟨329853488100,336725435850⟩,⟨274877906750,343597383531⟩,⟨0,54975581400⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e153 : MidExclWitness := ⟨⟨623540111616,626717609159⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok153 : middleExcludedW b153.view e153 = true := by decide +kernel
theorem c153 : Cover false b153 := .exclMid b153 e153 rfl ok153
def b158 : PackedBox := ⟨⟨336725435850,343597383600⟩,⟨274877906750,343597383531⟩,⟨0,54975581400⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e158 : MidExclWitness := ⟨⟨623071326523,626374904849⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok158 : middleExcludedW b158.view e158 = true := by decide +kernel
theorem c158 : Cover false b158 := .exclMid b158 e158 rfl ok158
def b180 : PackedBox := ⟨⟨343597383600,350469331350⟩,⟨274877906750,343597383531⟩,⟨0,54975581400⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e180 : MidExclWitness := ⟨⟨622592707281,626024941021⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok180 : middleExcludedW b180.view e180 = true := by decide +kernel
theorem c180 : Cover false b180 := .exclMid b180 e180 rfl ok180
def b185 : PackedBox := ⟨⟨350469331350,357341279100⟩,⟨274877906750,343597383531⟩,⟨0,54975581400⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e185 : MidExclWitness := ⟨⟨622104231192,625667705495⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok185 : middleExcludedW b185.view e185 = true := by decide +kernel
theorem c185 : Cover false b185 := .exclMid b185 e185 rfl ok185
end Sphere.Proofs.M721Work.TickForce.FastCover.Mid8
