import SphereWork.M721.FastCover

namespace Sphere.Proofs.M721Work.TickForce.FastCover.Mid7
open Sphere.Proofs.M721Work.TickForce HintedCover

def b7 : PackedBox := ⟨⟨302365697425,316109592912⟩,⟨274877906750,412316860312⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e7 : MidExclWitness := ⟨⟨624887680986,630286609236⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok7 : middleExcludedW b7.view e7 = true := by decide +kernel
theorem c7 : Cover false b7 := .exclMid b7 e7 rfl ok7
def b10 : PackedBox := ⟨⟨302365697425,309237645168⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e10 : MidExclWitness := ⟨⟨625317345866,628016065131⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok10 : middleExcludedW b10.view e10 = true := by decide +kernel
theorem c10 : Cover false b10 := .exclMid b10 e10 rfl ok10
def b12 : PackedBox := ⟨⟨302365697425,309237645168⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e12 : MidExclWitness := ⟨⟨627702282600,630286609236⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok12 : middleExcludedW b12.view e12 = true := by decide +kernel
theorem c12 : Cover false b12 := .exclMid b12 e12 rfl ok12
def b15 : PackedBox := ⟨⟨309237645168,316109592912⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e15 : MidExclWitness := ⟨⟨624887680986,627702282620⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok15 : middleExcludedW b15.view e15 = true := by decide +kernel
theorem c15 : Cover false b15 := .exclMid b15 e15 rfl ok15
def b17 : PackedBox := ⟨⟨309237645168,316109592912⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e17 : MidExclWitness := ⟨⟨627381286528,630078192088⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok17 : middleExcludedW b17.view e17 = true := by decide +kernel
theorem c17 : Cover false b17 := .exclMid b17 e17 rfl ok17
def b20 : PackedBox := ⟨⟨302365697425,316109592912⟩,⟨274877906750,412316860312⟩,⟨(-109951162800),0⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e20 : MidExclWitness := ⟨⟨624887680986,630286609236⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok20 : middleExcludedW b20.view e20 = true := by decide +kernel
theorem c20 : Cover false b20 := .exclMid b20 e20 rfl ok20
def b25 : PackedBox := ⟨⟨302365697425,309237645168⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e25 : MidExclWitness := ⟨⟨625317345866,628016065131⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok25 : middleExcludedW b25.view e25 = true := by decide +kernel
theorem c25 : Cover false b25 := .exclMid b25 e25 rfl ok25
def b32 : PackedBox := ⟨⟨309237645168,316109592912⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e32 : MidExclWitness := ⟨⟨624887680986,627702282620⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok32 : middleExcludedW b32.view e32 = true := by decide +kernel
theorem c32 : Cover false b32 := .exclMid b32 e32 rfl ok32
def b40 : PackedBox := ⟨⟨302365697425,309237645168⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e40 : MidExclWitness := ⟨⟨630078192068,632549003242⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok40 : middleExcludedW b40.view e40 = true := by decide +kernel
theorem c40 : Cover false b40 := .exclMid b40 e40 rfl ok40
def b43 : PackedBox := ⟨⟨309237645168,316109592912⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e43 : MidExclWitness := ⟨⟨629865020082,632445176030⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok43 : middleExcludedW b43.view e43 = true := by decide +kernel
theorem c43 : Cover false b43 := .exclMid b43 e43 rfl ok43
def b58 : PackedBox := ⟨⟨316109592912,329853488400⟩,⟨274877906750,412316860312⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e58 : MidExclWitness := ⟨⟨623999084704,629865020103⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok58 : middleExcludedW b58.view e58 = true := by decide +kernel
theorem c58 : Cover false b58 := .exclMid b58 e58 rfl ok58
def b61 : PackedBox := ⟨⟨316109592912,322981540656⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e61 : MidExclWitness := ⟨⟨624448267463,627381286549⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok61 : middleExcludedW b61.view e61 = true := by decide +kernel
theorem c61 : Cover false b61 := .exclMid b61 e61 rfl ok61
def b64 : PackedBox := ⟨⟨316109592912,322981540656⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e64 : MidExclWitness := ⟨⟨627053065819,629865020103⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok64 : middleExcludedW b64.view e64 = true := by decide +kernel
theorem c64 : Cover false b64 := .exclMid b64 e64 rfl ok64
def b68 : PackedBox := ⟨⟨322981540656,329853488400⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e68 : MidExclWitness := ⟨⟨623999084704,627053065840⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok68 : middleExcludedW b68.view e68 = true := by decide +kernel
theorem c68 : Cover false b68 := .exclMid b68 e68 rfl ok68
def b71 : PackedBox := ⟨⟨322981540656,329853488400⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e71 : MidExclWitness := ⟨⟨626717609122,629647088451⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok71 : middleExcludedW b71.view e71 = true := by decide +kernel
theorem c71 : Cover false b71 := .exclMid b71 e71 rfl ok71
def b75 : PackedBox := ⟨⟨316109592912,329853488400⟩,⟨274877906750,412316860312⟩,⟨(-109951162800),0⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e75 : MidExclWitness := ⟨⟨623999084704,629865020103⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok75 : middleExcludedW b75.view e75 = true := by decide +kernel
theorem c75 : Cover false b75 := .exclMid b75 e75 rfl ok75
def b80 : PackedBox := ⟨⟨316109592912,322981540656⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e80 : MidExclWitness := ⟨⟨624448267463,627381286549⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok80 : middleExcludedW b80.view e80 = true := by decide +kernel
theorem c80 : Cover false b80 := .exclMid b80 e80 rfl ok80
def b87 : PackedBox := ⟨⟨322981540656,329853488400⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e87 : MidExclWitness := ⟨⟨623999084704,627053065840⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok87 : middleExcludedW b87.view e87 = true := by decide +kernel
theorem c87 : Cover false b87 := .exclMid b87 e87 rfl ok87
def b95 : PackedBox := ⟨⟨316109592912,322981540656⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e95 : MidExclWitness := ⟨⟨629647088429,632338997996⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok95 : middleExcludedW b95.view e95 = true := by decide +kernel
theorem c95 : Cover false b95 := .exclMid b95 e95 rfl ok95
def b98 : PackedBox := ⟨⟨322981540656,329853488400⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e98 : MidExclWitness := ⟨⟨629424392167,632230467954⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok98 : middleExcludedW b98.view e98 = true := by decide +kernel
theorem c98 : Cover false b98 := .exclMid b98 e98 rfl ok98
def b147 : PackedBox := ⟨⟨302365697425,309237645168⟩,⟨274877906750,343597383531⟩,⟨0,54975581400⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e147 : MidExclWitness := ⟨⟨625317345866,628016065131⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok147 : middleExcludedW b147.view e147 = true := by decide +kernel
theorem c147 : Cover false b147 := .exclMid b147 e147 rfl ok147
def b152 : PackedBox := ⟨⟨309237645168,316109592912⟩,⟨274877906750,343597383531⟩,⟨0,54975581400⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e152 : MidExclWitness := ⟨⟨624887680986,627702282620⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok152 : middleExcludedW b152.view e152 = true := by decide +kernel
theorem c152 : Cover false b152 := .exclMid b152 e152 rfl ok152
def b174 : PackedBox := ⟨⟨316109592912,322981540656⟩,⟨274877906750,343597383531⟩,⟨0,54975581400⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e174 : MidExclWitness := ⟨⟨624448267463,627381286549⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok174 : middleExcludedW b174.view e174 = true := by decide +kernel
theorem c174 : Cover false b174 := .exclMid b174 e174 rfl ok174
def b179 : PackedBox := ⟨⟨322981540656,329853488400⟩,⟨274877906750,343597383531⟩,⟨0,54975581400⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e179 : MidExclWitness := ⟨⟨623999084704,627053065840⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok179 : middleExcludedW b179.view e179 = true := by decide +kernel
theorem c179 : Cover false b179 := .exclMid b179 e179 rfl ok179
end Sphere.Proofs.M721Work.TickForce.FastCover.Mid7
