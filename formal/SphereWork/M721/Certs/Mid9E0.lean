import SphereWork.M721.FastCover

namespace Sphere.Proofs.M721Work.TickForce.FastCover.Mid9
open Sphere.Proofs.M721Work.TickForce HintedCover

def b7 : PackedBox := ⟨⟨357341278775,371085174287⟩,⟨274877906750,412316860312⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e7 : MidExclWitness := ⟨⟨621097615002,628485858138⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok7 : middleExcludedW b7.view e7 = true := by decide +kernel
theorem c7 : Cover false b7 := .exclMid b7 e7 rfl ok7
def b10 : PackedBox := ⟨⟨357341278775,364213226531⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e10 : MidExclWitness := ⟨⟨621605875043,625303185825⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok10 : middleExcludedW b10.view e10 = true := by decide +kernel
theorem c10 : Cover false b10 := .exclMid b10 e10 rfl ok10
def b13 : PackedBox := ⟨⟨357341278775,364213226531⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e13 : MidExclWitness := ⟨⟨624931369203,628485858138⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok13 : middleExcludedW b13.view e13 = true := by decide +kernel
theorem c13 : Cover false b13 := .exclMid b13 e13 rfl ok13
def b17 : PackedBox := ⟨⟨364213226531,371085174287⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e17 : MidExclWitness := ⟨⟨621097615002,624931369231⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok17 : middleExcludedW b17.view e17 = true := by decide +kernel
theorem c17 : Cover false b17 := .exclMid b17 e17 rfl ok17
def b20 : PackedBox := ⟨⟨364213226531,371085174287⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e20 : MidExclWitness := ⟨⟨624552242667,628239260613⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok20 : middleExcludedW b20.view e20 = true := by decide +kernel
theorem c20 : Cover false b20 := .exclMid b20 e20 rfl ok20
def b24 : PackedBox := ⟨⟨357341278775,371085174287⟩,⟨274877906750,412316860312⟩,⟨(-109951162800),0⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e24 : MidExclWitness := ⟨⟨621097615002,628485858138⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok24 : middleExcludedW b24.view e24 = true := by decide +kernel
theorem c24 : Cover false b24 := .exclMid b24 e24 rfl ok24
def b29 : PackedBox := ⟨⟨357341278775,364213226531⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e29 : MidExclWitness := ⟨⟨621605875043,625303185825⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok29 : middleExcludedW b29.view e29 = true := by decide +kernel
theorem c29 : Cover false b29 := .exclMid b29 e29 rfl ok29
def b36 : PackedBox := ⟨⟨364213226531,371085174287⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e36 : MidExclWitness := ⟨⟨621097615002,624931369231⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok36 : middleExcludedW b36.view e36 = true := by decide +kernel
theorem c36 : Cover false b36 := .exclMid b36 e36 rfl ok36
def b42 : PackedBox := ⟨⟨371085174287,384829069800⟩,⟨274877906750,412316860312⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e42 : MidExclWitness := ⟨⟨620051285430,627987866374⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok42 : middleExcludedW b42.view e42 = true := by decide +kernel
theorem c42 : Cover false b42 := .exclMid b42 e42 rfl ok42
def b44 : PackedBox := ⟨⟨371085174287,384829069800⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e44 : MidExclWitness := ⟨⟨620051285430,624552242695⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok44 : middleExcludedW b44.view e44 = true := by decide +kernel
theorem c44 : Cover false b44 := .exclMid b44 e44 rfl ok44
def b48 : PackedBox := ⟨⟨371085174287,377957122043⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e48 : MidExclWitness := ⟨⟨624165792870,627987866374⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok48 : middleExcludedW b48.view e48 = true := by decide +kernel
theorem c48 : Cover false b48 := .exclMid b48 e48 rfl ok48
def b53 : PackedBox := ⟨⟨377957122043,384829069800⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e53 : MidExclWitness := ⟨⟨623772006201,627731669660⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok53 : middleExcludedW b53.view e53 = true := by decide +kernel
theorem c53 : Cover false b53 := .exclMid b53 e53 rfl ok53
def b56 : PackedBox := ⟨⟨377957122043,384829069800⟩,⟨343597383531,412316860312⟩,⟨(-164926744200),(-109951162800)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e56 : MidExclWitness := ⟨⟨623772006201,627731669660⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok56 : middleExcludedW b56.view e56 = true := by decide +kernel
theorem c56 : Cover false b56 := .exclMid b56 e56 rfl ok56
def b59 : PackedBox := ⟨⟨371085174287,384829069800⟩,⟨274877906750,412316860312⟩,⟨(-109951162800),0⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e59 : MidExclWitness := ⟨⟨620051285430,627987866374⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok59 : middleExcludedW b59.view e59 = true := by decide +kernel
theorem c59 : Cover false b59 := .exclMid b59 e59 rfl ok59
def b64 : PackedBox := ⟨⟨371085174287,377957122043⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e64 : MidExclWitness := ⟨⟨620579426762,624552242695⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok64 : middleExcludedW b64.view e64 = true := by decide +kernel
theorem c64 : Cover false b64 := .exclMid b64 e64 rfl ok64
def b69 : PackedBox := ⟨⟨377957122043,384829069800⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e69 : MidExclWitness := ⟨⟨620051285430,624165792899⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok69 : middleExcludedW b69.view e69 = true := by decide +kernel
theorem c69 : Cover false b69 := .exclMid b69 e69 rfl ok69
def b80 : PackedBox := ⟨⟨357341278775,364213226531⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e80 : MidExclWitness := ⟨⟨628239260586,631652494299⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok80 : middleExcludedW b80.view e80 = true := by decide +kernel
theorem c80 : Cover false b80 := .exclMid b80 e80 rfl ok80
def b83 : PackedBox := ⟨⟨364213226531,371085174287⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e83 : MidExclWitness := ⟨⟨627987866347,631529825822⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok83 : middleExcludedW b83.view e83 = true := by decide +kernel
theorem c83 : Cover false b83 := .exclMid b83 e83 rfl ok83
def b96 : PackedBox := ⟨⟨371085174287,384829069800⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e96 : MidExclWitness := ⟨⟨627470664556,631404796286⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok96 : middleExcludedW b96.view e96 = true := by decide +kernel
theorem c96 : Cover false b96 := .exclMid b96 e96 rfl ok96
def b99 : PackedBox := ⟨⟨371085174287,377957122043⟩,⟨481036337093,549755813875⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e99 : MidExclWitness := ⟨⟨631277404257,634803334295⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok99 : middleExcludedW b99.view e99 = true := by decide +kernel
theorem c99 : Cover false b99 := .exclMid b99 e99 rfl ok99
def b102 : PackedBox := ⟨⟨377957122043,384829069800⟩,⟨481036337093,549755813875⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e102 : MidExclWitness := ⟨⟨631147648365,634803334295⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok102 : middleExcludedW b102.view e102 = true := by decide +kernel
theorem c102 : Cover false b102 := .exclMid b102 e102 rfl ok102
def b115 : PackedBox := ⟨⟨377957122043,384829069800⟩,⟨412316860312,481036337093⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-219902325600),(-164926744200)⟩⟩
private def e115 : MidExclWitness := ⟨⟨627470664556,631277404286⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok115 : middleExcludedW b115.view e115 = true := by decide +kernel
theorem c115 : Cover false b115 := .exclMid b115 e115 rfl ok115
def b187 : PackedBox := ⟨⟨357341278775,364213226531⟩,⟨274877906750,343597383531⟩,⟨0,54975581400⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e187 : MidExclWitness := ⟨⟨621605875043,625303185825⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok187 : middleExcludedW b187.view e187 = true := by decide +kernel
theorem c187 : Cover false b187 := .exclMid b187 e187 rfl ok187
def b192 : PackedBox := ⟨⟨364213226531,371085174287⟩,⟨274877906750,343597383531⟩,⟨0,54975581400⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e192 : MidExclWitness := ⟨⟨621097615002,624931369231⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok192 : middleExcludedW b192.view e192 = true := by decide +kernel
theorem c192 : Cover false b192 := .exclMid b192 e192 rfl ok192
def b206 : PackedBox := ⟨⟨371085174287,384829069800⟩,⟨274877906750,343597383531⟩,⟨0,109951162800⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e206 : MidExclWitness := ⟨⟨620051285430,624552242695⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok206 : middleExcludedW b206.view e206 = true := by decide +kernel
theorem c206 : Cover false b206 := .exclMid b206 e206 rfl ok206
def b379 : PackedBox := ⟨⟨371085174287,384829069800⟩,⟨687194767437,824633721000⟩,⟨0,109951162800⟩,⟨109951162800,219902325600⟩⟩
private def e379 : MidExclWitness := ⟨⟨641546402151,649220262981⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok379 : middleExcludedW b379.view e379 = true := by decide +kernel
theorem c379 : Cover false b379 := .exclMid b379 e379 rfl ok379
def b382 : PackedBox := ⟨⟨371085174287,384829069800⟩,⟨687194767437,824633721000⟩,⟨109951162800,219902325600⟩,⟨109951162800,219902325600⟩⟩
private def e382 : MidExclWitness := ⟨⟨641546402151,649220262981⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok382 : middleExcludedW b382.view e382 = true := by decide +kernel
theorem c382 : Cover false b382 := .exclMid b382 e382 rfl ok382
end Sphere.Proofs.M721Work.TickForce.FastCover.Mid9
