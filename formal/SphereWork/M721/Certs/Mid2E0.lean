import SphereWork.M721.FastCover

namespace Sphere.Proofs.M721Work.TickForce.FastCover.Mid2
open Sphere.Proofs.M721Work.TickForce HintedCover

def b9 : PackedBox := ⟨⟨164926744050,168362717906⟩,⟨274877906750,412316860312⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e9 : MidExclWitness := ⟨⟨632006346963,633462880742⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok9 : middleExcludedW b9.view e9 = true := by decide +kernel
theorem c9 : Cover false b9 := .exclMid b9 e9 rfl ok9
def b12 : PackedBox := ⟨⟨164926744050,166644730978⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e12 : MidExclWitness := ⟨⟨632063260207,632791589161⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok12 : middleExcludedW b12.view e12 = true := by decide +kernel
theorem c12 : Cover false b12 := .exclMid b12 e12 rfl ok12
def b14 : PackedBox := ⟨⟨164926744050,166644730978⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e14 : MidExclWitness := ⟨⟨632749391132,633462880742⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok14 : middleExcludedW b14.view e14 = true := by decide +kernel
theorem c14 : Cover false b14 := .exclMid b14 e14 rfl ok14
def b17 : PackedBox := ⟨⟨166644730978,168362717906⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e17 : MidExclWitness := ⟨⟨632006346963,632749391140⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok17 : middleExcludedW b17.view e17 = true := by decide +kernel
theorem c17 : Cover false b17 := .exclMid b17 e17 rfl ok17
def b19 : PackedBox := ⟨⟨166644730978,168362717906⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e19 : MidExclWitness := ⟨⟨632706752968,633434778854⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok19 : middleExcludedW b19.view e19 = true := by decide +kernel
theorem c19 : Cover false b19 := .exclMid b19 e19 rfl ok19
def b22 : PackedBox := ⟨⟨164926744050,168362717906⟩,⟨274877906750,412316860312⟩,⟨(-109951162800),0⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e22 : MidExclWitness := ⟨⟨632006346963,633462880742⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok22 : middleExcludedW b22.view e22 = true := by decide +kernel
theorem c22 : Cover false b22 := .exclMid b22 e22 rfl ok22
def b27 : PackedBox := ⟨⟨164926744050,166644730978⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e27 : MidExclWitness := ⟨⟨632063260207,632791589161⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok27 : middleExcludedW b27.view e27 = true := by decide +kernel
theorem c27 : Cover false b27 := .exclMid b27 e27 rfl ok27
def b34 : PackedBox := ⟨⟨166644730978,168362717906⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e34 : MidExclWitness := ⟨⟨632006346963,632749391140⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok34 : middleExcludedW b34.view e34 = true := by decide +kernel
theorem c34 : Cover false b34 := .exclMid b34 e34 rfl ok34
def b42 : PackedBox := ⟨⟨164926744050,166644730978⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e42 : MidExclWitness := ⟨⟨633434778847,634133461698⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok42 : middleExcludedW b42.view e42 = true := by decide +kernel
theorem c42 : Cover false b42 := .exclMid b42 e42 rfl ok42
def b45 : PackedBox := ⟨⟨166644730978,168362717906⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e45 : MidExclWitness := ⟨⟨633406384481,634119425769⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok45 : middleExcludedW b45.view e45 = true := by decide +kernel
theorem c45 : Cover false b45 := .exclMid b45 e45 rfl ok45
def b58 : PackedBox := ⟨⟨168362717906,171798691762⟩,⟨274877906750,412316860312⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e58 : MidExclWitness := ⟨⟨631890753523,633406384489⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok58 : middleExcludedW b58.view e58 = true := by decide +kernel
theorem c58 : Cover false b58 := .exclMid b58 e58 rfl ok58
def b61 : PackedBox := ⟨⟨168362717906,170080704834⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e61 : MidExclWitness := ⟨⟨631948844789,632706752976⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok61 : middleExcludedW b61.view e61 = true := by decide +kernel
theorem c61 : Cover false b61 := .exclMid b61 e61 rfl ok61
def b63 : PackedBox := ⟨⟨168362717906,170080704834⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e63 : MidExclWitness := ⟨⟨632663674572,633406384489⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok63 : middleExcludedW b63.view e63 = true := by decide +kernel
theorem c63 : Cover false b63 := .exclMid b63 e63 rfl ok63
def b66 : PackedBox := ⟨⟨170080704834,171798691762⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e66 : MidExclWitness := ⟨⟨631890753523,632663674580⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok66 : middleExcludedW b66.view e66 = true := by decide +kernel
theorem c66 : Cover false b66 := .exclMid b66 e66 rfl ok66
def b68 : PackedBox := ⟨⟨170080704834,171798691762⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e68 : MidExclWitness := ⟨⟨632620155853,633377697606⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok68 : middleExcludedW b68.view e68 = true := by decide +kernel
theorem c68 : Cover false b68 := .exclMid b68 e68 rfl ok68
def b71 : PackedBox := ⟨⟨168362717906,171798691762⟩,⟨274877906750,412316860312⟩,⟨(-109951162800),0⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e71 : MidExclWitness := ⟨⟨631890753523,633406384489⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok71 : middleExcludedW b71.view e71 = true := by decide +kernel
theorem c71 : Cover false b71 := .exclMid b71 e71 rfl ok71
def b76 : PackedBox := ⟨⟨168362717906,170080704834⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e76 : MidExclWitness := ⟨⟨631948844789,632706752976⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok76 : middleExcludedW b76.view e76 = true := by decide +kernel
theorem c76 : Cover false b76 := .exclMid b76 e76 rfl ok76
def b83 : PackedBox := ⟨⟨170080704834,171798691762⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e83 : MidExclWitness := ⟨⟨631890753523,632663674580⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok83 : middleExcludedW b83.view e83 = true := by decide +kernel
theorem c83 : Cover false b83 := .exclMid b83 e83 rfl ok83
def b91 : PackedBox := ⟨⟨168362717906,170080704834⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e91 : MidExclWitness := ⟨⟨633377697599,634105244074⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok91 : middleExcludedW b91.view e91 = true := by decide +kernel
theorem c91 : Cover false b91 := .exclMid b91 e91 rfl ok91
def b94 : PackedBox := ⟨⟨170080704834,171798691762⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e94 : MidExclWitness := ⟨⟨633348718160,634090916603⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok94 : middleExcludedW b94.view e94 = true := by decide +kernel
theorem c94 : Cover false b94 := .exclMid b94 e94 rfl ok94
def b194 : PackedBox := ⟨⟨171798691762,175234665618⟩,⟨274877906750,412316860312⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e194 : MidExclWitness := ⟨⟨631772803067,633348718168⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok194 : middleExcludedW b194.view e194 = true := by decide +kernel
theorem c194 : Cover false b194 := .exclMid b194 e194 rfl ok194
def b197 : PackedBox := ⟨⟨171798691762,173516678690⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e197 : MidExclWitness := ⟨⟨631832073004,632620155861⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok197 : middleExcludedW b197.view e197 = true := by decide +kernel
theorem c197 : Cover false b197 := .exclMid b197 e197 rfl ok197
def b199 : PackedBox := ⟨⟨171798691762,173516678690⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e199 : MidExclWitness := ⟨⟨632576196721,633348718168⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok199 : middleExcludedW b199.view e199 = true := by decide +kernel
theorem c199 : Cover false b199 := .exclMid b199 e199 rfl ok199
def b202 : PackedBox := ⟨⟨173516678690,175234665618⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e202 : MidExclWitness := ⟨⟨631772803067,632576196729⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok202 : middleExcludedW b202.view e202 = true := by decide +kernel
theorem c202 : Cover false b202 := .exclMid b202 e202 rfl ok202
def b204 : PackedBox := ⟨⟨173516678690,175234665618⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e204 : MidExclWitness := ⟨⟨632531797083,633319446132⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok204 : middleExcludedW b204.view e204 = true := by decide +kernel
theorem c204 : Cover false b204 := .exclMid b204 e204 rfl ok204
def b207 : PackedBox := ⟨⟨171798691762,175234665618⟩,⟨274877906750,412316860312⟩,⟨(-109951162800),0⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e207 : MidExclWitness := ⟨⟨631772803067,633348718168⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok207 : middleExcludedW b207.view e207 = true := by decide +kernel
theorem c207 : Cover false b207 := .exclMid b207 e207 rfl ok207
def b212 : PackedBox := ⟨⟨171798691762,173516678690⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e212 : MidExclWitness := ⟨⟨631832073004,632620155861⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok212 : middleExcludedW b212.view e212 = true := by decide +kernel
theorem c212 : Cover false b212 := .exclMid b212 e212 rfl ok212
def b219 : PackedBox := ⟨⟨173516678690,175234665618⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e219 : MidExclWitness := ⟨⟨631772803067,632576196729⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok219 : middleExcludedW b219.view e219 = true := by decide +kernel
theorem c219 : Cover false b219 := .exclMid b219 e219 rfl ok219
def b227 : PackedBox := ⟨⟨171798691762,173516678690⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e227 : MidExclWitness := ⟨⟨633319446124,634076443347⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok227 : middleExcludedW b227.view e227 = true := by decide +kernel
theorem c227 : Cover false b227 := .exclMid b227 e227 rfl ok227
def b230 : PackedBox := ⟨⟨173516678690,175234665618⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e230 : MidExclWitness := ⟨⟨633289881451,634061824297⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok230 : middleExcludedW b230.view e230 = true := by decide +kernel
theorem c230 : Cover false b230 := .exclMid b230 e230 rfl ok230
def b243 : PackedBox := ⟨⟨175234665618,178670639475⟩,⟨274877906750,412316860312⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e243 : MidExclWitness := ⟨⟨631652494274,633289881460⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok243 : middleExcludedW b243.view e243 = true := by decide +kernel
theorem c243 : Cover false b243 := .exclMid b243 e243 rfl ok243
def b246 : PackedBox := ⟨⟨175234665618,176952652546⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e246 : MidExclWitness := ⟨⟨631712943546,632531797091⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok246 : middleExcludedW b246.view e246 = true := by decide +kernel
theorem c246 : Cover false b246 := .exclMid b246 e246 rfl ok246
def b248 : PackedBox := ⟨⟨175234665618,176952652546⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e248 : MidExclWitness := ⟨⟨632486956848,633289881460⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok248 : middleExcludedW b248.view e248 = true := by decide +kernel
theorem c248 : Cover false b248 := .exclMid b248 e248 rfl ok248
def b251 : PackedBox := ⟨⟨176952652546,178670639475⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e251 : MidExclWitness := ⟨⟨631652494274,632486956857⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok251 : middleExcludedW b251.view e251 = true := by decide +kernel
theorem c251 : Cover false b251 := .exclMid b251 e251 rfl ok251
def b253 : PackedBox := ⟨⟨176952652546,178670639475⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e253 : MidExclWitness := ⟨⟨632441675921,633260024108⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok253 : middleExcludedW b253.view e253 = true := by decide +kernel
theorem c253 : Cover false b253 := .exclMid b253 e253 rfl ok253
def b256 : PackedBox := ⟨⟨175234665618,178670639475⟩,⟨274877906750,412316860312⟩,⟨(-109951162800),0⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e256 : MidExclWitness := ⟨⟨631652494274,633289881460⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok256 : middleExcludedW b256.view e256 = true := by decide +kernel
theorem c256 : Cover false b256 := .exclMid b256 e256 rfl ok256
def b261 : PackedBox := ⟨⟨175234665618,176952652546⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e261 : MidExclWitness := ⟨⟨631712943546,632531797091⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok261 : middleExcludedW b261.view e261 = true := by decide +kernel
theorem c261 : Cover false b261 := .exclMid b261 e261 rfl ok261
def b268 : PackedBox := ⟨⟨176952652546,178670639475⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e268 : MidExclWitness := ⟨⟨631652494274,632486956857⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok268 : middleExcludedW b268.view e268 = true := by decide +kernel
theorem c268 : Cover false b268 := .exclMid b268 e268 rfl ok268
def b276 : PackedBox := ⟨⟨175234665618,176952652546⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e276 : MidExclWitness := ⟨⟨633260024099,634047059441⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok276 : middleExcludedW b276.view e276 = true := by decide +kernel
theorem c276 : Cover false b276 := .exclMid b276 e276 rfl ok276
def b279 : PackedBox := ⟨⟨176952652546,178670639475⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e279 : MidExclWitness := ⟨⟨633229874029,634032148769⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok279 : middleExcludedW b279.view e279 = true := by decide +kernel
theorem c279 : Cover false b279 := .exclMid b279 e279 rfl ok279
def b368 : PackedBox := ⟨⟨178670639475,182106613331⟩,⟨274877906750,412316860312⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e368 : MidExclWitness := ⟨⟨631529825797,633229874036⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok368 : middleExcludedW b368.view e368 = true := by decide +kernel
theorem c368 : Cover false b368 := .exclMid b368 e368 rfl ok368
def b371 : PackedBox := ⟨⟨178670639475,180388626403⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e371 : MidExclWitness := ⟨⟨631591455082,632441675930⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok371 : middleExcludedW b371.view e371 = true := by decide +kernel
theorem c371 : Cover false b371 := .exclMid b371 e371 rfl ok371
def b373 : PackedBox := ⟨⟨178670639475,180388626403⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e373 : MidExclWitness := ⟨⟨632395954209,633229874036⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok373 : middleExcludedW b373.view e373 = true := by decide +kernel
theorem c373 : Cover false b373 := .exclMid b373 e373 rfl ok373
def b376 : PackedBox := ⟨⟨180388626403,182106613331⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e376 : MidExclWitness := ⟨⟨631529825797,632395954217⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok376 : middleExcludedW b376.view e376 = true := by decide +kernel
theorem c376 : Cover false b376 := .exclMid b376 e376 rfl ok376
def b378 : PackedBox := ⟨⟨180388626403,182106613331⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e378 : MidExclWitness := ⟨⟨632349791614,633199431204⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok378 : middleExcludedW b378.view e378 = true := by decide +kernel
theorem c378 : Cover false b378 := .exclMid b378 e378 rfl ok378
def b381 : PackedBox := ⟨⟨178670639475,182106613331⟩,⟨274877906750,412316860312⟩,⟨(-109951162800),0⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e381 : MidExclWitness := ⟨⟨631529825797,633229874036⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok381 : middleExcludedW b381.view e381 = true := by decide +kernel
theorem c381 : Cover false b381 := .exclMid b381 e381 rfl ok381
def b397 : PackedBox := ⟨⟨178670639475,180388626403⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e397 : MidExclWitness := ⟨⟨633199431196,634017092272⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok397 : middleExcludedW b397.view e397 = true := by decide +kernel
theorem c397 : Cover false b397 := .exclMid b397 e397 rfl ok397
def b400 : PackedBox := ⟨⟨180388626403,182106613331⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e400 : MidExclWitness := ⟨⟨633168695559,634001889938⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok400 : middleExcludedW b400.view e400 = true := by decide +kernel
theorem c400 : Cover false b400 := .exclMid b400 e400 rfl ok400
def b413 : PackedBox := ⟨⟨182106613331,185542587187⟩,⟨274877906750,412316860312⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e413 : MidExclWitness := ⟨⟨631404796261,633168695568⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok413 : middleExcludedW b413.view e413 = true := by decide +kernel
theorem c413 : Cover false b413 := .exclMid b413 e413 rfl ok413
def b416 : PackedBox := ⟨⟨182106613331,183824600259⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e416 : MidExclWitness := ⟨⟨631467606248,632349791623⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok416 : middleExcludedW b416.view e416 = true := by decide +kernel
theorem c416 : Cover false b416 := .exclMid b416 e416 rfl ok416
def b418 : PackedBox := ⟨⟨182106613331,183824600259⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e418 : MidExclWitness := ⟨⟨632303188040,633168695568⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok418 : middleExcludedW b418.view e418 = true := by decide +kernel
theorem c418 : Cover false b418 := .exclMid b418 e418 rfl ok418
def b421 : PackedBox := ⟨⟨183824600259,185542587187⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e421 : MidExclWitness := ⟨⟨631404796261,632303188049⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok421 : middleExcludedW b421.view e421 = true := by decide +kernel
theorem c421 : Cover false b421 := .exclMid b421 e421 rfl ok421
def b423 : PackedBox := ⟨⟨183824600259,185542587187⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e423 : MidExclWitness := ⟨⟨632256143391,633137667086⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok423 : middleExcludedW b423.view e423 = true := by decide +kernel
theorem c423 : Cover false b423 := .exclMid b423 e423 rfl ok423
def b426 : PackedBox := ⟨⟨182106613331,185542587187⟩,⟨274877906750,412316860312⟩,⟨(-109951162800),0⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e426 : MidExclWitness := ⟨⟨631404796261,633168695568⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok426 : middleExcludedW b426.view e426 = true := by decide +kernel
theorem c426 : Cover false b426 := .exclMid b426 e426 rfl ok426
def b442 : PackedBox := ⟨⟨182106613331,183824600259⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e442 : MidExclWitness := ⟨⟨633137667077,633986541757⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok442 : middleExcludedW b442.view e442 = true := by decide +kernel
theorem c442 : Cover false b442 := .exclMid b442 e442 rfl ok442
def b445 : PackedBox := ⟨⟨183824600259,185542587187⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e445 : MidExclWitness := ⟨⟨633106345704,633971047720⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok445 : middleExcludedW b445.view e445 = true := by decide +kernel
theorem c445 : Cover false b445 := .exclMid b445 e445 rfl ok445
def b507 : PackedBox := ⟨⟨185542587187,188978561043⟩,⟨274877906750,412316860312⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e507 : MidExclWitness := ⟨⟨631277404262,633106345713⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok507 : middleExcludedW b507.view e507 = true := by decide +kernel
theorem c507 : Cover false b507 := .exclMid b507 e507 rfl ok507
def b509 : PackedBox := ⟨⟨185542587187,188978561043⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e509 : MidExclWitness := ⟨⟨631277404262,632256143401⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok509 : middleExcludedW b509.view e509 = true := by decide +kernel
theorem c509 : Cover false b509 := .exclMid b509 e509 rfl ok509
def b512 : PackedBox := ⟨⟨185542587187,187260574115⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e512 : MidExclWitness := ⟨⟨632208657568,633106345713⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok512 : middleExcludedW b512.view e512 = true := by decide +kernel
theorem c512 : Cover false b512 := .exclMid b512 e512 rfl ok512
def b515 : PackedBox := ⟨⟨187260574115,188978561043⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e515 : MidExclWitness := ⟨⟨632160730471,633074731408⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok515 : middleExcludedW b515.view e515 = true := by decide +kernel
theorem c515 : Cover false b515 := .exclMid b515 e515 rfl ok515
def b518 : PackedBox := ⟨⟨185542587187,188978561043⟩,⟨274877906750,412316860312⟩,⟨(-109951162800),0⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e518 : MidExclWitness := ⟨⟨631277404262,633106345713⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok518 : middleExcludedW b518.view e518 = true := by decide +kernel
theorem c518 : Cover false b518 := .exclMid b518 e518 rfl ok518
def b530 : PackedBox := ⟨⟨188978561043,192414534900⟩,⟨274877906750,412316860312⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e530 : MidExclWitness := ⟨⟨631147648370,633042824126⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok530 : middleExcludedW b530.view e530 = true := by decide +kernel
theorem c530 : Cover false b530 := .exclMid b530 e530 rfl ok530
def b532 : PackedBox := ⟨⟨188978561043,192414534900⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e532 : MidExclWitness := ⟨⟨631147648370,632160730479⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok532 : middleExcludedW b532.view e532 = true := by decide +kernel
theorem c532 : Cover false b532 := .exclMid b532 e532 rfl ok532
def b535 : PackedBox := ⟨⟨188978561043,190696547971⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e535 : MidExclWitness := ⟨⟨632112361999,633042824126⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok535 : middleExcludedW b535.view e535 = true := by decide +kernel
theorem c535 : Cover false b535 := .exclMid b535 e535 rfl ok535
end Sphere.Proofs.M721Work.TickForce.FastCover.Mid2
