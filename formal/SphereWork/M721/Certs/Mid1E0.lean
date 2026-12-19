import SphereWork.M721.FastCover

namespace Sphere.Proofs.M721Work.TickForce.FastCover.Mid1
open Sphere.Proofs.M721Work.TickForce HintedCover

def b9 : PackedBox := ⟨⟨137438953375,140874927228⟩,⟨274877906750,412316860312⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e9 : MidExclWitness := ⟨⟨632846391362,633872764512⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok9 : middleExcludedW b9.view e9 = true := by decide +kernel
theorem c9 : Cover false b9 := .exclMid b9 e9 rfl ok9
def b12 : PackedBox := ⟨⟨137438953375,139156940301⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e12 : MidExclWitness := ⟨⟨632893902203,633406966950⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok12 : middleExcludedW b12.view e12 = true := by decide +kernel
theorem c12 : Cover false b12 := .exclMid b12 e12 rfl ok12
def b14 : PackedBox := ⟨⟨137438953375,139156940301⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e14 : MidExclWitness := ⟨⟨633371799882,633872764512⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok14 : middleExcludedW b14.view e14 = true := by decide +kernel
theorem c14 : Cover false b14 := .exclMid b14 e14 rfl ok14
def b16 : PackedBox := ⟨⟨137438953375,139156940301⟩,⟨343597383531,412316860312⟩,⟨(-164926744200),(-109951162800)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e16 : MidExclWitness := ⟨⟨633371799882,633872764512⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok16 : middleExcludedW b16.view e16 = true := by decide +kernel
theorem c16 : Cover false b16 := .exclMid b16 e16 rfl ok16
def b19 : PackedBox := ⟨⟨139156940301,140874927228⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e19 : MidExclWitness := ⟨⟨632846391362,633371799888⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok19 : middleExcludedW b19.view e19 = true := by decide +kernel
theorem c19 : Cover false b19 := .exclMid b19 e19 rfl ok19
def b21 : PackedBox := ⟨⟨139156940301,140874927228⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e21 : MidExclWitness := ⟨⟨633336193973,633849337250⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok21 : middleExcludedW b21.view e21 = true := by decide +kernel
theorem c21 : Cover false b21 := .exclMid b21 e21 rfl ok21
def b23 : PackedBox := ⟨⟨139156940301,140874927228⟩,⟨343597383531,412316860312⟩,⟨(-164926744200),(-109951162800)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e23 : MidExclWitness := ⟨⟨633336193973,633849337250⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok23 : middleExcludedW b23.view e23 = true := by decide +kernel
theorem c23 : Cover false b23 := .exclMid b23 e23 rfl ok23
def b26 : PackedBox := ⟨⟨137438953375,140874927228⟩,⟨274877906750,412316860312⟩,⟨(-109951162800),0⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e26 : MidExclWitness := ⟨⟨632846391362,633872764512⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok26 : middleExcludedW b26.view e26 = true := by decide +kernel
theorem c26 : Cover false b26 := .exclMid b26 e26 rfl ok26
def b31 : PackedBox := ⟨⟨137438953375,139156940301⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e31 : MidExclWitness := ⟨⟨632893902203,633406966950⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok31 : middleExcludedW b31.view e31 = true := by decide +kernel
theorem c31 : Cover false b31 := .exclMid b31 e31 rfl ok31
def b38 : PackedBox := ⟨⟨139156940301,140874927228⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e38 : MidExclWitness := ⟨⟨632846391362,633371799888⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok38 : middleExcludedW b38.view e38 = true := by decide +kernel
theorem c38 : Cover false b38 := .exclMid b38 e38 rfl ok38
def b46 : PackedBox := ⟨⟨137438953375,139156940301⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e46 : MidExclWitness := ⟨⟨633849337243,634338220037⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok46 : middleExcludedW b46.view e46 = true := by decide +kernel
theorem c46 : Cover false b46 := .exclMid b46 e46 rfl ok46
def b48 : PackedBox := ⟨⟨137438953375,139156940301⟩,⟨481036337093,549755813875⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e48 : MidExclWitness := ⟨⟨634326515103,634803334278⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok48 : middleExcludedW b48.view e48 = true := by decide +kernel
theorem c48 : Cover false b48 := .exclMid b48 e48 rfl ok48
def b51 : PackedBox := ⟨⟨139156940301,140874927228⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e51 : MidExclWitness := ⟨⟨633825618077,634326515110⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok51 : middleExcludedW b51.view e51 = true := by decide +kernel
theorem c51 : Cover false b51 := .exclMid b51 e51 rfl ok51
def b53 : PackedBox := ⟨⟨139156940301,140874927228⟩,⟨481036337093,549755813875⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e53 : MidExclWitness := ⟨⟨634314664553,634803334278⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok53 : middleExcludedW b53.view e53 = true := by decide +kernel
theorem c53 : Cover false b53 := .exclMid b53 e53 rfl ok53
def b76 : PackedBox := ⟨⟨140874927228,144310901081⟩,⟨274877906750,412316860312⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e76 : MidExclWitness := ⟨⟨632749609782,633825618084⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok76 : middleExcludedW b76.view e76 = true := by decide +kernel
theorem c76 : Cover false b76 := .exclMid b76 e76 rfl ok76
def b79 : PackedBox := ⟨⟨140874927228,142592914154⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e79 : MidExclWitness := ⟨⟨632798293933,633336193979⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok79 : middleExcludedW b79.view e79 = true := by decide +kernel
theorem c79 : Cover false b79 := .exclMid b79 e79 rfl ok79
def b81 : PackedBox := ⟨⟨140874927228,142592914154⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e81 : MidExclWitness := ⟨⟨633300149143,633825618084⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok81 : middleExcludedW b81.view e81 = true := by decide +kernel
theorem c81 : Cover false b81 := .exclMid b81 e81 rfl ok81
def b83 : PackedBox := ⟨⟨140874927228,142592914154⟩,⟨343597383531,412316860312⟩,⟨(-164926744200),(-109951162800)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e83 : MidExclWitness := ⟨⟨633300149143,633825618084⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok83 : middleExcludedW b83.view e83 = true := by decide +kernel
theorem c83 : Cover false b83 := .exclMid b83 e83 rfl ok83
def b86 : PackedBox := ⟨⟨142592914154,144310901081⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e86 : MidExclWitness := ⟨⟨632749609782,633300149149⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok86 : middleExcludedW b86.view e86 = true := by decide +kernel
theorem c86 : Cover false b86 := .exclMid b86 e86 rfl ok86
def b88 : PackedBox := ⟨⟨142592914154,144310901081⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e88 : MidExclWitness := ⟨⟨633263665316,633801606981⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok88 : middleExcludedW b88.view e88 = true := by decide +kernel
theorem c88 : Cover false b88 := .exclMid b88 e88 rfl ok88
def b90 : PackedBox := ⟨⟨142592914154,144310901081⟩,⟨343597383531,412316860312⟩,⟨(-164926744200),(-109951162800)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e90 : MidExclWitness := ⟨⟨633263665316,633801606981⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok90 : middleExcludedW b90.view e90 = true := by decide +kernel
theorem c90 : Cover false b90 := .exclMid b90 e90 rfl ok90
def b93 : PackedBox := ⟨⟨140874927228,144310901081⟩,⟨274877906750,412316860312⟩,⟨(-109951162800),0⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e93 : MidExclWitness := ⟨⟨632749609782,633825618084⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok93 : middleExcludedW b93.view e93 = true := by decide +kernel
theorem c93 : Cover false b93 := .exclMid b93 e93 rfl ok93
def b98 : PackedBox := ⟨⟨140874927228,142592914154⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e98 : MidExclWitness := ⟨⟨632798293933,633336193979⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok98 : middleExcludedW b98.view e98 = true := by decide +kernel
theorem c98 : Cover false b98 := .exclMid b98 e98 rfl ok98
def b105 : PackedBox := ⟨⟨142592914154,144310901081⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e105 : MidExclWitness := ⟨⟨632749609782,633300149149⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok105 : middleExcludedW b105.view e105 = true := by decide +kernel
theorem c105 : Cover false b105 := .exclMid b105 e105 rfl ok105
def b113 : PackedBox := ⟨⟨140874927228,142592914154⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e113 : MidExclWitness := ⟨⟨633801606975,634314664559⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok113 : middleExcludedW b113.view e113 = true := by decide +kernel
theorem c113 : Cover false b113 := .exclMid b113 e113 rfl ok113
def b115 : PackedBox := ⟨⟨140874927228,142592914154⟩,⟨481036337093,549755813875⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e115 : MidExclWitness := ⟨⟨634302668372,634803334278⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok115 : middleExcludedW b115.view e115 = true := by decide +kernel
theorem c115 : Cover false b115 := .exclMid b115 e115 rfl ok115
def b118 : PackedBox := ⟨⟨142592914154,144310901081⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e118 : MidExclWitness := ⟨⟨633777303902,634302668378⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok118 : middleExcludedW b118.view e118 = true := by decide +kernel
theorem c118 : Cover false b118 := .exclMid b118 e118 rfl ok118
def b120 : PackedBox := ⟨⟨142592914154,144310901081⟩,⟨481036337093,549755813875⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e120 : MidExclWitness := ⟨⟨634290526550,634803334278⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok120 : middleExcludedW b120.view e120 = true := by decide +kernel
theorem c120 : Cover false b120 := .exclMid b120 e120 rfl ok120
def b260 : PackedBox := ⟨⟨144310901081,147746874934⟩,⟨274877906750,412316860312⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e260 : MidExclWitness := ⟨⟨632650480770,633777303908⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok260 : middleExcludedW b260.view e260 = true := by decide +kernel
theorem c260 : Cover false b260 := .exclMid b260 e260 rfl ok260
def b263 : PackedBox := ⟨⟨144310901081,146028888007⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e263 : MidExclWitness := ⟨⟨632700338774,633263665323⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok263 : middleExcludedW b263.view e263 = true := by decide +kernel
theorem c263 : Cover false b263 := .exclMid b263 e263 rfl ok263
def b265 : PackedBox := ⟨⟨144310901081,146028888007⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e265 : MidExclWitness := ⟨⟨633226742418,633777303908⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok265 : middleExcludedW b265.view e265 = true := by decide +kernel
theorem c265 : Cover false b265 := .exclMid b265 e265 rfl ok265
def b267 : PackedBox := ⟨⟨144310901081,146028888007⟩,⟨343597383531,412316860312⟩,⟨(-164926744200),(-109951162800)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e267 : MidExclWitness := ⟨⟨633226742418,633777303908⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok267 : middleExcludedW b267.view e267 = true := by decide +kernel
theorem c267 : Cover false b267 := .exclMid b267 e267 rfl ok267
def b270 : PackedBox := ⟨⟨146028888007,147746874934⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e270 : MidExclWitness := ⟨⟨632650480770,633226742425⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok270 : middleExcludedW b270.view e270 = true := by decide +kernel
theorem c270 : Cover false b270 := .exclMid b270 e270 rfl ok270
def b272 : PackedBox := ⟨⟨146028888007,147746874934⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e272 : MidExclWitness := ⟨⟨633189380371,633752708832⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok272 : middleExcludedW b272.view e272 = true := by decide +kernel
theorem c272 : Cover false b272 := .exclMid b272 e272 rfl ok272
def b274 : PackedBox := ⟨⟨146028888007,147746874934⟩,⟨343597383531,412316860312⟩,⟨(-164926744200),(-109951162800)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e274 : MidExclWitness := ⟨⟨633189380371,633752708832⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok274 : middleExcludedW b274.view e274 = true := by decide +kernel
theorem c274 : Cover false b274 := .exclMid b274 e274 rfl ok274
def b277 : PackedBox := ⟨⟨144310901081,147746874934⟩,⟨274877906750,412316860312⟩,⟨(-109951162800),0⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e277 : MidExclWitness := ⟨⟨632650480770,633777303908⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok277 : middleExcludedW b277.view e277 = true := by decide +kernel
theorem c277 : Cover false b277 := .exclMid b277 e277 rfl ok277
def b282 : PackedBox := ⟨⟨144310901081,146028888007⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e282 : MidExclWitness := ⟨⟨632700338774,633263665323⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok282 : middleExcludedW b282.view e282 = true := by decide +kernel
theorem c282 : Cover false b282 := .exclMid b282 e282 rfl ok282
def b289 : PackedBox := ⟨⟨146028888007,147746874934⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e289 : MidExclWitness := ⟨⟨632650480770,633226742425⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok289 : middleExcludedW b289.view e289 = true := by decide +kernel
theorem c289 : Cover false b289 := .exclMid b289 e289 rfl ok289
def b297 : PackedBox := ⟨⟨144310901081,146028888007⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e297 : MidExclWitness := ⟨⟨633752708825,634290526556⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok297 : middleExcludedW b297.view e297 = true := by decide +kernel
theorem c297 : Cover false b297 := .exclMid b297 e297 rfl ok297
def b299 : PackedBox := ⟨⟨144310901081,146028888007⟩,⟨481036337093,549755813875⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e299 : MidExclWitness := ⟨⟨634278239081,634803334278⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok299 : middleExcludedW b299.view e299 = true := by decide +kernel
theorem c299 : Cover false b299 := .exclMid b299 e299 rfl ok299
def b302 : PackedBox := ⟨⟨146028888007,147746874934⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e302 : MidExclWitness := ⟨⟨633727821711,634278239088⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok302 : middleExcludedW b302.view e302 = true := by decide +kernel
theorem c302 : Cover false b302 := .exclMid b302 e302 rfl ok302
def b315 : PackedBox := ⟨⟨147746874934,151182848787⟩,⟨274877906750,412316860312⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e315 : MidExclWitness := ⟨⟨632549003224,633727821718⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok315 : middleExcludedW b315.view e315 = true := by decide +kernel
theorem c315 : Cover false b315 := .exclMid b315 e315 rfl ok315
def b318 : PackedBox := ⟨⟨147746874934,149464861860⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e318 : MidExclWitness := ⟨⟨632600035634,633189380378⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok318 : middleExcludedW b318.view e318 = true := by decide +kernel
theorem c318 : Cover false b318 := .exclMid b318 e318 rfl ok318
def b320 : PackedBox := ⟨⟨147746874934,149464861860⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e320 : MidExclWitness := ⟨⟨633151579098,633727821718⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok320 : middleExcludedW b320.view e320 = true := by decide +kernel
theorem c320 : Cover false b320 := .exclMid b320 e320 rfl ok320
def b323 : PackedBox := ⟨⟨149464861860,151182848787⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e323 : MidExclWitness := ⟨⟨632549003224,633151579104⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok323 : middleExcludedW b323.view e323 = true := by decide +kernel
theorem c323 : Cover false b323 := .exclMid b323 e323 rfl ok323
def b325 : PackedBox := ⟨⟨149464861860,151182848787⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e325 : MidExclWitness := ⟨⟨633113338518,633702642532⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok325 : middleExcludedW b325.view e325 = true := by decide +kernel
theorem c325 : Cover false b325 := .exclMid b325 e325 rfl ok325
def b328 : PackedBox := ⟨⟨147746874934,151182848787⟩,⟨274877906750,412316860312⟩,⟨(-109951162800),0⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e328 : MidExclWitness := ⟨⟨632549003224,633727821718⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok328 : middleExcludedW b328.view e328 = true := by decide +kernel
theorem c328 : Cover false b328 := .exclMid b328 e328 rfl ok328
def b333 : PackedBox := ⟨⟨147746874934,149464861860⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e333 : MidExclWitness := ⟨⟨632600035634,633189380378⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok333 : middleExcludedW b333.view e333 = true := by decide +kernel
theorem c333 : Cover false b333 := .exclMid b333 e333 rfl ok333
def b340 : PackedBox := ⟨⟨149464861860,151182848787⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e340 : MidExclWitness := ⟨⟨632549003224,633151579104⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok340 : middleExcludedW b340.view e340 = true := by decide +kernel
theorem c340 : Cover false b340 := .exclMid b340 e340 rfl ok340
def b348 : PackedBox := ⟨⟨147746874934,149464861860⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e348 : MidExclWitness := ⟨⟨633702642525,634265805963⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok348 : middleExcludedW b348.view e348 = true := by decide +kernel
theorem c348 : Cover false b348 := .exclMid b348 e348 rfl ok348
def b351 : PackedBox := ⟨⟨149464861860,151182848787⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e351 : MidExclWitness := ⟨⟨633677171232,634253227174⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok351 : middleExcludedW b351.view e351 = true := by decide +kernel
theorem c351 : Cover false b351 := .exclMid b351 e351 rfl ok351
def b472 : PackedBox := ⟨⟨151182848787,154618822640⟩,⟨274877906750,412316860312⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e472 : MidExclWitness := ⟨⟨632445176012,633677171239⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok472 : middleExcludedW b472.view e472 = true := by decide +kernel
theorem c472 : Cover false b472 := .exclMid b472 e472 rfl ok472
def b475 : PackedBox := ⟨⟨151182848787,152900835713⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e475 : MidExclWitness := ⟨⟨632497383398,633113338525⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok475 : middleExcludedW b475.view e475 = true := by decide +kernel
theorem c475 : Cover false b475 := .exclMid b475 e475 rfl ok475
def b477 : PackedBox := ⟨⟨151182848787,152900835713⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e477 : MidExclWitness := ⟨⟨633074658555,633677171239⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok477 : middleExcludedW b477.view e477 = true := by decide +kernel
theorem c477 : Cover false b477 := .exclMid b477 e477 rfl ok477
def b480 : PackedBox := ⟨⟨152900835713,154618822640⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e480 : MidExclWitness := ⟨⟨632445176012,633074658561⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok480 : middleExcludedW b480.view e480 = true := by decide +kernel
theorem c480 : Cover false b480 := .exclMid b480 e480 rfl ok480
def b482 : PackedBox := ⟨⟨152900835713,154618822640⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e482 : MidExclWitness := ⟨⟨633035539125,633651407804⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok482 : middleExcludedW b482.view e482 = true := by decide +kernel
theorem c482 : Cover false b482 := .exclMid b482 e482 rfl ok482
def b485 : PackedBox := ⟨⟨151182848787,154618822640⟩,⟨274877906750,412316860312⟩,⟨(-109951162800),0⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e485 : MidExclWitness := ⟨⟨632445176012,633677171239⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok485 : middleExcludedW b485.view e485 = true := by decide +kernel
theorem c485 : Cover false b485 := .exclMid b485 e485 rfl ok485
def b490 : PackedBox := ⟨⟨151182848787,152900835713⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e490 : MidExclWitness := ⟨⟨632497383398,633113338525⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok490 : middleExcludedW b490.view e490 = true := by decide +kernel
theorem c490 : Cover false b490 := .exclMid b490 e490 rfl ok490
def b497 : PackedBox := ⟨⟨152900835713,154618822640⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e497 : MidExclWitness := ⟨⟨632445176012,633074658561⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok497 : middleExcludedW b497.view e497 = true := by decide +kernel
theorem c497 : Cover false b497 := .exclMid b497 e497 rfl ok497
def b505 : PackedBox := ⟨⟨151182848787,152900835713⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e505 : MidExclWitness := ⟨⟨633651407797,634240502711⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok505 : middleExcludedW b505.view e505 = true := by decide +kernel
theorem c505 : Cover false b505 := .exclMid b505 e505 rfl ok505
def b508 : PackedBox := ⟨⟨152900835713,154618822640⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e508 : MidExclWitness := ⟨⟨633625352185,634227632567⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok508 : middleExcludedW b508.view e508 = true := by decide +kernel
theorem c508 : Cover false b508 := .exclMid b508 e508 rfl ok508
def b521 : PackedBox := ⟨⟨154618822640,158054796493⟩,⟨274877906750,412316860312⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e521 : MidExclWitness := ⟨⟨632338997978,633625352192⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok521 : middleExcludedW b521.view e521 = true := by decide +kernel
theorem c521 : Cover false b521 := .exclMid b521 e521 rfl ok521
def b524 : PackedBox := ⟨⟨154618822640,156336809566⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e524 : MidExclWitness := ⟨⟨632392380921,633035539132⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok524 : middleExcludedW b524.view e524 = true := by decide +kernel
theorem c524 : Cover false b524 := .exclMid b524 e524 rfl ok524
def b526 : PackedBox := ⟨⟨154618822640,156336809566⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e526 : MidExclWitness := ⟨⟨632995980150,633625352192⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok526 : middleExcludedW b526.view e526 = true := by decide +kernel
theorem c526 : Cover false b526 := .exclMid b526 e526 rfl ok526
end Sphere.Proofs.M721Work.TickForce.FastCover.Mid1
