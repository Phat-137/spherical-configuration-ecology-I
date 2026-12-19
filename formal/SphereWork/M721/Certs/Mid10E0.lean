import SphereWork.M721.FastCover

namespace Sphere.Proofs.M721Work.TickForce.FastCover.Mid10
open Sphere.Proofs.M721Work.TickForce HintedCover

def b6 : PackedBox := ⟨⟨384829069450,412316860500⟩,⟨274877906750,412316860312⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e6 : MidExclWitness := ⟨⟨617838671498,627470664600⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok6 : middleExcludedW b6.view e6 = true := by decide +kernel
theorem c6 : Cover false b6 := .exclMid b6 e6 rfl ok6
def b9 : PackedBox := ⟨⟨384829069450,398572964975⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e9 : MidExclWitness := ⟨⟨618965041121,623772006252⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok9 : middleExcludedW b9.view e9 = true := by decide +kernel
theorem c9 : Cover false b9 := .exclMid b9 e9 rfl ok9
def b12 : PackedBox := ⟨⟨384829069450,398572964975⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e12 : MidExclWitness := ⟨⟨622962366356,627470664600⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok12 : middleExcludedW b12.view e12 = true := by decide +kernel
theorem c12 : Cover false b12 := .exclMid b12 e12 rfl ok12
def b16 : PackedBox := ⟨⟨391701017212,398572964975⟩,⟨343597383531,377957121921⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-54975581400),0⟩⟩
private def e16 : MidExclWitness := ⟨⟨622962366356,625290795500⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok16 : middleExcludedW b16.view e16 = true := by decide +kernel
theorem c16 : Cover false b16 := .exclMid b16 e16 rfl ok16
def b19 : PackedBox := ⟨⟨384829069450,398572964975⟩,⟨343597383531,412316860312⟩,⟨(-164926744200),(-109951162800)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e19 : MidExclWitness := ⟨⟨622962366356,627470664600⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok19 : middleExcludedW b19.view e19 = true := by decide +kernel
theorem c19 : Cover false b19 := .exclMid b19 e19 rfl ok19
def b24 : PackedBox := ⟨⟨398572964975,412316860500⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e24 : MidExclWitness := ⟨⟨617838671498,622962366388⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok24 : middleExcludedW b24.view e24 = true := by decide +kernel
theorem c24 : Cover false b24 := .exclMid b24 e24 rfl ok24
def b27 : PackedBox := ⟨⟨398572964975,412316860500⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e27 : MidExclWitness := ⟨⟨622123208293,626934205242⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok27 : middleExcludedW b27.view e27 = true := by decide +kernel
theorem c27 : Cover false b27 := .exclMid b27 e27 rfl ok27
def b30 : PackedBox := ⟨⟨398572964975,405444912737⟩,⟨343597383531,377957121921⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-54975581400),0⟩⟩
private def e30 : MidExclWitness := ⟨⟨622546484461,624951441168⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok30 : middleExcludedW b30.view e30 = true := by decide +kernel
theorem c30 : Cover false b30 := .exclMid b30 e30 rfl ok30
def b33 : PackedBox := ⟨⟨405444912737,412316860500⟩,⟨343597383531,377957121921⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-54975581400),0⟩⟩
private def e33 : MidExclWitness := ⟨⟨622123208293,624605995810⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok33 : middleExcludedW b33.view e33 = true := by decide +kernel
theorem c33 : Cover false b33 := .exclMid b33 e33 rfl ok33
def b35 : PackedBox := ⟨⟨405444912737,412316860500⟩,⟨377957121921,412316860312⟩,⟨(-219902325600),(-192414534900)⟩,⟨(-54975581400),0⟩⟩
private def e35 : MidExclWitness := ⟨⟨624254449281,626658738588⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok35 : middleExcludedW b35.view e35 = true := by decide +kernel
theorem c35 : Cover false b35 := .exclMid b35 e35 rfl ok35
def b38 : PackedBox := ⟨⟨398572964975,412316860500⟩,⟨343597383531,412316860312⟩,⟨(-164926744200),(-109951162800)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e38 : MidExclWitness := ⟨⟨622123208293,626934205242⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok38 : middleExcludedW b38.view e38 = true := by decide +kernel
theorem c38 : Cover false b38 := .exclMid b38 e38 rfl ok38
def b45 : PackedBox := ⟨⟨384829069450,412316860500⟩,⟨274877906750,412316860312⟩,⟨(-109951162800),0⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e45 : MidExclWitness := ⟨⟨617838671498,627470664600⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok45 : middleExcludedW b45.view e45 = true := by decide +kernel
theorem c45 : Cover false b45 := .exclMid b45 e45 rfl ok45
def b50 : PackedBox := ⟨⟨384829069450,398572964975⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e50 : MidExclWitness := ⟨⟨618965041121,623772006252⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok50 : middleExcludedW b50.view e50 = true := by decide +kernel
theorem c50 : Cover false b50 := .exclMid b50 e50 rfl ok50
def b55 : PackedBox := ⟨⟨384829069450,398572964975⟩,⟨274877906750,343597383531⟩,⟨(-54975581400),0⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e55 : MidExclWitness := ⟨⟨618965041121,623772006252⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok55 : middleExcludedW b55.view e55 = true := by decide +kernel
theorem c55 : Cover false b55 := .exclMid b55 e55 rfl ok55
def b71 : PackedBox := ⟨⟨398572964975,412316860500⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e71 : MidExclWitness := ⟨⟨617838671498,622962366388⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok71 : middleExcludedW b71.view e71 = true := by decide +kernel
theorem c71 : Cover false b71 := .exclMid b71 e71 rfl ok71
def b74 : PackedBox := ⟨⟨398572964975,405444912737⟩,⟨274877906750,309237645140⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-54975581400),0⟩⟩
private def e74 : MidExclWitness := ⟨⟨618406885490,620966920256⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok74 : middleExcludedW b74.view e74 = true := by decide +kernel
theorem c74 : Cover false b74 := .exclMid b74 e74 rfl ok74
def b77 : PackedBox := ⟨⟨405444912737,412316860500⟩,⟨274877906750,309237645140⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-54975581400),0⟩⟩
private def e77 : MidExclWitness := ⟨⟨617838671498,620480137240⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok77 : middleExcludedW b77.view e77 = true := by decide +kernel
theorem c77 : Cover false b77 := .exclMid b77 e77 rfl ok77
def b80 : PackedBox := ⟨⟨398572964975,412316860500⟩,⟨274877906750,343597383531⟩,⟨(-54975581400),0⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e80 : MidExclWitness := ⟨⟨617838671498,622962366388⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok80 : middleExcludedW b80.view e80 = true := by decide +kernel
theorem c80 : Cover false b80 := .exclMid b80 e80 rfl ok80
def b88 : PackedBox := ⟨⟨398572964975,405444912737⟩,⟨343597383531,377957121921⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e88 : MidExclWitness := ⟨⟨622546484461,624951441168⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok88 : middleExcludedW b88.view e88 = true := by decide +kernel
theorem c88 : Cover false b88 := .exclMid b88 e88 rfl ok88
def b91 : PackedBox := ⟨⟨405444912737,412316860500⟩,⟨343597383531,377957121921⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e91 : MidExclWitness := ⟨⟨622123208293,624605995810⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok91 : middleExcludedW b91.view e91 = true := by decide +kernel
theorem c91 : Cover false b91 := .exclMid b91 e91 rfl ok91
def b105 : PackedBox := ⟨⟨384829069450,398572964975⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e105 : MidExclWitness := ⟨⟨626934205210,631147648402⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok105 : middleExcludedW b105.view e105 = true := by decide +kernel
theorem c105 : Cover false b105 := .exclMid b105 e105 rfl ok105
def b107 : PackedBox := ⟨⟨384829069450,398572964975⟩,⟨481036337093,549755813875⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e107 : MidExclWitness := ⟨⟨630881039046,634803334296⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok107 : middleExcludedW b107.view e107 = true := by decide +kernel
theorem c107 : Cover false b107 := .exclMid b107 e107 rfl ok107
def b109 : PackedBox := ⟨⟨384829069450,398572964975⟩,⟨481036337093,549755813875⟩,⟨(-164926744200),(-109951162800)⟩,⟨(-219902325600),(-164926744200)⟩⟩
private def e109 : MidExclWitness := ⟨⟨630881039046,634803334296⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok109 : middleExcludedW b109.view e109 = true := by decide +kernel
theorem c109 : Cover false b109 := .exclMid b109 e109 rfl ok109
def b112 : PackedBox := ⟨⟨398572964975,412316860500⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e112 : MidExclWitness := ⟨⟨626378438802,630881039077⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok112 : middleExcludedW b112.view e112 = true := by decide +kernel
theorem c112 : Cover false b112 := .exclMid b112 e112 rfl ok112
def b114 : PackedBox := ⟨⟨398572964975,412316860500⟩,⟨481036337093,549755813875⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e114 : MidExclWitness := ⟨⟨630604956287,634803334298⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok114 : middleExcludedW b114.view e114 = true := by decide +kernel
theorem c114 : Cover false b114 := .exclMid b114 e114 rfl ok114
def b116 : PackedBox := ⟨⟨398572964975,412316860500⟩,⟨481036337093,549755813875⟩,⟨(-164926744200),(-109951162800)⟩,⟨(-219902325600),(-164926744200)⟩⟩
private def e116 : MidExclWitness := ⟨⟨630604956287,634803334298⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok116 : middleExcludedW b116.view e116 = true := by decide +kernel
theorem c116 : Cover false b116 := .exclMid b116 e116 rfl ok116
def b125 : PackedBox := ⟨⟨384829069450,391701017212⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e125 : MidExclWitness := ⟨⟨627204845132,631147648402⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok125 : middleExcludedW b125.view e125 = true := by decide +kernel
theorem c125 : Cover false b125 := .exclMid b125 e125 rfl ok125
def b143 : PackedBox := ⟨⟨398572964975,405444912737⟩,⟨412316860312,446676598702⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e143 : MidExclWitness := ⟨⟨626658738556,628910718294⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok143 : middleExcludedW b143.view e143 = true := by decide +kernel
theorem c143 : Cover false b143 := .exclMid b143 e143 rfl ok143
def b146 : PackedBox := ⟨⟨405444912737,412316860500⟩,⟨412316860312,446676598702⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e146 : MidExclWitness := ⟨⟨626378438802,628704779126⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok146 : middleExcludedW b146.view e146 = true := by decide +kernel
theorem c146 : Cover false b146 := .exclMid b146 e146 rfl ok146
def b170 : PackedBox := ⟨⟨384829069450,398572964975⟩,⟨412316860312,481036337093⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-219902325600),(-164926744200)⟩⟩
private def e170 : MidExclWitness := ⟨⟨626934205210,631147648402⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok170 : middleExcludedW b170.view e170 = true := by decide +kernel
theorem c170 : Cover false b170 := .exclMid b170 e170 rfl ok170
def b175 : PackedBox := ⟨⟨384829069450,398572964975⟩,⟨412316860312,481036337093⟩,⟨(-54975581400),0⟩,⟨(-219902325600),(-164926744200)⟩⟩
private def e175 : MidExclWitness := ⟨⟨626934205210,631147648402⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok175 : middleExcludedW b175.view e175 = true := by decide +kernel
theorem c175 : Cover false b175 := .exclMid b175 e175 rfl ok175
def b179 : PackedBox := ⟨⟨384829069450,398572964975⟩,⟨481036337093,549755813875⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-219902325600),(-164926744200)⟩⟩
private def e179 : MidExclWitness := ⟨⟨630881039046,634803334296⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok179 : middleExcludedW b179.view e179 = true := by decide +kernel
theorem c179 : Cover false b179 := .exclMid b179 e179 rfl ok179
def b185 : PackedBox := ⟨⟨398572964975,412316860500⟩,⟨412316860312,481036337093⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-219902325600),(-164926744200)⟩⟩
private def e185 : MidExclWitness := ⟨⟨626378438802,630881039077⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok185 : middleExcludedW b185.view e185 = true := by decide +kernel
theorem c185 : Cover false b185 := .exclMid b185 e185 rfl ok185
def b189 : PackedBox := ⟨⟨405444912737,412316860500⟩,⟨412316860312,446676598702⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-164926744200),(-109951162800)⟩⟩
private def e189 : MidExclWitness := ⟨⟨626378438802,628704779126⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok189 : middleExcludedW b189.view e189 = true := by decide +kernel
theorem c189 : Cover false b189 := .exclMid b189 e189 rfl ok189
def b192 : PackedBox := ⟨⟨398572964975,412316860500⟩,⟨412316860312,481036337093⟩,⟨(-54975581400),0⟩,⟨(-219902325600),(-164926744200)⟩⟩
private def e192 : MidExclWitness := ⟨⟨626378438802,630881039077⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok192 : middleExcludedW b192.view e192 = true := by decide +kernel
theorem c192 : Cover false b192 := .exclMid b192 e192 rfl ok192
def b196 : PackedBox := ⟨⟨398572964975,412316860500⟩,⟨481036337093,549755813875⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-219902325600),(-164926744200)⟩⟩
private def e196 : MidExclWitness := ⟨⟨630604956287,634803334298⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok196 : middleExcludedW b196.view e196 = true := by decide +kernel
theorem c196 : Cover false b196 := .exclMid b196 e196 rfl ok196
def b225 : PackedBox := ⟨⟨384829069450,391701017212⟩,⟨274877906750,309237645140⟩,⟨(-219902325600),(-164926744200)⟩,⟨0,54975581400⟩⟩
private def e225 : MidExclWitness := ⟨⟨619513165575,621914428364⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok225 : middleExcludedW b225.view e225 = true := by decide +kernel
theorem c225 : Cover false b225 := .exclMid b225 e225 rfl ok225
def b228 : PackedBox := ⟨⟨391701017212,398572964975⟩,⟨274877906750,309237645140⟩,⟨(-219902325600),(-164926744200)⟩,⟨0,54975581400⟩⟩
private def e228 : MidExclWitness := ⟨⟨618965041121,621445010615⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok228 : middleExcludedW b228.view e228 = true := by decide +kernel
theorem c228 : Cover false b228 := .exclMid b228 e228 rfl ok228
def b252 : PackedBox := ⟨⟨398572964975,405444912737⟩,⟨274877906750,309237645140⟩,⟨(-219902325600),(-164926744200)⟩,⟨0,54975581400⟩⟩
private def e252 : MidExclWitness := ⟨⟨618406885490,620966920256⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok252 : middleExcludedW b252.view e252 = true := by decide +kernel
theorem c252 : Cover false b252 := .exclMid b252 e252 rfl ok252
def b257 : PackedBox := ⟨⟨405444912737,412316860500⟩,⟨274877906750,309237645140⟩,⟨(-219902325600),(-164926744200)⟩,⟨0,54975581400⟩⟩
private def e257 : MidExclWitness := ⟨⟨617838671498,620480137240⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok257 : middleExcludedW b257.view e257 = true := by decide +kernel
theorem c257 : Cover false b257 := .exclMid b257 e257 rfl ok257
def b260 : PackedBox := ⟨⟨405444912737,412316860500⟩,⟨309237645140,343597383531⟩,⟨(-219902325600),(-192414534900)⟩,⟨0,27487790700⟩⟩
private def e260 : MidExclWitness := ⟨⟨619984641058,622546484494⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok260 : middleExcludedW b260.view e260 = true := by decide +kernel
theorem c260 : Cover false b260 := .exclMid b260 e260 rfl ok260
def b276 : PackedBox := ⟨⟨405444912737,412316860500⟩,⟨274877906750,309237645140⟩,⟨(-164926744200),(-137438953500)⟩,⟨0,27487790700⟩⟩
private def e276 : MidExclWitness := ⟨⟨617838671498,620480137240⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok276 : middleExcludedW b276.view e276 = true := by decide +kernel
theorem c276 : Cover false b276 := .exclMid b276 e276 rfl ok276
def b299 : PackedBox := ⟨⟨384829069450,398572964975⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-164926744200)⟩,⟨164926744200,219902325600⟩⟩
private def e299 : MidExclWitness := ⟨⟨618965041121,623772006252⟩,⟨1099131843589,1099181587317⟩,⟨1098918157305,1098995896002⟩,⟨1097672251225,1097913309989⟩⟩
private theorem ok299 : middleExcludedW b299.view e299 = true := by decide +kernel
theorem c299 : Cover false b299 := .exclMid b299 e299 rfl ok299
def b308 : PackedBox := ⟨⟨398572964975,412316860500⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-164926744200)⟩,⟨164926744200,219902325600⟩⟩
private def e308 : MidExclWitness := ⟨⟨617838671498,622962366388⟩,⟨1099076676306,1099131843591⟩,⟨1098831940445,1098918157307⟩,⟨1097404860668,1097672251230⟩⟩
private theorem ok308 : middleExcludedW b308.view e308 = true := by decide +kernel
theorem c308 : Cover false b308 := .exclMid b308 e308 rfl ok308
def b379 : PackedBox := ⟨⟨384829069450,398572964975⟩,⟨274877906750,343597383531⟩,⟨0,109951162800⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e379 : MidExclWitness := ⟨⟨618965041121,623772006252⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok379 : middleExcludedW b379.view e379 = true := by decide +kernel
theorem c379 : Cover false b379 := .exclMid b379 e379 rfl ok379
def b382 : PackedBox := ⟨⟨384829069450,398572964975⟩,⟨343597383531,412316860312⟩,⟨0,54975581400⟩,⟨(-219902325600),(-164926744200)⟩⟩
private def e382 : MidExclWitness := ⟨⟨622962366356,627470664600⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok382 : middleExcludedW b382.view e382 = true := by decide +kernel
theorem c382 : Cover false b382 := .exclMid b382 e382 rfl ok382
def b385 : PackedBox := ⟨⟨384829069450,398572964975⟩,⟨343597383531,412316860312⟩,⟨54975581400,109951162800⟩,⟨(-219902325600),(-164926744200)⟩⟩
private def e385 : MidExclWitness := ⟨⟨622962366356,627470664600⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok385 : middleExcludedW b385.view e385 = true := by decide +kernel
theorem c385 : Cover false b385 := .exclMid b385 e385 rfl ok385
def b388 : PackedBox := ⟨⟨398572964975,412316860500⟩,⟨274877906750,343597383531⟩,⟨0,109951162800⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e388 : MidExclWitness := ⟨⟨617838671498,622962366388⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok388 : middleExcludedW b388.view e388 = true := by decide +kernel
theorem c388 : Cover false b388 := .exclMid b388 e388 rfl ok388
def b391 : PackedBox := ⟨⟨398572964975,412316860500⟩,⟨343597383531,412316860312⟩,⟨0,54975581400⟩,⟨(-219902325600),(-164926744200)⟩⟩
private def e391 : MidExclWitness := ⟨⟨622123208293,626934205242⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok391 : middleExcludedW b391.view e391 = true := by decide +kernel
theorem c391 : Cover false b391 := .exclMid b391 e391 rfl ok391
def b394 : PackedBox := ⟨⟨398572964975,412316860500⟩,⟨343597383531,412316860312⟩,⟨54975581400,109951162800⟩,⟨(-219902325600),(-164926744200)⟩⟩
private def e394 : MidExclWitness := ⟨⟨622123208293,626934205242⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok394 : middleExcludedW b394.view e394 = true := by decide +kernel
theorem c394 : Cover false b394 := .exclMid b394 e394 rfl ok394
def b424 : PackedBox := ⟨⟨384829069450,398572964975⟩,⟨274877906750,343597383531⟩,⟨109951162800,164926744200⟩,⟨(-219902325600),(-164926744200)⟩⟩
private def e424 : MidExclWitness := ⟨⟨618965041121,623772006252⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok424 : middleExcludedW b424.view e424 = true := by decide +kernel
theorem c424 : Cover false b424 := .exclMid b424 e424 rfl ok424
def b427 : PackedBox := ⟨⟨384829069450,398572964975⟩,⟨274877906750,343597383531⟩,⟨164926744200,219902325600⟩,⟨(-219902325600),(-164926744200)⟩⟩
private def e427 : MidExclWitness := ⟨⟨618965041121,623772006252⟩,⟨1099131843589,1099181587317⟩,⟨1098918157305,1098995896002⟩,⟨1097672251225,1097913309989⟩⟩
private theorem ok427 : middleExcludedW b427.view e427 = true := by decide +kernel
theorem c427 : Cover false b427 := .exclMid b427 e427 rfl ok427
def b433 : PackedBox := ⟨⟨398572964975,412316860500⟩,⟨274877906750,343597383531⟩,⟨109951162800,164926744200⟩,⟨(-219902325600),(-164926744200)⟩⟩
private def e433 : MidExclWitness := ⟨⟨617838671498,622962366388⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok433 : middleExcludedW b433.view e433 = true := by decide +kernel
theorem c433 : Cover false b433 := .exclMid b433 e433 rfl ok433
def b436 : PackedBox := ⟨⟨398572964975,412316860500⟩,⟨274877906750,343597383531⟩,⟨164926744200,219902325600⟩,⟨(-219902325600),(-164926744200)⟩⟩
private def e436 : MidExclWitness := ⟨⟨617838671498,622962366388⟩,⟨1099076676306,1099131843591⟩,⟨1098831940445,1098918157307⟩,⟨1097404860668,1097672251230⟩⟩
private theorem ok436 : middleExcludedW b436.view e436 = true := by decide +kernel
theorem c436 : Cover false b436 := .exclMid b436 e436 rfl ok436
def b529 : PackedBox := ⟨⟨384829069450,398572964975⟩,⟨549755813875,618475290656⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-219902325600),(-164926744200)⟩⟩
private def e529 : MidExclWitness := ⟨⟨634803334265,638701542976⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok529 : middleExcludedW b529.view e529 = true := by decide +kernel
theorem c529 : Cover false b529 := .exclMid b529 e529 rfl ok529
def b542 : PackedBox := ⟨⟨398572964975,412316860500⟩,⟨549755813875,618475290656⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-219902325600),(-164926744200)⟩⟩
private def e542 : MidExclWitness := ⟨⟨634803334265,638974127438⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok542 : middleExcludedW b542.view e542 = true := by decide +kernel
theorem c542 : Cover false b542 := .exclMid b542 e542 rfl ok542
def b642 : PackedBox := ⟨⟨384829069450,398572964975⟩,⟨755914244218,824633721000⟩,⟨(-109951162800),0⟩,⟨109951162800,219902325600⟩⟩
private def e642 : MidExclWitness := ⟨⟨645646211670,650255968291⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok642 : middleExcludedW b642.view e642 = true := by decide +kernel
theorem c642 : Cover false b642 := .exclMid b642 e642 rfl ok642
def b648 : PackedBox := ⟨⟨398572964975,412316860500⟩,⟨687194767437,755914244218⟩,⟨(-54975581400),0⟩,⟨164926744200,219902325600⟩⟩
private def e648 : MidExclWitness := ⟨⟨642576103451,647235088768⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok648 : middleExcludedW b648.view e648 = true := by decide +kernel
theorem c648 : Cover false b648 := .exclMid b648 e648 rfl ok648
def b649 : PackedBox := ⟨⟨398572964975,412316860500⟩,⟨755914244218,824633721000⟩,⟨(-109951162800),0⟩,⟨109951162800,219902325600⟩⟩
private def e649 : MidExclWitness := ⟨⟨646427441012,651326279550⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok649 : middleExcludedW b649.view e649 = true := by decide +kernel
theorem c649 : Cover false b649 := .exclMid b649 e649 rfl ok649
def b696 : PackedBox := ⟨⟨398572964975,412316860500⟩,⟨618475290656,687194767437⟩,⟨54975581400,109951162800⟩,⟨109951162800,219902325600⟩⟩
private def e696 : MidExclWitness := ⟨⟨638701542945,643117872426⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok696 : middleExcludedW b696.view e696 = true := by decide +kernel
theorem c696 : Cover false b696 := .exclMid b696 e696 rfl ok696
def b705 : PackedBox := ⟨⟨398572964975,412316860500⟩,⟨618475290656,687194767437⟩,⟨109951162800,219902325600⟩,⟨109951162800,219902325600⟩⟩
private def e705 : MidExclWitness := ⟨⟨638701542945,643117872426⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok705 : middleExcludedW b705.view e705 = true := by decide +kernel
theorem c705 : Cover false b705 := .exclMid b705 e705 rfl ok705
def b711 : PackedBox := ⟨⟨384829069450,412316860500⟩,⟨687194767437,824633721000⟩,⟨0,109951162800⟩,⟨109951162800,219902325600⟩⟩
private def e711 : MidExclWitness := ⟨⟨642052265392,651326279550⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok711 : middleExcludedW b711.view e711 = true := by decide +kernel
theorem c711 : Cover false b711 := .exclMid b711 e711 rfl ok711
def b716 : PackedBox := ⟨⟨384829069450,412316860500⟩,⟨687194767437,824633721000⟩,⟨109951162800,219902325600⟩,⟨109951162800,219902325600⟩⟩
private def e716 : MidExclWitness := ⟨⟨642052265392,651326279550⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok716 : middleExcludedW b716.view e716 = true := by decide +kernel
theorem c716 : Cover false b716 := .exclMid b716 e716 rfl ok716
end Sphere.Proofs.M721Work.TickForce.FastCover.Mid10
