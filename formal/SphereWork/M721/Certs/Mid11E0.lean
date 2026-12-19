import SphereWork.M721.FastCover

namespace Sphere.Proofs.M721Work.TickForce.FastCover.Mid11
open Sphere.Proofs.M721Work.TickForce HintedCover

def b6 : PackedBox := ⟨⟨412316860125,439804651200⟩,⟨274877906750,412316860312⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e6 : MidExclWitness := ⟨⟨615464667365,626378438851⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok6 : middleExcludedW b6.view e6 = true := by decide +kernel
theorem c6 : Cover false b6 := .exclMid b6 e6 rfl ok6
def b9 : PackedBox := ⟨⟨412316860125,426060755662⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e9 : MidExclWitness := ⟨⟨616671956747,622123208351⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok9 : middleExcludedW b9.view e9 = true := by decide +kernel
theorem c9 : Cover false b9 := .exclMid b9 e9 rfl ok9
def b12 : PackedBox := ⟨⟨412316860125,426060755662⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e12 : MidExclWitness := ⟨⟨621254412441,626378438851⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok12 : middleExcludedW b12.view e12 = true := by decide +kernel
theorem c12 : Cover false b12 := .exclMid b12 e12 rfl ok12
def b15 : PackedBox := ⟨⟨412316860125,419188807893⟩,⟨343597383531,377957121921⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-54975581400),0⟩⟩
private def e15 : MidExclWitness := ⟨⟨621692522772,624254449334⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok15 : middleExcludedW b15.view e15 = true := by decide +kernel
theorem c15 : Cover false b15 := .exclMid b15 e15 rfl ok15
def b17 : PackedBox := ⟨⟨412316860125,419188807893⟩,⟨377957121921,412316860312⟩,⟨(-219902325600),(-192414534900)⟩,⟨(-54975581400),0⟩⟩
private def e17 : MidExclWitness := ⟨⟨623896791351,626378438851⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok17 : middleExcludedW b17.view e17 = true := by decide +kernel
theorem c17 : Cover false b17 := .exclMid b17 e17 rfl ok17
def b20 : PackedBox := ⟨⟨419188807893,426060755662⟩,⟨343597383531,377957121921⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-54975581400),0⟩⟩
private def e20 : MidExclWitness := ⟨⟨621254412441,623896791385⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok20 : middleExcludedW b20.view e20 = true := by decide +kernel
theorem c20 : Cover false b20 := .exclMid b20 e20 rfl ok20
def b22 : PackedBox := ⟨⟨419188807893,426060755662⟩,⟨377957121921,412316860312⟩,⟨(-219902325600),(-192414534900)⟩,⟨(-54975581400),0⟩⟩
private def e22 : MidExclWitness := ⟨⟨623533011433,626093299508⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok22 : middleExcludedW b22.view e22 = true := by decide +kernel
theorem c22 : Cover false b22 := .exclMid b22 e22 rfl ok22
def b24 : PackedBox := ⟨⟨419188807893,426060755662⟩,⟨377957121921,412316860312⟩,⟨(-192414534900),(-164926744200)⟩,⟨(-54975581400),(-27487790700)⟩⟩
private def e24 : MidExclWitness := ⟨⟨623533011433,626093299508⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok24 : middleExcludedW b24.view e24 = true := by decide +kernel
theorem c24 : Cover false b24 := .exclMid b24 e24 rfl ok24
def b27 : PackedBox := ⟨⟨412316860125,426060755662⟩,⟨343597383531,412316860312⟩,⟨(-164926744200),(-109951162800)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e27 : MidExclWitness := ⟨⟨621254412441,626378438851⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok27 : middleExcludedW b27.view e27 = true := by decide +kernel
theorem c27 : Cover false b27 := .exclMid b27 e27 rfl ok27
def b32 : PackedBox := ⟨⟨412316860125,419188807893⟩,⟨343597383531,377957121921⟩,⟨(-164926744200),(-137438953500)⟩,⟨(-54975581400),(-27487790700)⟩⟩
private def e32 : MidExclWitness := ⟨⟨621692522772,624254449334⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok32 : middleExcludedW b32.view e32 = true := by decide +kernel
theorem c32 : Cover false b32 := .exclMid b32 e32 rfl ok32
def b39 : PackedBox := ⟨⟨419188807893,426060755662⟩,⟨343597383531,377957121921⟩,⟨(-164926744200),(-137438953500)⟩,⟨(-54975581400),(-27487790700)⟩⟩
private def e39 : MidExclWitness := ⟨⟨621254412441,623896791385⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok39 : middleExcludedW b39.view e39 = true := by decide +kernel
theorem c39 : Cover false b39 := .exclMid b39 e39 rfl ok39
def b42 : PackedBox := ⟨⟨419188807893,426060755662⟩,⟨343597383531,377957121921⟩,⟨(-137438953500),(-109951162800)⟩,⟨(-54975581400),(-27487790700)⟩⟩
private def e42 : MidExclWitness := ⟨⟨621254412441,623896791385⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok42 : middleExcludedW b42.view e42 = true := by decide +kernel
theorem c42 : Cover false b42 := .exclMid b42 e42 rfl ok42
def b46 : PackedBox := ⟨⟨426060755662,439804651200⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e46 : MidExclWitness := ⟨⟨615464667365,621254412477⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok46 : middleExcludedW b46.view e46 = true := by decide +kernel
theorem c46 : Cover false b46 := .exclMid b46 e46 rfl ok46
def b49 : PackedBox := ⟨⟨426060755662,439804651200⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e49 : MidExclWitness := ⟨⟨620355854231,625803313958⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok49 : middleExcludedW b49.view e49 = true := by decide +kernel
theorem c49 : Cover false b49 := .exclMid b49 e49 rfl ok49
def b52 : PackedBox := ⟨⟨426060755662,432932703431⟩,⟨343597383531,377957121921⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-54975581400),0⟩⟩
private def e52 : MidExclWitness := ⟨⟨620808861605,623533011468⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok52 : middleExcludedW b52.view e52 = true := by decide +kernel
theorem c52 : Cover false b52 := .exclMid b52 e52 rfl ok52
def b55 : PackedBox := ⟨⟨426060755662,432932703431⟩,⟨377957121921,412316860312⟩,⟨(-219902325600),(-192414534900)⟩,⟨(-54975581400),(-27487790700)⟩⟩
private def e55 : MidExclWitness := ⟨⟨623163098826,625803313958⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok55 : middleExcludedW b55.view e55 = true := by decide +kernel
theorem c55 : Cover false b55 := .exclMid b55 e55 rfl ok55
def b60 : PackedBox := ⟨⟨426060755662,432932703431⟩,⟨377957121921,412316860312⟩,⟨(-192414534900),(-164926744200)⟩,⟨(-54975581400),(-27487790700)⟩⟩
private def e60 : MidExclWitness := ⟨⟨623163098826,625803313958⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok60 : middleExcludedW b60.view e60 = true := by decide +kernel
theorem c60 : Cover false b60 := .exclMid b60 e60 rfl ok60
def b63 : PackedBox := ⟨⟨432932703431,439804651200⟩,⟨343597383531,377957121921⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-54975581400),0⟩⟩
private def e63 : MidExclWitness := ⟨⟨620355854231,623163098862⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok63 : middleExcludedW b63.view e63 = true := by decide +kernel
theorem c63 : Cover false b63 := .exclMid b63 e63 rfl ok63
def b66 : PackedBox := ⟨⟨432932703431,439804651200⟩,⟨377957121921,412316860312⟩,⟨(-219902325600),(-192414534900)⟩,⟨(-54975581400),(-27487790700)⟩⟩
private def e66 : MidExclWitness := ⟨⟨622787042601,625508475462⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok66 : middleExcludedW b66.view e66 = true := by decide +kernel
theorem c66 : Cover false b66 := .exclMid b66 e66 rfl ok66
def b71 : PackedBox := ⟨⟨432932703431,439804651200⟩,⟨377957121921,412316860312⟩,⟨(-192414534900),(-164926744200)⟩,⟨(-54975581400),(-27487790700)⟩⟩
private def e71 : MidExclWitness := ⟨⟨622787042601,625508475462⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok71 : middleExcludedW b71.view e71 = true := by decide +kernel
theorem c71 : Cover false b71 := .exclMid b71 e71 rfl ok71
def b76 : PackedBox := ⟨⟨426060755662,439804651200⟩,⟨343597383531,412316860312⟩,⟨(-164926744200),(-109951162800)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e76 : MidExclWitness := ⟨⟨620355854231,625803313958⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok76 : middleExcludedW b76.view e76 = true := by decide +kernel
theorem c76 : Cover false b76 := .exclMid b76 e76 rfl ok76
def b81 : PackedBox := ⟨⟨426060755662,432932703431⟩,⟨343597383531,377957121921⟩,⟨(-164926744200),(-137438953500)⟩,⟨(-54975581400),(-27487790700)⟩⟩
private def e81 : MidExclWitness := ⟨⟨620808861605,623533011468⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok81 : middleExcludedW b81.view e81 = true := by decide +kernel
theorem c81 : Cover false b81 := .exclMid b81 e81 rfl ok81
def b84 : PackedBox := ⟨⟨426060755662,432932703431⟩,⟨343597383531,377957121921⟩,⟨(-137438953500),(-109951162800)⟩,⟨(-54975581400),(-27487790700)⟩⟩
private def e84 : MidExclWitness := ⟨⟨620808861605,623533011468⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok84 : middleExcludedW b84.view e84 = true := by decide +kernel
theorem c84 : Cover false b84 := .exclMid b84 e84 rfl ok84
def b88 : PackedBox := ⟨⟨426060755662,432932703431⟩,⟨377957121921,412316860312⟩,⟨(-164926744200),(-137438953500)⟩,⟨(-54975581400),(-27487790700)⟩⟩
private def e88 : MidExclWitness := ⟨⟨623163098826,625803313958⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok88 : middleExcludedW b88.view e88 = true := by decide +kernel
theorem c88 : Cover false b88 := .exclMid b88 e88 rfl ok88
def b94 : PackedBox := ⟨⟨432932703431,439804651200⟩,⟨343597383531,377957121921⟩,⟨(-164926744200),(-137438953500)⟩,⟨(-54975581400),(-27487790700)⟩⟩
private def e94 : MidExclWitness := ⟨⟨620355854231,623163098862⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok94 : middleExcludedW b94.view e94 = true := by decide +kernel
theorem c94 : Cover false b94 := .exclMid b94 e94 rfl ok94
def b99 : PackedBox := ⟨⟨432932703431,439804651200⟩,⟨343597383531,377957121921⟩,⟨(-137438953500),(-109951162800)⟩,⟨(-54975581400),(-27487790700)⟩⟩
private def e99 : MidExclWitness := ⟨⟨620355854231,623163098862⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok99 : middleExcludedW b99.view e99 = true := by decide +kernel
theorem c99 : Cover false b99 := .exclMid b99 e99 rfl ok99
def b103 : PackedBox := ⟨⟨432932703431,439804651200⟩,⟨377957121921,412316860312⟩,⟨(-164926744200),(-137438953500)⟩,⟨(-54975581400),(-27487790700)⟩⟩
private def e103 : MidExclWitness := ⟨⟨622787042601,625508475462⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok103 : middleExcludedW b103.view e103 = true := by decide +kernel
theorem c103 : Cover false b103 := .exclMid b103 e103 rfl ok103
def b109 : PackedBox := ⟨⟨412316860125,439804651200⟩,⟨274877906750,412316860312⟩,⟨(-109951162800),0⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e109 : MidExclWitness := ⟨⟨615464667365,626378438851⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok109 : middleExcludedW b109.view e109 = true := by decide +kernel
theorem c109 : Cover false b109 := .exclMid b109 e109 rfl ok109
def b114 : PackedBox := ⟨⟨412316860125,426060755662⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e114 : MidExclWitness := ⟨⟨616671956747,622123208351⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok114 : middleExcludedW b114.view e114 = true := by decide +kernel
theorem c114 : Cover false b114 := .exclMid b114 e114 rfl ok114
def b117 : PackedBox := ⟨⟨412316860125,419188807893⟩,⟨274877906750,309237645140⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-54975581400),0⟩⟩
private def e117 : MidExclWitness := ⟨⟨617260371396,619984641119⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok117 : middleExcludedW b117.view e117 = true := by decide +kernel
theorem c117 : Cover false b117 := .exclMid b117 e117 rfl ok117
def b120 : PackedBox := ⟨⟨412316860125,419188807893⟩,⟨309237645140,343597383531⟩,⟨(-109951162800),(-82463372100)⟩,⟨(-54975581400),(-27487790700)⟩⟩
private def e120 : MidExclWitness := ⟨⟨619480410895,622123208351⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok120 : middleExcludedW b120.view e120 = true := by decide +kernel
theorem c120 : Cover false b120 := .exclMid b120 e120 rfl ok120
def b124 : PackedBox := ⟨⟨419188807893,426060755662⟩,⟨274877906750,309237645140⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-54975581400),0⟩⟩
private def e124 : MidExclWitness := ⟨⟨616671956747,619480410931⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok124 : middleExcludedW b124.view e124 = true := by decide +kernel
theorem c124 : Cover false b124 := .exclMid b124 e124 rfl ok124
def b127 : PackedBox := ⟨⟨419188807893,426060755662⟩,⟨309237645140,343597383531⟩,⟨(-109951162800),(-82463372100)⟩,⟨(-54975581400),(-27487790700)⟩⟩
private def e127 : MidExclWitness := ⟨⟨618967425321,621692522806⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok127 : middleExcludedW b127.view e127 = true := by decide +kernel
theorem c127 : Cover false b127 := .exclMid b127 e127 rfl ok127
def b130 : PackedBox := ⟨⟨419188807893,426060755662⟩,⟨309237645140,343597383531⟩,⟨(-82463372100),(-54975581400)⟩,⟨(-54975581400),(-27487790700)⟩⟩
private def e130 : MidExclWitness := ⟨⟨618967425321,621692522806⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok130 : middleExcludedW b130.view e130 = true := by decide +kernel
theorem c130 : Cover false b130 := .exclMid b130 e130 rfl ok130
def b133 : PackedBox := ⟨⟨412316860125,426060755662⟩,⟨274877906750,343597383531⟩,⟨(-54975581400),0⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e133 : MidExclWitness := ⟨⟨616671956747,622123208351⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok133 : middleExcludedW b133.view e133 = true := by decide +kernel
theorem c133 : Cover false b133 := .exclMid b133 e133 rfl ok133
def b143 : PackedBox := ⟨⟨419188807893,426060755662⟩,⟨274877906750,309237645140⟩,⟨(-54975581400),(-27487790700)⟩,⟨(-54975581400),(-27487790700)⟩⟩
private def e143 : MidExclWitness := ⟨⟨616671956747,619480410931⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok143 : middleExcludedW b143.view e143 = true := by decide +kernel
theorem c143 : Cover false b143 := .exclMid b143 e143 rfl ok143
def b151 : PackedBox := ⟨⟨412316860125,419188807893⟩,⟨343597383531,377957121921⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e151 : MidExclWitness := ⟨⟨621692522772,624254449334⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok151 : middleExcludedW b151.view e151 = true := by decide +kernel
theorem c151 : Cover false b151 := .exclMid b151 e151 rfl ok151
def b154 : PackedBox := ⟨⟨419188807893,426060755662⟩,⟨343597383531,377957121921⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e154 : MidExclWitness := ⟨⟨621254412441,623896791385⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok154 : middleExcludedW b154.view e154 = true := by decide +kernel
theorem c154 : Cover false b154 := .exclMid b154 e154 rfl ok154
def b156 : PackedBox := ⟨⟨419188807893,426060755662⟩,⟨377957121921,412316860312⟩,⟨(-109951162800),(-82463372100)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e156 : MidExclWitness := ⟨⟨623533011433,626093299508⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok156 : middleExcludedW b156.view e156 = true := by decide +kernel
theorem c156 : Cover false b156 := .exclMid b156 e156 rfl ok156
def b177 : PackedBox := ⟨⟨426060755662,439804651200⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e177 : MidExclWitness := ⟨⟨615464667365,621254412477⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok177 : middleExcludedW b177.view e177 = true := by decide +kernel
theorem c177 : Cover false b177 := .exclMid b177 e177 rfl ok177
def b180 : PackedBox := ⟨⟨426060755662,432932703431⟩,⟨274877906750,309237645140⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-54975581400),0⟩⟩
private def e180 : MidExclWitness := ⟨⟨616073398602,618967425356⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok180 : middleExcludedW b180.view e180 = true := by decide +kernel
theorem c180 : Cover false b180 := .exclMid b180 e180 rfl ok180
def b183 : PackedBox := ⟨⟨426060755662,432932703431⟩,⟨309237645140,343597383531⟩,⟨(-109951162800),(-82463372100)⟩,⟨(-54975581400),(-27487790700)⟩⟩
private def e183 : MidExclWitness := ⟨⟨618445662573,621254412477⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok183 : middleExcludedW b183.view e183 = true := by decide +kernel
theorem c183 : Cover false b183 := .exclMid b183 e183 rfl ok183
def b186 : PackedBox := ⟨⟨426060755662,432932703431⟩,⟨309237645140,343597383531⟩,⟨(-82463372100),(-54975581400)⟩,⟨(-54975581400),(-27487790700)⟩⟩
private def e186 : MidExclWitness := ⟨⟨618445662573,621254412477⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok186 : middleExcludedW b186.view e186 = true := by decide +kernel
theorem c186 : Cover false b186 := .exclMid b186 e186 rfl ok186
def b189 : PackedBox := ⟨⟨432932703431,439804651200⟩,⟨274877906750,309237645140⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-54975581400),0⟩⟩
private def e189 : MidExclWitness := ⟨⟨615464667365,618445662611⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok189 : middleExcludedW b189.view e189 = true := by decide +kernel
theorem c189 : Cover false b189 := .exclMid b189 e189 rfl ok189
def b192 : PackedBox := ⟨⟨432932703431,439804651200⟩,⟨309237645140,343597383531⟩,⟨(-109951162800),(-82463372100)⟩,⟨(-54975581400),(-27487790700)⟩⟩
private def e192 : MidExclWitness := ⟨⟨617915100420,620808861642⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok192 : middleExcludedW b192.view e192 = true := by decide +kernel
theorem c192 : Cover false b192 := .exclMid b192 e192 rfl ok192
def b197 : PackedBox := ⟨⟨432932703431,439804651200⟩,⟨309237645140,343597383531⟩,⟨(-82463372100),(-54975581400)⟩,⟨(-54975581400),(-27487790700)⟩⟩
private def e197 : MidExclWitness := ⟨⟨617915100420,620808861642⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok197 : middleExcludedW b197.view e197 = true := by decide +kernel
theorem c197 : Cover false b197 := .exclMid b197 e197 rfl ok197
def b200 : PackedBox := ⟨⟨426060755662,439804651200⟩,⟨274877906750,343597383531⟩,⟨(-54975581400),0⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e200 : MidExclWitness := ⟨⟨615464667365,621254412477⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok200 : middleExcludedW b200.view e200 = true := by decide +kernel
theorem c200 : Cover false b200 := .exclMid b200 e200 rfl ok200
def b205 : PackedBox := ⟨⟨426060755662,432932703431⟩,⟨274877906750,309237645140⟩,⟨(-54975581400),(-27487790700)⟩,⟨(-54975581400),(-27487790700)⟩⟩
private def e205 : MidExclWitness := ⟨⟨616073398602,618967425356⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok205 : middleExcludedW b205.view e205 = true := by decide +kernel
theorem c205 : Cover false b205 := .exclMid b205 e205 rfl ok205
def b208 : PackedBox := ⟨⟨426060755662,432932703431⟩,⟨274877906750,309237645140⟩,⟨(-27487790700),0⟩,⟨(-54975581400),(-27487790700)⟩⟩
private def e208 : MidExclWitness := ⟨⟨616073398602,618967425356⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok208 : middleExcludedW b208.view e208 = true := by decide +kernel
theorem c208 : Cover false b208 := .exclMid b208 e208 rfl ok208
def b214 : PackedBox := ⟨⟨432932703431,439804651200⟩,⟨274877906750,309237645140⟩,⟨(-54975581400),(-27487790700)⟩,⟨(-54975581400),(-27487790700)⟩⟩
private def e214 : MidExclWitness := ⟨⟨615464667365,618445662611⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok214 : middleExcludedW b214.view e214 = true := by decide +kernel
theorem c214 : Cover false b214 := .exclMid b214 e214 rfl ok214
def b217 : PackedBox := ⟨⟨432932703431,439804651200⟩,⟨274877906750,309237645140⟩,⟨(-27487790700),0⟩,⟨(-54975581400),(-27487790700)⟩⟩
private def e217 : MidExclWitness := ⟨⟨615464667365,618445662611⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok217 : middleExcludedW b217.view e217 = true := by decide +kernel
theorem c217 : Cover false b217 := .exclMid b217 e217 rfl ok217
def b228 : PackedBox := ⟨⟨426060755662,432932703431⟩,⟨343597383531,377957121921⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e228 : MidExclWitness := ⟨⟨620808861605,623533011468⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok228 : middleExcludedW b228.view e228 = true := by decide +kernel
theorem c228 : Cover false b228 := .exclMid b228 e228 rfl ok228
def b230 : PackedBox := ⟨⟨426060755662,432932703431⟩,⟨377957121921,412316860312⟩,⟨(-109951162800),(-82463372100)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e230 : MidExclWitness := ⟨⟨623163098826,625803313958⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok230 : middleExcludedW b230.view e230 = true := by decide +kernel
theorem c230 : Cover false b230 := .exclMid b230 e230 rfl ok230
def b232 : PackedBox := ⟨⟨426060755662,432932703431⟩,⟨377957121921,412316860312⟩,⟨(-82463372100),(-54975581400)⟩,⟨(-109951162800),(-82463372100)⟩⟩
private def e232 : MidExclWitness := ⟨⟨623163098826,625803313958⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok232 : middleExcludedW b232.view e232 = true := by decide +kernel
theorem c232 : Cover false b232 := .exclMid b232 e232 rfl ok232
def b235 : PackedBox := ⟨⟨432932703431,439804651200⟩,⟨343597383531,377957121921⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e235 : MidExclWitness := ⟨⟨620355854231,623163098862⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok235 : middleExcludedW b235.view e235 = true := by decide +kernel
theorem c235 : Cover false b235 := .exclMid b235 e235 rfl ok235
def b237 : PackedBox := ⟨⟨432932703431,439804651200⟩,⟨377957121921,412316860312⟩,⟨(-109951162800),(-82463372100)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e237 : MidExclWitness := ⟨⟨622787042601,625508475462⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok237 : middleExcludedW b237.view e237 = true := by decide +kernel
theorem c237 : Cover false b237 := .exclMid b237 e237 rfl ok237
def b239 : PackedBox := ⟨⟨432932703431,439804651200⟩,⟨377957121921,412316860312⟩,⟨(-82463372100),(-54975581400)⟩,⟨(-109951162800),(-82463372100)⟩⟩
private def e239 : MidExclWitness := ⟨⟨622787042601,625508475462⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok239 : middleExcludedW b239.view e239 = true := by decide +kernel
theorem c239 : Cover false b239 := .exclMid b239 e239 rfl ok239
def b261 : PackedBox := ⟨⟨426060755662,432932703431⟩,⟨343597383531,377957121921⟩,⟨(-54975581400),(-27487790700)⟩,⟨(-109951162800),(-82463372100)⟩⟩
private def e261 : MidExclWitness := ⟨⟨620808861605,623533011468⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok261 : middleExcludedW b261.view e261 = true := by decide +kernel
theorem c261 : Cover false b261 := .exclMid b261 e261 rfl ok261
def b268 : PackedBox := ⟨⟨432932703431,439804651200⟩,⟨343597383531,377957121921⟩,⟨(-54975581400),(-27487790700)⟩,⟨(-109951162800),(-82463372100)⟩⟩
private def e268 : MidExclWitness := ⟨⟨620355854231,623163098862⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok268 : middleExcludedW b268.view e268 = true := by decide +kernel
theorem c268 : Cover false b268 := .exclMid b268 e268 rfl ok268
def b281 : PackedBox := ⟨⟨412316860125,426060755662⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e281 : MidExclWitness := ⟨⟨625803313922,630604956328⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok281 : middleExcludedW b281.view e281 = true := by decide +kernel
theorem c281 : Cover false b281 := .exclMid b281 e281 rfl ok281
def b283 : PackedBox := ⟨⟨412316860125,426060755662⟩,⟨481036337093,549755813875⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e283 : MidExclWitness := ⟨⟨630319387656,634803334300⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok283 : middleExcludedW b283.view e283 = true := by decide +kernel
theorem c283 : Cover false b283 := .exclMid b283 e283 rfl ok283
def b285 : PackedBox := ⟨⟨412316860125,426060755662⟩,⟨481036337093,549755813875⟩,⟨(-164926744200),(-109951162800)⟩,⟨(-219902325600),(-164926744200)⟩⟩
private def e285 : MidExclWitness := ⟨⟨630319387656,634803334300⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok285 : middleExcludedW b285.view e285 = true := by decide +kernel
theorem c285 : Cover false b285 := .exclMid b285 e285 rfl ok285
def b288 : PackedBox := ⟨⟨412316860125,419188807893⟩,⟨481036337093,515396075484⟩,⟨(-164926744200),(-109951162800)⟩,⟨(-164926744200),(-109951162800)⟩⟩
private def e288 : MidExclWitness := ⟨⟨630463358506,632707627654⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok288 : middleExcludedW b288.view e288 = true := by decide +kernel
theorem c288 : Cover false b288 := .exclMid b288 e288 rfl ok288
def b291 : PackedBox := ⟨⟨419188807893,426060755662⟩,⟨481036337093,515396075484⟩,⟨(-164926744200),(-109951162800)⟩,⟨(-164926744200),(-109951162800)⟩⟩
private def e291 : MidExclWitness := ⟨⟨630319387656,632637068033⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok291 : middleExcludedW b291.view e291 = true := by decide +kernel
theorem c291 : Cover false b291 := .exclMid b291 e291 rfl ok291
end Sphere.Proofs.M721Work.TickForce.FastCover.Mid11
