import SphereWork.M721.FastCover

namespace Sphere.Proofs.M721Work.TickForce.FastCover.Mid4
open Sphere.Proofs.M721Work.TickForce HintedCover

def b8 : PackedBox := ⟨⟨219902325400,226774273125⟩,⟨274877906750,412316860312⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e8 : MidExclWitness := ⟨⟨629719740700,632418341502⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok8 : middleExcludedW b8.view e8 = true := by decide +kernel
theorem c8 : Cover false b8 := .exclMid b8 e8 rfl ok8
def b11 : PackedBox := ⟨⟨219902325400,223338299262⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e11 : MidExclWitness := ⟨⟨629873220344,631222465851⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok11 : middleExcludedW b11.view e11 = true := by decide +kernel
theorem c11 : Cover false b11 := .exclMid b11 e11 rfl ok11
def b13 : PackedBox := ⟨⟨219902325400,223338299262⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e13 : MidExclWitness := ⟨⟨631109359446,632418341502⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok13 : middleExcludedW b13.view e13 = true := by decide +kernel
theorem c13 : Cover false b13 := .exclMid b13 e13 rfl ok13
def b16 : PackedBox := ⟨⟨223338299262,226774273125⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e16 : MidExclWitness := ⟨⟨629719740700,631109359457⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok16 : middleExcludedW b16.view e16 = true := by decide +kernel
theorem c16 : Cover false b16 := .exclMid b16 e16 rfl ok16
def b18 : PackedBox := ⟨⟨223338299262,226774273125⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e18 : MidExclWitness := ⟨⟨630994478716,632343082091⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok18 : middleExcludedW b18.view e18 = true := by decide +kernel
theorem c18 : Cover false b18 := .exclMid b18 e18 rfl ok18
def b21 : PackedBox := ⟨⟨219902325400,226774273125⟩,⟨274877906750,412316860312⟩,⟨(-109951162800),0⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e21 : MidExclWitness := ⟨⟨629719740700,632418341502⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok21 : middleExcludedW b21.view e21 = true := by decide +kernel
theorem c21 : Cover false b21 := .exclMid b21 e21 rfl ok21
def b26 : PackedBox := ⟨⟨219902325400,223338299262⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e26 : MidExclWitness := ⟨⟨629873220344,631222465851⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok26 : middleExcludedW b26.view e26 = true := by decide +kernel
theorem c26 : Cover false b26 := .exclMid b26 e26 rfl ok26
def b33 : PackedBox := ⟨⟨223338299262,226774273125⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e33 : MidExclWitness := ⟨⟨629719740700,631109359457⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok33 : middleExcludedW b33.view e33 = true := by decide +kernel
theorem c33 : Cover false b33 := .exclMid b33 e33 rfl ok33
def b41 : PackedBox := ⟨⟨219902325400,223338299262⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e41 : MidExclWitness := ⟨⟨632343082079,633611960068⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok41 : middleExcludedW b41.view e41 = true := by decide +kernel
theorem c41 : Cover false b41 := .exclMid b41 e41 rfl ok41
def b44 : PackedBox := ⟨⟨223338299262,226774273125⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e44 : MidExclWitness := ⟨⟨632266646688,633574402373⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok44 : middleExcludedW b44.view e44 = true := by decide +kernel
theorem c44 : Cover false b44 := .exclMid b44 e44 rfl ok44
def b57 : PackedBox := ⟨⟨226774273125,233646220850⟩,⟨274877906750,412316860312⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e57 : MidExclWitness := ⟨⟨629405635208,632266646699⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok57 : middleExcludedW b57.view e57 = true := by decide +kernel
theorem c57 : Cover false b57 := .exclMid b57 e57 rfl ok57
def b60 : PackedBox := ⟨⟨226774273125,230210246987⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e60 : MidExclWitness := ⟨⟨629563879578,630994478729⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok60 : middleExcludedW b60.view e60 = true := by decide +kernel
theorem c60 : Cover false b60 := .exclMid b60 e60 rfl ok60
def b62 : PackedBox := ⟨⟨226774273125,230210246987⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e62 : MidExclWitness := ⟨⟨630877822681,632266646699⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok62 : middleExcludedW b62.view e62 = true := by decide +kernel
theorem c62 : Cover false b62 := .exclMid b62 e62 rfl ok62
def b65 : PackedBox := ⟨⟨230210246987,233646220850⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e65 : MidExclWitness := ⟨⟨629405635208,630877822694⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok65 : middleExcludedW b65.view e65 = true := by decide +kernel
theorem c65 : Cover false b65 := .exclMid b65 e65 rfl ok65
def b67 : PackedBox := ⟨⟨230210246987,233646220850⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e67 : MidExclWitness := ⟨⟨630759390357,632189034902⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok67 : middleExcludedW b67.view e67 = true := by decide +kernel
theorem c67 : Cover false b67 := .exclMid b67 e67 rfl ok67
def b70 : PackedBox := ⟨⟨226774273125,233646220850⟩,⟨274877906750,412316860312⟩,⟨(-109951162800),0⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e70 : MidExclWitness := ⟨⟨629405635208,632266646699⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok70 : middleExcludedW b70.view e70 = true := by decide +kernel
theorem c70 : Cover false b70 := .exclMid b70 e70 rfl ok70
def b75 : PackedBox := ⟨⟨226774273125,230210246987⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e75 : MidExclWitness := ⟨⟨629563879578,630994478729⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok75 : middleExcludedW b75.view e75 = true := by decide +kernel
theorem c75 : Cover false b75 := .exclMid b75 e75 rfl ok75
def b82 : PackedBox := ⟨⟨230210246987,233646220850⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e82 : MidExclWitness := ⟨⟨629405635208,630877822694⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok82 : middleExcludedW b82.view e82 = true := by decide +kernel
theorem c82 : Cover false b82 := .exclMid b82 e82 rfl ok82
def b90 : PackedBox := ⟨⟨226774273125,230210246987⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e90 : MidExclWitness := ⟨⟨632189034890,633536260109⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok90 : middleExcludedW b90.view e90 = true := by decide +kernel
theorem c90 : Cover false b90 := .exclMid b90 e90 rfl ok90
def b93 : PackedBox := ⟨⟨230210246987,233646220850⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e93 : MidExclWitness := ⟨⟨632110246251,633497533170⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok93 : middleExcludedW b93.view e93 = true := by decide +kernel
theorem c93 : Cover false b93 := .exclMid b93 e93 rfl ok93
def b205 : PackedBox := ⟨⟨233646220850,240518168575⟩,⟨274877906750,412316860312⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e205 : MidExclWitness := ⟨⟨629081989504,632110246264⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok205 : middleExcludedW b205.view e205 = true := by decide +kernel
theorem c205 : Cover false b205 := .exclMid b205 e205 rfl ok205
def b208 : PackedBox := ⟨⟨233646220850,237082194712⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e208 : MidExclWitness := ⟨⟨629245005792,630759390369⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok208 : middleExcludedW b208.view e208 = true := by decide +kernel
theorem c208 : Cover false b208 := .exclMid b208 e208 rfl ok208
def b210 : PackedBox := ⟨⟨233646220850,237082194712⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e210 : MidExclWitness := ⟨⟨630639180741,632110246264⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok210 : middleExcludedW b210.view e210 = true := by decide +kernel
theorem c210 : Cover false b210 := .exclMid b210 e210 rfl ok210
def b213 : PackedBox := ⟨⟨237082194712,240518168575⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e213 : MidExclWitness := ⟨⟨629081989504,630639180754⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok213 : middleExcludedW b213.view e213 = true := by decide +kernel
theorem c213 : Cover false b213 := .exclMid b213 e213 rfl ok213
def b215 : PackedBox := ⟨⟨237082194712,240518168575⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e215 : MidExclWitness := ⟨⟨630517192818,632030280346⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok215 : middleExcludedW b215.view e215 = true := by decide +kernel
theorem c215 : Cover false b215 := .exclMid b215 e215 rfl ok215
def b218 : PackedBox := ⟨⟨233646220850,240518168575⟩,⟨274877906750,412316860312⟩,⟨(-109951162800),0⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e218 : MidExclWitness := ⟨⟨629081989504,632110246264⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok218 : middleExcludedW b218.view e218 = true := by decide +kernel
theorem c218 : Cover false b218 := .exclMid b218 e218 rfl ok218
def b223 : PackedBox := ⟨⟨233646220850,237082194712⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e223 : MidExclWitness := ⟨⟨629245005792,630759390369⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok223 : middleExcludedW b223.view e223 = true := by decide +kernel
theorem c223 : Cover false b223 := .exclMid b223 e223 rfl ok223
def b230 : PackedBox := ⟨⟨237082194712,240518168575⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e230 : MidExclWitness := ⟨⟨629081989504,630639180754⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok230 : middleExcludedW b230.view e230 = true := by decide +kernel
theorem c230 : Cover false b230 := .exclMid b230 e230 rfl ok230
def b238 : PackedBox := ⟨⟨233646220850,237082194712⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e238 : MidExclWitness := ⟨⟨632030280332,633458221451⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok238 : middleExcludedW b238.view e238 = true := by decide +kernel
theorem c238 : Cover false b238 := .exclMid b238 e238 rfl ok238
def b241 : PackedBox := ⟨⟨237082194712,240518168575⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e241 : MidExclWitness := ⟨⟨631949136687,633418324841⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok241 : middleExcludedW b241.view e241 = true := by decide +kernel
theorem c241 : Cover false b241 := .exclMid b241 e241 rfl ok241
def b254 : PackedBox := ⟨⟨240518168575,247390116300⟩,⟨274877906750,412316860312⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e254 : MidExclWitness := ⟨⟨628748788857,631949136700⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok254 : middleExcludedW b254.view e254 = true := by decide +kernel
theorem c254 : Cover false b254 := .exclMid b254 e254 rfl ok254
def b257 : PackedBox := ⟨⟨240518168575,243954142437⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e257 : MidExclWitness := ⟨⟨628916584487,630517192831⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok257 : middleExcludedW b257.view e257 = true := by decide +kernel
theorem c257 : Cover false b257 := .exclMid b257 e257 rfl ok257
def b259 : PackedBox := ⟨⟨240518168575,243954142437⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e259 : MidExclWitness := ⟨⟨630393425555,631949136700⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok259 : middleExcludedW b259.view e259 = true := by decide +kernel
theorem c259 : Cover false b259 := .exclMid b259 e259 rfl ok259
def b262 : PackedBox := ⟨⟨243954142437,247390116300⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-109951162800),0⟩⟩
private def e262 : MidExclWitness := ⟨⟨628748788857,630393425568⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok262 : middleExcludedW b262.view e262 = true := by decide +kernel
theorem c262 : Cover false b262 := .exclMid b262 e262 rfl ok262
def b264 : PackedBox := ⟨⟨243954142437,247390116300⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e264 : MidExclWitness := ⟨⟨630267877903,631866814874⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok264 : middleExcludedW b264.view e264 = true := by decide +kernel
theorem c264 : Cover false b264 := .exclMid b264 e264 rfl ok264
def b267 : PackedBox := ⟨⟨240518168575,247390116300⟩,⟨274877906750,412316860312⟩,⟨(-109951162800),0⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e267 : MidExclWitness := ⟨⟨628748788857,631949136700⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok267 : middleExcludedW b267.view e267 = true := by decide +kernel
theorem c267 : Cover false b267 := .exclMid b267 e267 rfl ok267
def b272 : PackedBox := ⟨⟨240518168575,243954142437⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e272 : MidExclWitness := ⟨⟨628916584487,630517192831⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok272 : middleExcludedW b272.view e272 = true := by decide +kernel
theorem c272 : Cover false b272 := .exclMid b272 e272 rfl ok272
def b279 : PackedBox := ⟨⟨243954142437,247390116300⟩,⟨274877906750,343597383531⟩,⟨(-109951162800),(-54975581400)⟩,⟨(-109951162800),(-54975581400)⟩⟩
private def e279 : MidExclWitness := ⟨⟨628748788857,630393425568⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok279 : middleExcludedW b279.view e279 = true := by decide +kernel
theorem c279 : Cover false b279 := .exclMid b279 e279 rfl ok279
def b287 : PackedBox := ⟨⟨240518168575,243954142437⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e287 : MidExclWitness := ⟨⟨631866814860,633377843231⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok287 : middleExcludedW b287.view e287 = true := by decide +kernel
theorem c287 : Cover false b287 := .exclMid b287 e287 rfl ok287
def b290 : PackedBox := ⟨⟨243954142437,247390116300⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e290 : MidExclWitness := ⟨⟨631783314393,633336776508⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok290 : middleExcludedW b290.view e290 = true := by decide +kernel
theorem c290 : Cover false b290 := .exclMid b290 e290 rfl ok290
end Sphere.Proofs.M721Work.TickForce.FastCover.Mid4
