import SphereWork.M721.FastCover

namespace Sphere.Proofs.M721Work.TickForce.FastCover.Mid2
open Sphere.Proofs.M721Work.TickForce HintedCover

def b538 : PackedBox := ⟨⟨190696547971,192414534900⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-109951162800),0⟩⟩
private def e538 : MidExclWitness := ⟨⟨632063552052,633010623824⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok538 : middleExcludedW b538.view e538 = true := by decide +kernel
theorem c538 : Cover false b538 := .exclMid b538 e538 rfl ok538
def b541 : PackedBox := ⟨⟨188978561043,192414534900⟩,⟨274877906750,412316860312⟩,⟨(-109951162800),0⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e541 : MidExclWitness := ⟨⟨631147648370,633042824126⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok541 : middleExcludedW b541.view e541 = true := by decide +kernel
theorem c541 : Cover false b541 := .exclMid b541 e541 rfl ok541
def b553 : PackedBox := ⟨⟨185542587187,188978561043⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e553 : MidExclWitness := ⟨⟨633042824117,633955407815⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok553 : middleExcludedW b553.view e553 = true := by decide +kernel
theorem c553 : Cover false b553 := .exclMid b553 e553 rfl ok553
def b570 : PackedBox := ⟨⟨188978561043,192414534900⟩,⟨412316860312,481036337093⟩,⟨(-219902325600),(-109951162800)⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e570 : MidExclWitness := ⟨⟨632978130445,633923690357⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok570 : middleExcludedW b570.view e570 = true := by decide +kernel
theorem c570 : Cover false b570 := .exclMid b570 e570 rfl ok570
end Sphere.Proofs.M721Work.TickForce.FastCover.Mid2
