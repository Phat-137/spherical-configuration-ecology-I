import SphereWork.M721.FastCover

namespace Sphere.Proofs.M721Work.TickForce.FastCover.Out4
open Sphere.Proofs.M721Work.TickForce HintedCover

def b580 : PackedBox := ⟨⟨873012231838,886206372168⟩,⟨436231238331,451761840115⟩,⟨420700636546,436231238331⟩,⟨888542834284,898301000076⟩⟩
private theorem ok580 : outerExcludedW b580.view = true := by decide +kernel
theorem c580 : Cover true b580 := .exclOuter b580 rfl ok580
def b581 : PackedBox := ⟨⟨873012231838,886206372168⟩,⟨451761840115,467292441900⟩,⟨405170034762,436231238331⟩,⟨878784668492,898301000076⟩⟩
private theorem ok581 : outerExcludedW b581.view = true := by decide +kernel
theorem c581 : Cover true b581 := .exclOuter b581 rfl ok581
def b587 : PackedBox := ⟨⟨873012231838,886206372168⟩,⟨451761840115,467292441900⟩,⟨436231238331,467292441900⟩,⟨859268336909,878784668492⟩⟩
private theorem ok587 : outerExcludedW b587.view = true := by decide +kernel
theorem c587 : Cover true b587 := .exclOuter b587 rfl ok587
def b588 : PackedBox := ⟨⟨873012231838,886206372168⟩,⟨436231238331,467292441900⟩,⟨436231238331,467292441900⟩,⟨878784668492,898301000076⟩⟩
private theorem ok588 : outerExcludedW b588.view = true := by decide +kernel
theorem c588 : Cover true b588 := .exclOuter b588 rfl ok588
end Sphere.Proofs.M721Work.TickForce.FastCover.Out4
