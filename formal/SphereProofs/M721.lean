import SphereTasks.Part2
import SphereTasks.Part4
import SphereTasks.Part7
import SphereWork.M721.Reduction
import SphereWork.M721.NearSound
import SphereWork.M721.Certs.AllCovers

namespace Sphere.Proofs
open Sphere.Tasks

theorem verifiedM721 (hM202 : M202) (hM401 : M401) (hM201 : M201) : M721 := by
  apply M721Work.m721_reduces_to_force_certificate hM401
  intro ra rb ru rv x y z hreg hQ hne
  rcases hreg.2.2.2.2.2.2.2.2.2.2 with hS | hM | hL
  · exact M721Work.near_sound hQ hreg hS hne
  · obtain ⟨i, hi⟩ := M721Work.middle_theorem_in_roots hM
    exact M721Work.TickForce.FastCover.middle_sound
      (M721Work.TickForce.FastCover.allMiddleCover i)
      (by simpa [M721Work.TickForce.PackedBox.pack_view] using hi)
      hQ hreg hM hne
  · obtain ⟨i, hi⟩ := M721Work.outer_theorem_in_roots hL
    exact M721Work.TickForce.FastCover.outer_sound
      (M721Work.TickForce.FastCover.allOuterCover i)
      (by simpa [M721Work.TickForce.PackedBox.pack_view] using hi)
      hQ hreg hL hne

end Sphere.Proofs
