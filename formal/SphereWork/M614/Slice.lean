import SphereWork.M614.Fixed
import SphereWork.M614.Phase

/-! Linear constraints on the polynomial trial curves. -/
noncomputable section
open scoped RealInnerProductSpace Topology
open Filter
namespace Sphere.Proofs.M614Work
open Sphere.Tasks

open Loc

private theorem rotations (A : E →ₗ[ℝ] E) (h : ∀ x y, ⟪A x,y⟫ + ⟪x,A y⟫ = 0) :
    ∃ a b c : ℝ, ∀ p, A p = a • Ax p + b • Ay p + c • Az p := by
  let u := xyz 1 0 0
  let v := xyz 0 1 0
  let w := xyz 0 0 1
  refine ⟨A v 2,A w 0,A u 1,fun p => ?_⟩
  have hx := h p u
  have hy := h p v
  have hz := h p w
  have hxx := h u u
  have hyy := h v v
  have hzz := h w w
  have hxy := h u v
  have hyz := h v w
  have hzx := h w u
  simp only [ip,u,v,w,xyz_apply0,xyz_apply1,xyz_apply2] at hx hy hz hxx hyy hzz hxy hyz hzx
  apply ext3 <;> simp only [Ax,Ay,Az,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,
    LinearMap.coe_mk,AddHom.coe_mk,xyz_apply0,xyz_apply1,xyz_apply2,u,v,w]
  · linear_combination hx - p 0/2*hxx - p 2*hzx
  · linear_combination hy - p 1/2*hyy - p 0*hxy
  · linear_combination hz - p 2/2*hzz - p 1*hyz

theorem critical_linear (z : ℝ × ℝ) (i : Fin 7) :
    criticalMode z i = z.1 • criticalMode (1,0) i + z.2 • criticalMode (0,1) i := by
  unfold criticalMode
  split
  · simp
  · apply ext3 <;> simp [xyz_apply0,xyz_apply1,xyz_apply2]

def ortho (v w : Points 7) := (∑ i, ⟪v i,w i⟫) = 0

theorem stable_of_constraints (w : Points 7) (ht : Tangent bipyramid w)
    (hx : ortho (fun i => Ax (bipyramid i)) w)
    (hy : ortho (fun i => Ay (bipyramid i)) w)
    (hz : ortho (fun i => Az (bipyramid i)) w)
    (hc : ortho (criticalMode (1,0)) w) (hs : ortho (criticalMode (0,1)) w) :
    inStableBlock w := by
  unfold ortho at *
  refine ⟨⟨ht,?_⟩,?_⟩
  · rintro v ⟨A,hA,hv⟩
    obtain ⟨a,b,c,h⟩ := rotations A hA
    simp_rw [hv,h,inner_add_right,real_inner_smul_right]
    simp only [Finset.sum_add_distrib,← Finset.mul_sum]
    simp_rw [real_inner_comm (Ax _) (w _), real_inner_comm (Ay _) (w _),
      real_inner_comm (Az _) (w _)]
    simp [hx,hy,hz]
  · intro z
    simp_rw [critical_linear z,inner_add_right,real_inner_smul_right]
    simp only [Finset.sum_add_distrib,← Finset.mul_sum]
    simp_rw [real_inner_comm (criticalMode (1,0) _) (w _),
      real_inner_comm (criticalMode (0,1) _) (w _)]
    simp [hc,hs]

abbrev Block := Fin 7 → Triple

def checkSeven (f : Fin 7 → Bool) := f 0 && f 1 && f 2 && f 3 && f 4 && f 5 && f 6

theorem seven {f : Fin 7 → Bool} (h : checkSeven f = true) (i : Fin 7) : f i = true := by
  simp only [checkSeven,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f'⟩,g⟩ := h
  fin_cases i <;> assumption

def checkOrtho (d w : Block) :=
  Seq4.check 5 (Seq4.sum fun i => (d i).ip (w i)) .z

def checkStable (w : Block) : Bool :=
  checkSeven (fun i => Seq4.check 5 ((baseX i).ip (w i)) .z) &&
  checkOrtho spinX w && checkOrtho spinY w && checkOrtho spinZ w &&
  checkOrtho softX w && checkOrtho softY w

def coeffVec (v : Block) (k : ℕ) : Points 7 := fun i => (v i).val k

theorem valid_ortho {d w : Block} {p : Points 7} (hf : ∀ i, Fixed (d i) (p i))
    (h : checkOrtho d w = true) {k : ℕ} (hk : k ≤ 5) : ortho p (coeffVec w k) := by
  have he := Seq4.checked (x := Seq4.sum fun i => (d i).ip (w i)) (y := .z) h hk
  rw [Seq4.val_sum,Seq4.val_z] at he
  simp_rw [fun i => (hf i).ip] at he
  exact he

theorem stable_checked {w : Block} (h : checkStable w = true) {k : ℕ} (hk : k ≤ 5) :
    inStableBlock (coeffVec w k) := by
  simp only [checkStable,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨ht,hx⟩,hy⟩,hz⟩,hc⟩,hs⟩ := h
  refine stable_of_constraints _ ?_ (valid_ortho fixed_spinX hx hk)
    (valid_ortho fixed_spinY hy hk) (valid_ortho fixed_spinZ hz hk)
    (valid_ortho fixed_softX hc hk) (valid_ortho fixed_softY hs hk)
  intro i
  have he := Seq4.checked (seven ht i) hk
  rw [(fixed_base i).ip,Seq4.val_z] at he
  exact he

end Sphere.Proofs.M614Work
