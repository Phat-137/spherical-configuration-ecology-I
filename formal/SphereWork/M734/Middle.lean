import SphereWork.M734.Checks

noncomputable section
namespace Sphere.Proofs.M734Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

open Packed

namespace MatrixBound

def boxes : List (Form 40) := [
  (Form.const 4 64 - X.up 4 - (Y.mult 1 54).up 4).up 40,
  (Form.const 6 625 - Y.up 6).up 40,
  (Form.const 4 9 - H.up 4).up 40,
  (Form.const 4 9 - K.up 4).up 40,
  (Form.const 4 9 - D.up 4).up 40,
  (Form.const 6 4761 - L.up 6).up 40,
  (Form.const 4 25 - G.up 4).up 40]

def constraints (k : Key) := basics k ++ boxes

variable {k : Key} {g : Chart}

theorem boxes_ok (hg : g.Valid) : Holds (point g k) boxes := by
  simp only [boxes,cons_iff,nil_holds,and_true,Form.vup,Form.vsub,Form.vmult,Form.vconst,
    X,G,Y,H,K,D,L,Lin.vesq,Lin.vosq,on_xx,on_jj,on_yy,on_hh,on_kk,on_dd,on_ll]
  norm_num [dec]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;>
    linarith only [hg.xy2,sq_bound hg.ha,sq_bound hg.k0.le,sq_bound hg.d0.le,
      sq_bound hg.l0,sq_bound hg.j0,sq_bound hg.y0.le]

theorem constraints_ok (hg : g.Valid) (hf : k.Fits g) (hr : k.Radius g) :
    Holds (point g k) (constraints k) :=
  append_holds (basics_ok hg hf hr) (boxes_ok hg)

end MatrixBound

end Sphere.Proofs.M734Work
