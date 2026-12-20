import SphereWork.M712.Tag
namespace Sphere.M712Bridge.Fx
open Sphere.Tasks
open scoped RealInnerProductSpace

structure Coord where
  x : R
  y : R
  z : R

def front (a b : Coord) := add (mul a.x b.x) (mul a.y b.y)
def same (a b : Coord) := add (front a b) (mul a.z b.z)
def opp (a b : Coord) := sub (front a b) (mul a.z b.z)
def half (x : R) := divN x 2
def twelve (u v w : Coord) : Row :=
  ⟨neg u.x,half (add v.x w.x),half (sub v.y w.y),u.y,neg (half (add v.y w.y)),half (sub v.x w.x),
    ![u.x,v.x,w.x,opp u u,opp v v,opp w w,same u v,same u w,same v w,opp u v,opp u w,opp v w]⟩

structure Projects (q : Coord) (x y : ℝ) : Prop where
  hx : Fits q.x x
  hy : Fits q.y y
  hz : Fits q.z (Real.sqrt (1-x^2-y^2))

private theorem ip (x y : E) : ⟪x,y⟫ = x 0*y 0+x 1*y 1+x 2*y 2 := by
  rw [PiLp.inner_apply,Fin.sum_univ_three]
  simp [RCLike.inner_apply,conj_trivial,mul_comm]

variable {u v w : Coord} {x y z t : ℝ}

theorem Projects.same (p : Projects u x y) (q : Projects v z t) :
    Fits (Fx.same u v) ⟪pairPoint x y,pairPoint z t⟫ := by
  rw [ip]
  exact ((p.hx.mul q.hx).add (p.hy.mul q.hy)).add (p.hz.mul q.hz)

theorem Projects.opp (p : Projects u x y) (q : Projects v z t) :
    Fits (Fx.opp u v) ⟪pairPoint x y,pairBack z t⟫ := by
  rw [ip]
  change Fits _ (x*z+y*t+ Real.sqrt (1-x^2-y^2)* -Real.sqrt (1-z^2-t^2))
  rw [mul_neg,← sub_eq_add_neg]
  exact ((p.hx.mul q.hx).add (p.hy.mul q.hy)).sub (p.hz.mul q.hz)

theorem Projects.head (p : Projects u x y) :
    Fits u.x ⟪xyz 1 0 0,pairPoint x y⟫ := by
  rw [ip]
  change Fits _ (1*x+0*y+0*Real.sqrt _)
  simpa using p.hx

private theorem mid {X : R} (q : Fits X x) (eq : x=2*y) : Fits (half X) y := by
  have m := q.divN 2 (by decide)
  rw [eq,show (2:ℤ) = 2 by rfl] at m
  norm_num at m
  simpa [half] using m

theorem valid_twelve {a b m h k d : ℝ}
    (p : Projects u (-a) h) (q : Projects v (b+d) (m-k)) (r : Projects w (b-d) (-m-k)) :
    Valid (twelve u v w) a b m h k d := by
  refine ⟨by simpa [twelve] using p.hx.neg,mid (q.hx.add r.hx) (by ring),
    mid (q.hy.sub r.hy) (by ring),p.hy,?_,mid (q.hx.sub r.hx) (by ring),?_⟩
  · have e := mid (y := -k) (q.hy.add r.hy) (by ring)
    simpa [twelve] using e.neg
  intro i
  fin_cases i
  · exact p.head
  · exact q.head
  · exact r.head
  · exact p.opp p
  · exact q.opp q
  · exact r.opp r
  · exact p.same q
  · exact p.same r
  · exact q.same r
  · exact p.opp q
  · exact p.opp r
  · exact q.opp r

end Sphere.M712Bridge.Fx

