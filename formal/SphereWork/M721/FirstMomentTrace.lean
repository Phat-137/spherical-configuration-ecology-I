import SphereWork.M721.VelocityGeometry
import Mathlib.Tactic.Ring

/-! The degree-one force differs from the degree-zero force by the
exact second-moment trace contribution. This is the identity used
by the first-degree interval forms, without any numerical differentiation. -/
noncomputable section
namespace Sphere.Proofs.M721Work
open Sphere.Tasks
open scoped BigOperators RealInnerProductSpace

def momentEntry (X : Points 8) (p q : Fin 3) : ℝ :=
  ∑ i, X i p*X i q

def momentSpeedEntry (X V : Points 8) (p q : Fin 3) : ℝ :=
  ∑ i, (V i p*X i q+X i p*V i q)

private lemma inner_coord (x y : E) : ⟪x,y⟫=(∑ p : Fin 3, x p*y p) := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i hi
  simp [RCLike.inner_apply,conj_trivial,mul_comm]

private lemma doubled_pairs (F : Fin 8 → Fin 8 → ℝ)
    (hr : ∀ i j, F j i=F i j) (hd : ∀ i, F i i=0) :
    2*(∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j => i<j), F i j)=
      ∑ i : Fin 8, ∑ j : Fin 8, F i j := by
  rw [sum_pairs_eight]
  simp only [Fin.sum_univ_eight,hd]
  rw [hr 0 1,hr 0 2,hr 0 3,hr 0 4,hr 0 5,hr 0 6,hr 0 7,hr 1 2,hr 1 3,hr 1 4,hr 1 5,hr 1 6,hr 1 7,hr 2 3,hr 2 4,hr 2 5,hr 2 6,hr 2 7,hr 3 4,hr 3 5,hr 3 6,hr 3 7,hr 4 5,hr 4 6,hr 4 7,hr 5 6,hr 5 7,hr 6 7]
  ring

private lemma swap_four_sums (f : Fin 3 → Fin 3 → Fin 8 → Fin 8 → ℝ) :
    (∑ p,∑ q,∑ i,∑ j,f p q i j) = ∑ i,∑ j,∑ p,∑ q,f p q i j := calc
  _ = ∑ p,∑ i,∑ q,∑ j,f p q i j := by
    apply Finset.sum_congr rfl
    intro p hp
    exact Finset.sum_comm
  _ = ∑ i,∑ p,∑ q,∑ j,f p q i j := Finset.sum_comm
  _ = ∑ i,∑ p,∑ j,∑ q,f p q i j := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro p hp
    exact Finset.sum_comm
  _ = _ := by
    apply Finset.sum_congr rfl
    intro i hi
    exact Finset.sum_comm

theorem exact_force_degree_one (X V : Points 8) (hv : Tangent X V) :
    edgePowerD X V 1=edgePowerD X V 0+
      (∑ p : Fin 3, ∑ q : Fin 3, momentEntry X p q*momentSpeedEntry X V p q)/2 := by
  let F (i j : Fin 8) : ℝ := dGram X i j*edgeD X V i j
  have hs (i j : Fin 8) : F j i=F i j := by
    unfold F dGram edgeD
    rw [real_inner_comm (X j) (X i),real_inner_comm (V j) (X i),real_inner_comm (X j) (V i)]
    ring
  have hd (i : Fin 8) : F i i=0 := by
    unfold F edgeD
    have hh : ⟪V i,X i⟫=0 := (real_inner_comm _ _).trans (hv i)
    rw [hh,hv i,zero_add,mul_zero]
  have hHalf := doubled_pairs F hs hd
  have hTotal :
      (∑ p : Fin 3, ∑ q : Fin 3, momentEntry X p q*momentSpeedEntry X V p q) =
        (∑ i : Fin 8, ∑ j : Fin 8, F i j) := by
    let f (p q : Fin 3) (i j : Fin 8) : ℝ :=
      (X i p*X i q)*(V j p*X j q+X j p*V j q)
    let D (i j : Fin 8) := dGram X i j*⟪X i,V j⟫
    have hP (p q : Fin 3) :
        momentEntry X p q*momentSpeedEntry X V p q=(∑ i,∑ j,f p q i j) := by
      unfold momentEntry momentSpeedEntry
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
    have sep (A B : Fin 3 → ℝ) :
        (∑ p, ∑ q, A p*B q)=(∑ p,A p)*(∑ q,B q) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.mul_sum]
    have hT (i j : Fin 8) : (∑ p,∑ q,f p q i j)=2*D i j := by
      calc
        _ = ∑ p : Fin 3,∑ q : Fin 3,
            ((X i p*V j p)*(X i q*X j q)+(X i p*X j p)*(X i q*V j q)) := by
          apply Finset.sum_congr rfl
          intro p hp
          apply Finset.sum_congr rfl
          intro q hq
          unfold f
          ring
        _ = _ := by
          simp only [Finset.sum_add_distrib,sep,D,dGram,inner_coord]
          ring
    have he : (∑ p : Fin 3, ∑ q : Fin 3, momentEntry X p q*momentSpeedEntry X V p q)
        =(∑ i : Fin 8, ∑ j : Fin 8, 2*D i j) := by
      simp only [hP,swap_four_sums f,hT]
    have hF (i j : Fin 8) : F i j=D i j+D j i := by
      unfold F D edgeD dGram
      rw [real_inner_comm (V i) (X j),real_inner_comm (X j) (X i)]
      ring
    have hswap : (∑ i : Fin 8,∑ j : Fin 8,D j i)=(∑ i : Fin 8,∑ j : Fin 8,D i j) :=
      Finset.sum_comm
    rw [he]
    simp only [hF,Finset.sum_add_distrib,←Finset.mul_sum,hswap,two_mul]
  have hlin : edgePowerD X V 1=edgePowerD X V 0+
      (∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j => i<j),F i j) := by
    simp only [edgePowerD,pow_zero,pow_one,one_mul,add_mul,Finset.sum_add_distrib,F]
  rw [hlin]
  linarith only [hHalf,hTotal]

end Sphere.Proofs.M721Work
