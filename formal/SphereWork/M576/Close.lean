import SphereWork.M576.RayLimit

noncomputable section
namespace Sphere.Proofs.M576Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace BigOperators Topology

lemma sign_bound (i j : Fin 8) (h : i < j) :
    signSum i j = 1 ∨ signSum i j ≤ -1 := by
  fin_cases i <;> fin_cases j <;> norm_num at h <;>
    norm_num [signSum,Fin.sum_univ_three,cubeSigns]

lemma cap_from_contact {p : Amps} {q : ℝ} (hu : q < 1)
    (un : UnitPoints (box p)) (con : ∀ i, p 0 i * p 1 i = q)
    (rest : ∀ i j, i < j → signSum i j ≤ -1 → ⟪box p i,box p j⟫ ≤ q) :
    centerCap q (box p) := by
  have cap : MaxLe (box p) q := by
    intro i j l
    rcases sign_bound i j l with e|b
    · exact (cross_inner con i j (by rw [cube_inner,e])).le
    · exact rest i j l b
  refine ⟨⟨?_,un⟩,box_center p,cap⟩
  intro i j e
  rcases lt_trichotomy i j with l|l|l
  · have ht := cap i j l
    rw [e,real_inner_self_eq_norm_sq,un j,one_pow] at ht
    exact (hu.not_ge ht).elim
  · exact l
  · have ht := cap j i l
    rw [e,real_inner_self_eq_norm_sq,un j,one_pow] at ht
    exact (hu.not_ge ht).elim

lemma coord_limit {α : Type} {F : Filter α} {f : α → E} {b : E} (h : Tendsto f F (𝓝 b)) (i) :
    Tendsto (fun x => f x i) F (𝓝 (b i)) :=
  ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).tendsto _).comp h

lemma coords_limit {α : Type} {F : Filter α} {f : α → E} {b : E}
    (h : ∀ i, Tendsto (fun x => f x i) F (𝓝 (b i))) : Tendsto f F (𝓝 b) := by
  let H := PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)
  have hp : Tendsto (fun x => H (f x)) F (𝓝 (H b)) := tendsto_pi_nhds.mpr h
  simpa only [Function.comp_def,Homeomorph.symm_apply_apply] using (H.symm.continuous.tendsto _).comp hp

namespace Limit
variable {F : Filter Sample} {z : Defect} (h : Limit F z)
include h

lemma Alim (i) : Tendsto (fun x => x.A i) F (𝓝 0) := by
  have ht := h.eps.mul (h.alim i)
  rw [zero_mul] at ht
  exact ht.congr' (h.good.mono fun x hx => (cubeA_val x.Y hx.ep i).symm)

lemma maglim (k i) : Tendsto (fun x => mag x.Y k i) F (𝓝 (1/Real.sqrt 3)) := by
  have hp : Tendsto (fun x => paritySq x.Y k i) F (𝓝 (1/3)) := by
    have pos := (h.Alim i).add_const (2/3)
    fin_cases k
    · have ht := (pos.add (h.Dlim i)).div_const 2
      rw [show ((0:ℝ)+2/3+0)/2 = 1/3 by norm_num] at ht
      refine ht.congr fun x => ?_
      change (cubeA x.Y i+2/3+cubeD x.Y i)/2 = paritySq x.Y 0 i
      unfold cubeA cubeD
      ring
    · have ht := (pos.sub (h.Dlim i)).div_const 2
      rw [show ((0:ℝ)+2/3-0)/2 = 1/3 by norm_num] at ht
      refine ht.congr fun x => ?_
      change (cubeA x.Y i+2/3-cubeD x.Y i)/2 = paritySq x.Y 1 i
      unfold cubeA cubeD
      ring
  have ht := hp.sqrt
  rw [Real.sqrt_div zero_le_one,Real.sqrt_one] at ht
  exact ht

lemma rlim (i) : Tendsto (fun x => x.r i) F (𝓝 (1/3)) := by
  have ht := (h.maglim 0 i).mul (h.maglim 1 i)
  rw [← sq,div_pow,one_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at ht
  exact ht

lemma plim (k i) : Tendsto (fun x => x.p k i) F (𝓝 (1/Real.sqrt 3)) := by
  have td : Tendsto (fun x => x.delta i) F (𝓝 0) := by
    have tt := h.ulim.sqrt.mul (h.Dlim i)
    rw [mul_zero] at tt
    exact tt
  fin_cases k
  · have ht := (((h.Slim i).add td).div_const 2).sqrt
    rw [show ((2:ℝ)/3+0)/2 = 1/3 by norm_num,Real.sqrt_div zero_le_one,Real.sqrt_one] at ht
    exact ht
  · have ht := (((h.Slim i).sub td).div_const 2).sqrt
    rw [show ((2:ℝ)/3-0)/2 = 1/3 by norm_num,Real.sqrt_div zero_le_one,Real.sqrt_one] at ht
    exact ht

lemma proj : Tendsto (fun x => parityProjection x.Y) F (𝓝 cubeRep) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply coords_limit
  intro a
  simp only [projection,box_coord,cube_coord,mul_comm (cubeSigns i a)]
  exact (h.maglim (side i) a).mul_const _

lemma Zlim : Tendsto Sample.Z F (𝓝 cubeRep) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply coords_limit
  intro a
  simp only [Sample.Z,box_coord,cube_coord,mul_comm (cubeSigns i a)]
  exact (h.plim (side i) a).mul_const _

lemma feasible : ∀ᶠ x in F, centerCap x.q x.Z := by
  have other : ∀ᶠ x in F, ∀ i j : Fin 8, i < j → signSum i j ≤ -1 → ⟪x.Z i,x.Z j⟫ ≤ x.q := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hh : signSum i j ≤ -1
    · have t := tendsto_pi_nhds.mp h.Zlim
      have hg : ⟪cubeRep i,cubeRep j⟫ < 0 := by rw [cube_inner]; linarith
      filter_upwards [((t i).inner (𝕜 := ℝ) (t j)).eventually_lt_const hg,h.good] with x hx hy
      exact fun _ _ => (hx.trans hy.qp).le
    · exact Eventually.of_forall fun x _ h' => (hh h').elim
  filter_upwards [h.good,other,h.qlim.eventually_lt_const (by norm_num : (1:ℝ)/3 < 1)]
    with x hx he hq
  exact cap_from_contact hq hx.Zunit hx.contact he

lemma offlim : Tendsto (fun x => offset x.Y) F (𝓝 0) := by
  have t := h.near.dist h.proj
  rw [dist_self] at t
  exact t

lemma error_lim : Tendsto (fun x => offset x.Y ^ 2 / x.T) F (𝓝 0) := by
  have t := h.offlim.mul h.vel.norm
  rw [zero_mul] at t
  refine t.congr' ?_
  filter_upwards [h.good] with x hx
  rw [hx.voff,sq,mul_div_assoc]

end Limit

end Sphere.Proofs.M576Work
