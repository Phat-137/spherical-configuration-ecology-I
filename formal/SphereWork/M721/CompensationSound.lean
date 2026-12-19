import SphereWork.M721.ForceMatrixSound
import Mathlib.Tactic.FinCases

/-! The compensating tangent is chosen once from a box, not anew at
each degree. Realize its three coefficient matrices by explicit dyadic
endpoints. No physical parameter is replaced by an interval endpoint. -/
noncomputable section
namespace Sphere.Proofs.M721Work.TickForce

def coeff (M : Mat6) (i : Fin 6) : ℝ :=
  ![M.xx,M.ww,M.dd,M.xw,M.xd,M.wd] i

def chooseCoeff (F : Six) (i : Fin 6) : ℝ := Dyadic.tickValue (F i).lo

def chooseMat (F : Six) : Mat6 :=
  ⟨chooseCoeff F 0,chooseCoeff F 1,chooseCoeff F 2,
    chooseCoeff F 3,chooseCoeff F 4,chooseCoeff F 5⟩

lemma coeff_chooseMat (F : Six) (i : Fin 6) :
    coeff (chooseMat F) i=chooseCoeff F i := by
  fin_cases i <;> rfl

lemma chooseCoeff_enclosed {F : Six} (i : Fin 6) (h : (F i).lo≤(F i).hi) :
    (F i).encloses (chooseCoeff F i) := by
  have ht := Dyadic.exactTick_sound (F i).lo
  refine ⟨ht.1,ht.2.trans ?_⟩
  exact_mod_cast h

def compensationOk (K : Compensation) : Bool :=
  ([0,1,2,3,4,5] : List (Fin 6)).all (fun i =>
    decide ((K.P i).lo≤(K.P i).hi ∧ (K.N i).lo≤(K.N i).hi ∧ (K.B i).lo≤(K.B i).hi))

theorem compensation_ok_each {K : Compensation} (h : compensationOk K=true) (i : Fin 6) :
    (K.P i).lo≤(K.P i).hi ∧ (K.N i).lo≤(K.N i).hi ∧ (K.B i).lo≤(K.B i).hi := by
  exact of_decide_eq_true (List.all_eq_true.mp h i (by fin_cases i <;> decide))

theorem compensation_common_realization {K : Compensation} (h : compensationOk K=true) :
    ∃ P N B : Mat6, ∀ i : Fin 6,
      (K.P i).encloses (coeff P i) ∧
      (K.N i).encloses (coeff N i) ∧
      (K.B i).encloses (coeff B i) := by
  refine ⟨chooseMat K.P,chooseMat K.N,chooseMat K.B,?_⟩
  intro i
  obtain ⟨hp,hn,hb⟩ := compensation_ok_each h i
  simp only [coeff_chooseMat]
  exact ⟨chooseCoeff_enclosed i hp,chooseCoeff_enclosed i hn,chooseCoeff_enclosed i hb⟩

theorem compSum_encloses_common {K : Compensation} {P N B : Mat6} {DP DN DB : I}
    {p n b : ℝ} {i : Fin 6}
    (hP : (K.P i).encloses (coeff P i)) (hN : (K.N i).encloses (coeff N i))
    (hB : (K.B i).encloses (coeff B i)) (hp : DP.encloses p)
    (hn : DN.encloses n) (hb : DB.encloses b) :
    (compSum K DP DN DB i).encloses (p*coeff P i+n*coeff N i+b*coeff B i) :=
  Dyadic.add_sound (Dyadic.add_sound (Dyadic.mul_sound hp hP) (Dyadic.mul_sound hn hN))
    (Dyadic.mul_sound hb hB)

end Sphere.Proofs.M721Work.TickForce
