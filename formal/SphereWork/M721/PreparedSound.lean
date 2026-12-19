import SphereWork.M721.OutsideGeometry

/-! Sound interpretation of the prepared dyadic block. Small sine
bounds determine the correct cosine branches only together with the
original principal-angle constraints. -/
noncomputable section
namespace Sphere.Proofs.M721Work.TickForce

structure SeedContains (B : BoxSeed) (a b u v x y z ax ay az ad aw : ℝ) : Prop where
  ha : B.a.encloses a
  hb : B.b.encloses b
  hu : B.u.encloses u
  hv : B.v.encloses v
  hH : B.H.encloses (horizontalH a b u v x y z)
  hax : B.ax.encloses ax
  hay : B.ay.encloses ay
  haz : B.az.encloses az
  had : B.ad.encloses ad
  haw : B.aw.encloses aw

structure PreparedContains (P : Prepared) (a b u v x y z : ℝ) : Prop where
  ha : P.S.a.encloses a
  hb : P.S.b.encloses b
  hu : P.S.u.encloses u
  hv : P.S.v.encloses v
  hH : P.S.H.encloses (horizontalH a b u v x y z)
  hA : P.A.encloses (Real.sqrt (1-a^2))
  hB : P.B.encloses (Real.sqrt (1-b^2))
  hU : P.U.encloses (Real.sqrt (1-u^2))
  hV : P.V.encloses (Real.sqrt (1-v^2))
  hSx : P.sx.encloses (Real.sin x)
  hSy : P.sy.encloses (Real.sin y)
  hSz : P.sz.encloses (Real.sin z)
  hSd : P.sd.encloses (Real.sin (x-y))
  hSw : P.sw.encloses (Real.sin (y-z))
  hSt : P.st.encloses (Real.sin (x-z))
  hCx : P.cx.encloses (Real.cos x)
  hCy : P.cy.encloses (Real.cos y)
  hCz : P.cz.encloses (Real.cos z)
  hCd : P.cd.encloses (Real.cos (x-y))
  hCw : P.cw.encloses (Real.cos (y-z))
  hCt : P.ct.encloses (Real.cos (x-z))

lemma cos_formula_sound {S C : I} {x : ℝ} (h : cosB S=some C)
    (hs : S.encloses (Real.sin x)) (hc : 0≤Real.cos x) : C.encloses (Real.cos x) := by
  rw [cosine_as_sqrt hc]
  have hh : Real.sin x^2≤1 := by nlinarith only [Real.sin_sq_add_cos_sq x,sq_nonneg (Real.cos x)]
  exact cosB_sound h hs hh

theorem prepare_sound {B : BoxSeed} {P : Prepared} {a b u v x y z ax ay az ad aw : ℝ}
    (h : prepare B=some P) (hB : SeedContains B a b u v x y z ax ay az ad aw)
    (ha : a^2≤1) (hb : b^2≤1) (hu : u^2≤1) (hv : v^2≤1)
    (hx : |x|<Real.pi/2) (hy : |y|<Real.pi/2) (hz : |z|<Real.pi/2)
    (hsx : |Real.sin x|≤ax) (hsy : |Real.sin y|≤ay) (hsz : |Real.sin z|≤az)
    (hsd : |Real.sin (x-y)|≤ad) (hsw : |Real.sin (y-z)|≤aw)
    (hmx : ax≤(13:ℝ)/100) (hmy : ay≤(13:ℝ)/100) (hmz : az≤(13:ℝ)/100) :
    PreparedContains P a b u v x y z := by
  have hst : |Real.sin (x-z)|≤ad+aw := by
    rw [show x-z=(x-y)+(y-z) by ring]
    exact (sine_add_abs (x-y) (y-z)).trans (add_le_add hsd hsw)
  have rx := sym_bound_sound hB.hax hsx
  have ry := sym_bound_sound hB.hay hsy
  have rz := sym_bound_sound hB.haz hsz
  have rd := sym_bound_sound hB.had hsd
  have rW := sym_bound_sound hB.haw hsw
  have rt := sym_bound_sound (Dyadic.add_sound hB.had hB.haw) hst
  cases hA : cosB B.a with
  | none => simp [prepare,hA] at h
  | some A =>
    cases hBB : cosB B.b with
    | none => simp [prepare,hA,hBB] at h
    | some BB =>
      cases hU : cosB B.u with
      | none => simp [prepare,hA,hBB,hU] at h
      | some U =>
        cases hV : cosB B.v with
        | none => simp [prepare,hA,hBB,hU,hV] at h
        | some V =>
          cases hcx : cosB (sym B.ax) with
          | none => simp [prepare,hA,hBB,hU,hV,hcx] at h
          | some cx =>
            cases hcy : cosB (sym B.ay) with
            | none => simp [prepare,hA,hBB,hU,hV,hcx,hcy] at h
            | some cy =>
              cases hcz : cosB (sym B.az) with
              | none => simp [prepare,hA,hBB,hU,hV,hcx,hcy,hcz] at h
              | some cz =>
                cases hcd : cosB (sym B.ad) with
                | none => simp [prepare,hA,hBB,hU,hV,hcx,hcy,hcz,hcd] at h
                | some cd =>
                  cases hcw : cosB (sym B.aw) with
                  | none => simp [prepare,hA,hBB,hU,hV,hcx,hcy,hcz,hcd,hcw] at h
                  | some cw =>
                    cases hct : cosB (sym (B.ad+B.aw)) with
                    | none => simp [prepare,hA,hBB,hU,hV,hcx,hcy,hcz,hcd,hcw,hct] at h
                    | some ct =>
                      simp [prepare,hA,hBB,hU,hV,hcx,hcy,hcz,hcd,hcw,hct] at h
                      subst P
                      exact ⟨hB.ha,hB.hb,hB.hu,hB.hv,hB.hH,
                        cosB_sound hA hB.ha ha,cosB_sound hBB hB.hb hb,
                        cosB_sound hU hB.hu hu,cosB_sound hV hB.hv hv,rx,ry,rz,rd,rW,rt,
                        cos_formula_sound hcx rx (principal_cos_pos hx).le,
                        cos_formula_sound hcy ry (principal_cos_pos hy).le,
                        cos_formula_sound hcz rz (principal_cos_pos hz).le,
                        cos_formula_sound hcd rd (cosine_difference_pos hx hy (hsx.trans hmx) (hsy.trans hmy)).le,
                        cos_formula_sound hcw rW (cosine_difference_pos hy hz (hsy.trans hmy) (hsz.trans hmz)).le,
                        cos_formula_sound hct rt (cosine_difference_pos hx hz (hsx.trans hmx) (hsz.trans hmz)).le⟩

end Sphere.Proofs.M721Work.TickForce
