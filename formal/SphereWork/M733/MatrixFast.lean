import SphereWork.M733.KeepCell

/- Exact sparse evaluation of the 21 finite moments.
No approximation is added. The generic formulas and the thin ones are equal
as rational jets for arbitrary input, spans and moment indices. -/
namespace Sphere.M733Proof.Mid.MatrixFast
open QJet QForm Input
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem addZ (a : QJet) : a.add (QJet.fixed 0) = a := by
  simp [QJet.add,QJet.fixed]
theorem zAdd (a : QJet) : (QJet.fixed 0).add a = a := by
  simp [QJet.add,QJet.fixed]
theorem mulZ (a : QJet) : a.mul (QJet.fixed 0) = QJet.fixed 0 := by
  simp [QJet.mul,QJet.fixed,QJet.width,QJet.size]
theorem zScale (x : QJet) : x.scale 0 = QJet.fixed 0 := by
  simp [QJet.fixed,QJet.scale]
theorem mulScale (a : QJet) (b : ℚ) : (QJet.fixed b).mul a = a.scale b := by
  simp [QJet.mul,QJet.fixed,QJet.width,QJet.size,QJet.scale]

def meanProd (s : Span) (v : QJet) (k : ℕ) (q : QJet) : QJet :=
  if k ≤ 6 then (v.lowEven s.y k).mul q else
    let t := s.even (k+2)
    ⟨t.c*q.c, fun i => t.c*q.g i, t.r*q.width+|t.c| *q.r+|q.c| *t.r⟩

theorem meanProd_eq (s : Span) (v : QJet) (k : ℕ) (q : QJet) :
    meanProd s v k q = (s.mean v k).mul q := by
  unfold meanProd Span.mean
  split
  · rfl
  · simp [Span.even,QJet.interval,QJet.scale,QJet.mul,QJet.width,QJet.size]

def oddProd (s : Span) (k : ℕ) (q : QJet) : QJet :=
  ⟨0,fun _ => 0,(s.odd (k+2)).r * (q.width + |q.c|)⟩

theorem oddProd_eq (s : Span) (k : ℕ) (q : QJet) :
    oddProd s k q = (s.odd (k+2)).mul q := by
  simp [oddProd,Span.odd,QJet.interval,QJet.scale,QJet.mul,QJet.width,QJet.size]
  ring

variable (a : Input) (s : Fin 10 → Span) (k : ℕ)

def part0 : QForm :=
  ⟨(a.w0R.hh.scale ((s 0).small (k+2))),
   (QJet.fixed 0),
   (QJet.fixed 0),
   (QJet.fixed 0),
   (QJet.fixed 0),
   (QJet.fixed 0),
   (meanProd (s 0) a.v0 k a.l0.B),
   ((meanProd (s 0) a.v0 k a.l0.C).add (oddProd (s 0) k a.d0.C)),
   (QJet.fixed 0)⟩
theorem part0_eq : (s 0).term a.v0 a.l0 a.d0 a.w0R k = part0 a s k := by
  simp only [Span.term,part0,meanProd_eq,Input.l0,Input.d0,Input.w0R,oddProd_eq,
    Input.alphaR,Input.sigR,
    QForm.baseB,QForm.baseC,
    QForm.times,QForm.plus,QForm.sq,mulZ,addZ,zAdd,mulScale]

def part1 : QForm :=
  ⟨(QJet.fixed 0),
   (QJet.fixed 0),
   ((meanProd (s 1) a.v1 k a.l1.kk).add (a.w1R.kk.scale ((s 1).small (k+2)))),
   (QJet.fixed 0),
   (a.w1R.kd.scale ((s 1).small (k+2))),
   ((meanProd (s 1) a.v1 k a.l1.dd).add (a.w1R.dd.scale ((s 1).small (k+2)))),
   ((meanProd (s 1) a.v1 k a.l1.B).add (oddProd (s 1) k a.d1.B)),
   (QJet.fixed 0),
   ((meanProd (s 1) a.v1 k a.l1.M).add (oddProd (s 1) k a.d1.M))⟩
theorem part1_eq : (s 1).term a.v1 a.l1 a.d1 a.w1R k = part1 a s k := by
  simp only [Span.term,part1,meanProd_eq,Input.l1,Input.d1,Input.w1R,oddProd_eq,
    Input.tauR,Input.gammaR,
    QForm.basekk,QForm.basedd,QForm.baseB,QForm.baseM,
    QForm.times,QForm.plus,QForm.sq,mulZ,addZ,zAdd,zScale,mulScale]

def part2 : QForm :=
  ⟨(QJet.fixed 0),
   (QJet.fixed 0),
   (meanProd (s 2) a.v2 k a.l2.kk),
   (QJet.fixed 0),
   (meanProd (s 2) a.v2 k a.l2.kd),
   (meanProd (s 2) a.v2 k a.l2.dd),
   (meanProd (s 2) a.v2 k a.l2.B),
   (QJet.fixed 0),
   (meanProd (s 2) a.v2 k a.l2.M)⟩
theorem part2_eq : (s 2).term a.v2 a.l2 nilForm nilForm k = part2 a s k := by
  simp only [Span.term,part2,meanProd_eq,Input.l2,
    Input.epsR,Input.vvR,Input.tauR,Input.gammaR,Input.nilForm,
    QForm.basekk,QForm.basedd,QForm.baseB,QForm.baseM,
    QForm.times,QForm.plus,QForm.sq,mulZ,addZ,zAdd,zScale,mulScale]

def part3 : QForm :=
  ⟨(QJet.fixed 0),
   (QJet.fixed 0),
   (a.w3R.kk.scale ((s 3).small (k+2))),
   (QJet.fixed 0),
   (a.w3R.kd.scale ((s 3).small (k+2))),
   (a.w3R.dd.scale ((s 3).small (k+2))),
   (meanProd (s 3) a.v3 k a.l3.B),
   ((meanProd (s 3) a.v3 k a.l3.C).add (oddProd (s 3) k a.d3.C)),
   (meanProd (s 3) a.v3 k a.l3.M)⟩
theorem part3_eq : (s 3).term a.v3 a.l3 a.d3 a.w3R k = part3 a s k := by
  simp only [Span.term,part3,meanProd_eq,Input.l3,Input.d3,Input.w3R,oddProd_eq,
    Input.sigR,
    QForm.baseB,QForm.baseC,QForm.baseM,
    QForm.times,QForm.plus,QForm.sq,mulZ,addZ,zAdd,zScale,mulScale]

def part4 : QForm :=
  ⟨(((meanProd (s 4) a.v4 k a.l4.hh).add (oddProd (s 4) k a.d4.hh)).add (a.w4R.hh.scale ((s 4).small (k+2)))),
   ((meanProd (s 4) a.v4 k a.l4.hk).add (a.w4R.hk.scale ((s 4).small (k+2)))),
   (((meanProd (s 4) a.v4 k a.l4.kk).add (oddProd (s 4) k a.d4.kk)).add (a.w4R.kk.scale ((s 4).small (k+2)))),
   (a.w4R.hd.scale ((s 4).small (k+2))),
   (((meanProd (s 4) a.v4 k a.l4.kd).add (oddProd (s 4) k a.d4.kd)).add (a.w4R.kd.scale ((s 4).small (k+2)))),
   (((meanProd (s 4) a.v4 k a.l4.dd).add (oddProd (s 4) k a.d4.dd)).add (a.w4R.dd.scale ((s 4).small (k+2)))),
   ((meanProd (s 4) a.v4 k a.l4.B).add (oddProd (s 4) k a.d4.B)),
   ((meanProd (s 4) a.v4 k a.l4.C).add (oddProd (s 4) k a.d4.C)),
   ((meanProd (s 4) a.v4 k a.l4.M).add (oddProd (s 4) k a.d4.M))⟩
theorem part4_eq : (s 4).term a.v4 a.l4 a.d4 a.w4R k = part4 a s k := by
  simp only [Span.term,part4,meanProd_eq,Input.l4,Input.d4,Input.w4R,oddProd_eq,
    Input.epsR,Input.uuR,Input.vvR,Input.alphaR,Input.tauR,Input.gammaR,Input.rhoR,
    QForm.basehh,QForm.basehk,QForm.basekk,QForm.basedd,QForm.baseB,QForm.baseC,QForm.baseM,
    QForm.times,QForm.plus,QForm.sq,mulZ,addZ,zAdd,zScale,mulScale]

def part5 : QForm :=
  ⟨(QJet.fixed 0),
   (QJet.fixed 0),
   (QJet.fixed 0),
   (QJet.fixed 0),
   (QJet.fixed 0),
   (QJet.fixed 0),
   (QJet.fixed 0),
   (meanProd (s 5) a.v5 k a.l5.C),
   (QJet.fixed 0)⟩
theorem part5_eq : (s 5).term a.v5 a.l5 nilForm nilForm k = part5 a s k := by
  simp only [Span.term,part5,meanProd_eq,Input.l5,
    Input.nilForm,
    QForm.baseB,QForm.baseC,
    QForm.times,QForm.plus,mulZ,addZ,zScale,mulScale]

def part6 : QForm :=
  ⟨(meanProd (s 6) a.v6 k a.l6.hh),
   (QJet.fixed 0),
   (QJet.fixed 0),
   (QJet.fixed 0),
   (QJet.fixed 0),
   (QJet.fixed 0),
   (meanProd (s 6) a.v6 k a.l6.B),
   (meanProd (s 6) a.v6 k a.l6.C),
   (QJet.fixed 0)⟩
theorem part6_eq : (s 6).term a.v6 a.l6 nilForm nilForm k = part6 a s k := by
  simp only [Span.term,part6,meanProd_eq,Input.l6,
    Input.alphaR,Input.nilForm,
    QForm.basehh,QForm.baseB,QForm.baseC,
    QForm.times,QForm.plus,mulZ,addZ,zAdd,zScale,mulScale]

def part7 : QForm :=
  ⟨(QJet.fixed 0),
   (QJet.fixed 0),
   (meanProd (s 7) a.v7 k a.l7.kk),
   (QJet.fixed 0),
   (meanProd (s 7) a.v7 k a.l7.kd),
   (meanProd (s 7) a.v7 k a.l7.dd),
   (meanProd (s 7) a.v7 k a.l7.B),
   (QJet.fixed 0),
   (meanProd (s 7) a.v7 k a.l7.M)⟩
theorem part7_eq : (s 7).term a.v7 a.l7 nilForm nilForm k = part7 a s k := by
  simp only [Span.term,part7,meanProd_eq,Input.l7,
    Input.epsR,Input.vvR,Input.tauR,Input.gammaR,Input.nilForm,
    QForm.basekk,QForm.basedd,QForm.baseB,QForm.baseM,
    QForm.times,QForm.plus,QForm.sq,mulZ,addZ,zAdd,zScale,mulScale]

def part8 : QForm :=
  ⟨(QJet.fixed 0),
   (QJet.fixed 0),
   (a.w8R.kk.scale ((s 8).small (k+2))),
   (QJet.fixed 0),
   (a.w8R.kd.scale ((s 8).small (k+2))),
   (a.w8R.dd.scale ((s 8).small (k+2))),
   (meanProd (s 8) a.v8 k a.l8.B),
   ((meanProd (s 8) a.v8 k a.l8.C).add (oddProd (s 8) k a.d8.C)),
   (meanProd (s 8) a.v8 k a.l8.M)⟩
theorem part8_eq : (s 8).term a.v8 a.l8 a.d8 a.w8R k = part8 a s k := by
  simp only [Span.term,part8,meanProd_eq,Input.l8,Input.d8,Input.w8R,oddProd_eq,
    Input.sigR,
    QForm.baseB,QForm.baseC,QForm.baseM,
    QForm.times,QForm.plus,QForm.sq,mulZ,addZ,zAdd,zScale,mulScale]

def part9 : QForm :=
  ⟨(((meanProd (s 9) a.v9 k a.l9.hh).add (oddProd (s 9) k a.d9.hh)).add (a.w9R.hh.scale ((s 9).small (k+2)))),
   ((meanProd (s 9) a.v9 k a.l9.hk).add (a.w9R.hk.scale ((s 9).small (k+2)))),
   (((meanProd (s 9) a.v9 k a.l9.kk).add (oddProd (s 9) k a.d9.kk)).add (a.w9R.kk.scale ((s 9).small (k+2)))),
   (a.w9R.hd.scale ((s 9).small (k+2))),
   (((meanProd (s 9) a.v9 k a.l9.kd).add (oddProd (s 9) k a.d9.kd)).add (a.w9R.kd.scale ((s 9).small (k+2)))),
   (((meanProd (s 9) a.v9 k a.l9.dd).add (oddProd (s 9) k a.d9.dd)).add (a.w9R.dd.scale ((s 9).small (k+2)))),
   ((meanProd (s 9) a.v9 k a.l9.B).add (oddProd (s 9) k a.d9.B)),
   ((meanProd (s 9) a.v9 k a.l9.C).add (oddProd (s 9) k a.d9.C)),
   ((meanProd (s 9) a.v9 k a.l9.M).add (oddProd (s 9) k a.d9.M))⟩
theorem part9_eq : (s 9).term a.v9 a.l9 a.d9 a.w9R k = part9 a s k := by
  simp only [Span.term,part9,meanProd_eq,Input.l9,Input.d9,Input.w9R,oddProd_eq,
    Input.epsR,Input.uuR,Input.vvR,Input.alphaR,Input.tauR,Input.gammaR,Input.rhoR,
    QForm.basehh,QForm.basehk,QForm.basekk,QForm.basedd,QForm.baseB,QForm.baseC,QForm.baseM,
    QForm.times,QForm.plus,QForm.sq,mulZ,addZ,zAdd,zScale,mulScale]

def row : QForm :=
  ⟨(((((part0 a s k).hh.scale 4).add ((part4 a s k).hh.scale 4)).add ((part6 a s k).hh.scale 1)).add ((part9 a s k).hh.scale 4)),
   (((part4 a s k).hk.scale 4).add ((part9 a s k).hk.scale 4)),
   ((((((((part1 a s k).kk.scale 2).add ((part2 a s k).kk.scale 2)).add ((part3 a s k).kk.scale 4)).add ((part4 a s k).kk.scale 4)).add ((part7 a s k).kk.scale 2)).add ((part8 a s k).kk.scale 4)).add ((part9 a s k).kk.scale 4)),
   (((part4 a s k).hd.scale 4).add ((part9 a s k).hd.scale 4)),
   ((((((((part1 a s k).kd.scale 2).add ((part2 a s k).kd.scale 2)).add ((part3 a s k).kd.scale 4)).add ((part4 a s k).kd.scale 4)).add ((part7 a s k).kd.scale 2)).add ((part8 a s k).kd.scale 4)).add ((part9 a s k).kd.scale 4)),
   ((((((((part1 a s k).dd.scale 2).add ((part2 a s k).dd.scale 2)).add ((part3 a s k).dd.scale 4)).add ((part4 a s k).dd.scale 4)).add ((part7 a s k).dd.scale 2)).add ((part8 a s k).dd.scale 4)).add ((part9 a s k).dd.scale 4)),
   ((((((((((part0 a s k).B.scale 4).add ((part1 a s k).B.scale 2)).add ((part2 a s k).B.scale 2)).add ((part3 a s k).B.scale 4)).add ((part4 a s k).B.scale 4)).add ((part6 a s k).B.scale 1)).add ((part7 a s k).B.scale 2)).add ((part8 a s k).B.scale 4)).add ((part9 a s k).B.scale 4)),
   ((((((((part0 a s k).C.scale 4).add ((part3 a s k).C.scale 4)).add ((part4 a s k).C.scale 4)).add ((part5 a s k).C.scale 1)).add ((part6 a s k).C.scale 1)).add ((part8 a s k).C.scale 4)).add ((part9 a s k).C.scale 4)),
   ((((((((part1 a s k).M.scale 2).add ((part2 a s k).M.scale 2)).add ((part3 a s k).M.scale 4)).add ((part4 a s k).M.scale 4)).add ((part7 a s k).M.scale 2)).add ((part8 a s k).M.scale 4)).add ((part9 a s k).M.scale 4))⟩
theorem row_eq : a.finiteRow s k = row a s k := by
  simp only [Input.finiteRow,part0_eq,part1_eq,part2_eq,part3_eq,part4_eq,part5_eq,part6_eq,part7_eq,part8_eq,part9_eq]
  simp only [row,part0,part1,part2,part3,part4,part5,part6,part7,part8,part9,
    QForm.times,QForm.plus,mulZ,addZ,zAdd,mulScale]
#print axioms row_eq
end Sphere.M733Proof.Mid.MatrixFast
