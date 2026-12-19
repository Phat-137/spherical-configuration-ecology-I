import SphereWork.M721.IntegerPosCert

/-! Hash-checked signed integer endpoints for the first near interval,
0 ≤ d ≤ 1/200, and its Q1 matrix in coordinates (K, J, D).
This theorem tests these actual numbers, independent of the native
verifier. It does not assert that all geometric inputs enter this matrix. -/
namespace Sphere.Proofs.M721Work

def firstNearQ1Matrix : IntervalSymmetric3 :=
  ⟨⟨61991626638702,62097498838635⟩,⟨63895189591117,64153074030867⟩,⟨1084675956055,1412019244197⟩,
    ⟨862437491690,1028570689390⟩,⟨-136576664266,53654943140⟩,⟨-694373492769,-399278602720⟩⟩

theorem firstNearQ1_integerWitness : integerPosCert firstNearQ1Matrix := by
  decide

theorem firstNearQ1_positive_on_matrix {a b c w f g x y z : ℝ}
    (ha : firstNearQ1Matrix.a.encloses a)
    (hb : firstNearQ1Matrix.b.encloses b)
    (hc : firstNearQ1Matrix.c.encloses c)
    (hw : firstNearQ1Matrix.w.encloses w)
    (hf : firstNearQ1Matrix.f.encloses f)
    (hg : firstNearQ1Matrix.g.encloses g)
    (hnz : x≠0 ∨ y≠0 ∨ z≠0) :
    0 < quad3 a b c w f g x y z :=
  integerPosCert_sound firstNearQ1_integerWitness ha hb hc hw hf hg hnz

end Sphere.Proofs.M721Work
