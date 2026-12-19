module

public import BCHM.Session4.ExRestoreExtraction
import BCHM.Session4.Places
import BCHM.Session4.ExGraph
import BCHM.Session4.ExPullback
import BCHM.Session2.ResolutionStalk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical
universe u
namespace BCHM.Session4

variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}
    (φ : BirationalContraction π) {Y R : Variety k} (g : Modification Y φ.Y)
    (hy : IsNormal Y.S) (r : Modification R φ.W) (s : Modification R Y)
    (hR : IsNormal R.S) (hc : r.f ≫ φ.b.f = s.f ≫ g.f)

include hy hR hc in
/-- Comparing a prime over an extracted divisor with its marked prime
identifies the centre in the old comparison graph. -/
theorem centreOnOldGraph (F : Prime R) (E : Prime φ.W) (Q : Prime Y)
    (hQ : s.f F.val = Q.val)
    (hEq : ∀ t, ord Q (g.pull t) = ord E (φ.b.pull t)) : r.f F.val = E.val := by
  apply centreOfEqualOrder φ.normalW ⟨R,hR,r,F⟩ E
  intro t
  obtain ⟨u,rfl⟩ := φ.b.pull.surjective t
  have hMaps := modificationEqOfMap (composeModification r φ.b) (composeModification s g) hc
  change ord F ((composeModification r φ.b).pull u) = ord E (φ.b.pull u)
  rw [hMaps]
  change ord F (s.pull (g.pull u)) = _
  rw [s.ord_pull hy hR F Q hQ,hEq]

/-- If every recovered exceptional prime was a source prime on the
original graph, the refined map remains a birational contraction. -/
abbrev contractionAfterExtraction
    (hMarks : ∀ Q : Prime Y, Exceptional g Q →
      ∃ E : Prime φ.W, ¬ Exceptional φ.a E ∧ ∀ t, ord Q (g.pull t) = ord E (φ.b.pull t)) :
    BirationalContraction π where
  Y := Y
  normal := hy
  ρ := g.f ≫ φ.ρ
  projective := ⟨IsProjectiveMorphism.comp g.projective.1 φ.projective.1,
    by rw [Category.assoc,φ.projective.2,g.projective.2]⟩
  W := R
  normalW := hR
  a := composeModification r φ.a
  b := s
  overBase := by
    change (r.f ≫ φ.a.f) ≫ π = s.f ≫ g.f ≫ φ.ρ
    rw [Category.assoc,φ.overBase,← Category.assoc,hc,Category.assoc]
  noExtraction := by
    intro F hF
    let Q : Prime Y := ⟨s.f F.val,hF⟩
    by_cases hQ : Exceptional g Q
    · obtain ⟨E,hE,hEq⟩ := hMarks Q hQ
      change Order.coheight (φ.a.f (r.f F.val)) = 1
      rw [centreOnOldGraph φ g hy r s hR hc F E Q rfl hEq]
      exact Classical.not_not.mp hE
    · have hE₀ : Order.coheight (φ.b.f (r.f F.val)) = 1 := by
        rw [← Scheme.Hom.comp_apply,hc,Scheme.Hom.comp_apply]
        exact Classical.not_not.mp hQ
      let E : Prime φ.W :=
        ⟨r.f F.val, Resolution.coheight_one φ.b φ.normal _ hE₀⟩
      exact φ.noExtraction E hE₀

/-- For a prime retained by the old target, strict transform through the
extraction amounts to ordinary pushforward. At a restored prime use its
marked coefficient directly. -/
theorem transformsAfterExtraction (hx : IsNormal X.S)
    (hMarks : ∀ Q : Prime Y, Exceptional g Q →
      ∃ E : Prime φ.W, ¬ Exceptional φ.a E ∧ ∀ t, ord Q (g.pull t) = ord E (φ.b.pull t))
    {D : Divisor X} {G : Divisor φ.Y} {H : Divisor Y}
    (ht : TransformsTo φ D G) (hp : PushesTo g H G)
    (hRestore : ∀ (Q : Prime Y) (hQ : Exceptional g Q) (E : Prime φ.W) (P : Prime X),
      φ.a.f E.val = P.val → (∀ t, ord Q (g.pull t) = ord E (φ.b.pull t)) → H Q = D P) :
    TransformsTo (contractionAfterExtraction φ g hy r s hR hc hMarks) D H := by
  intro F P Q hP hQ
  change φ.a.f (r.f F.val) = P.val at hP
  have he : φ.b.f (r.f F.val) = g.f Q.val := by
    rw [← Scheme.Hom.comp_apply,hc,Scheme.Hom.comp_apply,hQ]
  let E : Prime φ.W := ⟨r.f F.val,Resolution.coheight_one φ.a hx _ (hP.symm ▸ P.property)⟩
  by_cases hQ' : Exceptional g Q
  · apply hRestore Q hQ' E P hP
    intro t
    have hMaps := modificationEqOfMap (composeModification r φ.b) (composeModification s g) hc
    rw [← s.ord_pull hy hR F Q hQ,← r.ord_pull φ.normalW hR F E rfl]
    exact congrArg (ord F) (congrArg (fun a : Modification R φ.Y => a.pull t) hMaps).symm
  · let S : Prime φ.Y := ⟨g.f Q.val,Classical.not_not.mp hQ'⟩
    exact (hp S Q rfl).trans (ht E P S hP he)

/-- A lost prime with zero comparison has the discrepancy prescribed by
its coefficient on the original variety. -/
theorem discrepancyOfGraphZero [IsAlgClosed k] {K B : Divisor X} {L G : Divisor φ.Y}
    (h : SubPair K B) (_h' : SubPair L G) (ht : TransformsTo φ K L)
    {M N : Divisor φ.W} (hM : PullsTo φ.a (K+B) M) (hN : PullsTo φ.b (L+G) N)
    (E : Prime φ.W) (P : Prime X) (hP : φ.a.f E.val = P.val) (he : M E = N E) :
    LogDiscrepancy φ.b L G E (1-B P) := by
  obtain ⟨J,⟨hJ,hJp⟩,_⟩ := canonicalLift φ.a h.1 φ.normalW K h.2.1
  have hJq : PushesTo φ.b J L := by
    intro Q F hQ
    let Q₀ : Prime X := ⟨_,φ.noExtraction F (hQ.symm ▸ Q.property)⟩
    exact (hJp Q₀ F rfl).trans (ht F Q₀ Q rfl hQ).symm
  refine ⟨J,hJ,hJq,?_⟩
  have hm := (hM.pushesTo h.1 φ.normalW) P E hP
  rw [show 1+J E-(1-B P) = (K+B) P by
    simp only [Finsupp.add_apply,hJp P E hP]
    ring, ← hm, he]
  exact hN E

include hy in
/-- The pullback of a nef adjoint along the crepant extraction remains nef
over the original base. -/
theorem nefAfterExtraction [IsAlgClosed k] {L : Divisor φ.Y} {G : Divisor Y}
    (hL : Nef φ.ρ L) (hG : PullsTo g L G) : Nef (g.f ≫ φ.ρ) G := by
  have hProj : ProjectiveOver (g.f ≫ φ.ρ) := ⟨IsProjectiveMorphism.comp g.projective.1
    φ.projective.1, by rw [Category.assoc,φ.projective.2,g.projective.2]⟩
  have hReal := pullRCartier g φ.normal hy hL.1 hG
  refine (nefCurveCriterion _ hProj hy _ hReal).mpr fun Z hZ => ?_
  by_cases hv : Z.Vertical g.f
  · exact (degreePullConstant g φ.normal hy Z hv hL.1 hG).symm ▸ le_rfl
  · have hnc : ∃ x y : Z.T.S, g.f (Z.f x) ≠ g.f (Z.f y) := by
      simpa only [Curve.Vertical, not_forall] using hv
    rw [degreePullNonconstant g φ.normal hy Z hnc hL.1 hG]
    exact (nefCurveCriterion _ φ.projective φ.normal _ hL.1).mp hL _ hZ

include hy hR hc in
/-- Conversely, a prime carrying the normalized order of a recovered
prime is retained on the refined graph. -/
theorem centreOnRestoredModel (F : Prime R) (E : Prime φ.W) (Q : Prime Y)
    (hE : r.f F.val = E.val)
    (hEq : ∀ t, ord Q (g.pull t) = ord E (φ.b.pull t)) : s.f F.val = Q.val := by
  apply centreOfEqualOrder hy ⟨R,hR,s,F⟩ Q
  intro t
  obtain ⟨u,rfl⟩ := g.pull.surjective t
  have hMaps := modificationEqOfMap (composeModification r φ.b) (composeModification s g) hc
  change ord F ((composeModification s g).pull u) = ord Q (g.pull u)
  rw [← hMaps]
  change ord F (r.pull (φ.b.pull u)) = _
  rw [r.ord_pull φ.normalW hR F E hE,hEq]

/-- Compatible canonical divisors retain their coefficients through the
refined graph, including at the restored primes. -/
theorem canonicalAfterExtraction [IsAlgClosed k] (hx : IsNormal X.S)
    (hMarks : ∀ Q : Prime Y, Exceptional g Q →
      ∃ E : Prime φ.W, ¬ Exceptional φ.a E ∧ ∀ t, ord Q (g.pull t) = ord E (φ.b.pull t))
    {D : Divisor X} {L : Divisor φ.Y} {K : Divisor Y}
    (hD : IsCanonical D) (hL : IsCanonical L) (hK : IsCanonical K)
    (ht : TransformsTo φ D L) (hKp : PushesTo g K L) :
    TransformsTo (contractionAfterExtraction φ g hy r s hR hc hMarks) D K := by
  obtain ⟨M,⟨hM,hMp⟩,_⟩ := canonicalLift φ.a hx φ.normalW D hD
  have hMp' : PushesTo φ.b M L := by
    intro Q E hQ
    let P : Prime X := ⟨_,φ.noExtraction E (hQ.symm ▸ Q.property)⟩
    exact (hMp P E rfl).trans (ht E P Q rfl hQ).symm
  obtain ⟨A,⟨hA,hAp⟩,_⟩ := canonicalLift r φ.normalW hR M hM
  obtain ⟨B,⟨hB,hBp⟩,_⟩ := canonicalLift s hy hR K hK
  let f₀ := composeModification r φ.b
  let f₁ := composeModification s g
  have hA₀ : PushesTo f₀ A L := pushesComposite r φ.b φ.normal hAp hMp'
  have hB₁ : PushesTo f₁ B L := pushesComposite s g φ.normal hBp hKp
  rw [← modificationEqOfMap f₀ f₁ hc] at hB₁
  have he := (canonicalLift f₀ φ.normal hR L hL).unique ⟨hA,hA₀⟩ ⟨hB,hB₁⟩
  have hAX := pushesComposite r φ.a hx hAp hMp
  intro E P Q hP hQ
  exact (hBp Q E hQ).symm.trans ((congrArg (fun D : Divisor R => D E) he).symm.trans (hAX P E hP))

end BCHM.Session4
end
end
