module

public import BCHM.Session4.ExDimension
import BCHM.Session4.ExPullback

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory
universe u
namespace BCHM.Session4

variable {k : Type u} [Field k] {X Y Z : Variety k}

/-- A projective factor of a marked modification inherits its marking
when the other factor is itself a modification. -/
def factorModification (a : Modification Y X) (f : Modification Y Z) (q : Z.S ⟶ X.S)
    (hproj : ProjectiveOver q) (hcomp : f.f ≫ q = a.f) : Modification Z X where
  f := q
  projective := hproj
  pull := a.pull.trans f.pull.symm
  generic := by
    have hi : Spec.map (CommRingCat.ofHom f.pull.symm.toRingHom) ≫
        Y.S.fromSpecStalk (genericPoint Y.S) ≫ f.f = Z.S.fromSpecStalk (genericPoint Z.S) := by
      rw [f.generic,← Category.assoc,← Spec.map_comp]
      have he : CommRingCat.ofHom f.pull.toRingHom ≫ CommRingCat.ofHom f.pull.symm.toRingHom =
          𝟙 Z.S.functionField := by
        apply CommRingCat.hom_ext
        exact RingHom.ext fun z => f.pull.symm_apply_apply z
      erw [he,Spec.map_id,Category.id_comp]
    rw [← hi,Category.assoc,Category.assoc,hcomp,a.generic,← Category.assoc,← Spec.map_comp]
    rfl

/-- The pullback of a divisor from the original base transforms through a
wall. At each retained prime both coefficients come from the same wall prime. -/
theorem transformsBasePullback (f : Modification Y Z) (φ : BirationalContraction f.f)
    (g : Modification φ.Y Z) (hg : g.f = φ.ρ) (hs : Small g) (q : Modification Z X)
    (hx : IsNormal X.S) (hy : IsNormal Y.S) (hz : IsNormal Z.S)
    {D : Divisor X} {M : Divisor Y} {N : Divisor φ.Y} (hD : RCartier D)
    (hM : PullsTo (composeModification f q) D M) (hN : PullsTo (composeModification g q) D N) :
    TransformsTo φ M N := by
  obtain ⟨F, hF, hFr, _⟩ := pullbackExists hx hz q D hD
  obtain ⟨A, hA, _, hAp⟩ := pullbackExists hz hy f F hFr
  obtain ⟨B, hB, _, hBp⟩ := pullbackExists hz φ.normal g F hFr
  have hA' := pullbackComposite q f (composeModification f q) rfl hx hz hy _ _ _ hD hF hA
  have hB' := pullbackComposite q g (composeModification g q) rfl hx hz φ.normal _ _ _ hD hF hB
  rw [samePullback _ hx hy hD hM hA', samePullback _ hx φ.normal hD hN hB']
  intro E P Q hP hQ
  let I : Prime Z := ⟨g.f Q.val, hs Q⟩
  have hI : f.f P.val = I.val := by
    change f.f P.val = g.f Q.val
    rw [← hP, ← hQ, ← Scheme.Hom.comp_apply, φ.overBase, Scheme.Hom.comp_apply, hg]
  exact (hBp I Q rfl).trans (hAp I P hI).symm

/-- The original base pullback has the same coefficients at retained
primes on any two marked models over that base. -/
theorem transformsOriginalPullback (a : Modification Y X) (φ : BirationalContraction a.f)
    (b : Modification φ.Y X) (hb : b.f = φ.ρ) (hx : IsNormal X.S) (hy : IsNormal Y.S)
    {D : Divisor X} {M : Divisor Y} {N : Divisor φ.Y} (hD : RCartier D)
    (hM : PullsTo a D M) (hN : PullsTo b D N) : TransformsTo φ M N := by
  let a₀ := composeModification φ.a a
  let b₀ := composeModification φ.b b
  have hc : a₀.f = b₀.f := by
    change φ.a.f ≫ a.f = φ.b.f ≫ b.f
    rw [hb,φ.overBase]
  obtain ⟨A,hA,_,hAp⟩ := pullbackExists hy φ.normalW φ.a M
    (pullRCartier a hx hy hD hM)
  obtain ⟨B,hB,_,hBp⟩ := pullbackExists φ.normal φ.normalW φ.b N
    (pullRCartier b hx φ.normal hD hN)
  have hA' := pullbackComposite a φ.a a₀ rfl hx hy φ.normalW _ _ _ hD hM hA
  have hB' := pullbackComposite b φ.b b₀ rfl hx φ.normal φ.normalW _ _ _ hD hN hB
  rw [← modificationEqOfMap a₀ b₀ hc] at hB'
  have hEq := samePullback a₀ hx φ.normalW hD hA' hB'
  intro E P Q hP hQ
  exact (hBp Q E hQ).symm.trans ((congrArg (fun T : Divisor φ.W => T E) hEq).symm.trans (hAp P E hP))

/-- For a retained prime the source and target markings have the same
centre on the original variety. -/
theorem sameOriginalCentre (a : Modification Y X) (φ : BirationalContraction a.f)
    (b : Modification φ.Y X) (hb : b.f = φ.ρ) (E : Prime φ.W) (P : Prime Y) (Q : Prime φ.Y)
    (hP : φ.a.f E.val = P.val) (hQ : φ.b.f E.val = Q.val) : a.f P.val = b.f Q.val := by
  rw [← hP,← hQ,← Scheme.Hom.comp_apply,φ.overBase,Scheme.Hom.comp_apply,hb]

/-- The original pushforward is preserved under a strict transform over
the original variety. -/
theorem pushesStrictOverOriginal (a : Modification Y X) (φ : BirationalContraction a.f)
    (b : Modification φ.Y X) (hb : b.f = φ.ρ) {D : Divisor Y} {G : Divisor φ.Y} {H : Divisor X}
    (ht : TransformsTo φ D G) (hp : PushesTo a D H) : PushesTo b G H := by
  intro P Q hP
  obtain ⟨E,hE⟩ := (φ.b.primeOver φ.normal Q).exists
  let Q₀ : Prime Y := ⟨φ.a.f E.val,φ.noExtraction E (hE.symm ▸ Q.property)⟩
  exact (ht E Q₀ Q rfl hE).trans (hp P Q₀ ((sameOriginalCentre a φ b hb E Q₀ Q rfl hE).trans hP))

end BCHM.Session4
end
end
