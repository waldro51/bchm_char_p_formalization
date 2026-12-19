module

public import BCHM.Session5.MovShare
import BCHM.Session5.MovCovers
import BCHM.Session5.MovRayCost

/-! Compare a graph degree with the degree of the same ample class
on a curve in a model dominating the late graph. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV.MovingPlace
open Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X W U Z : Variety k}
    {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S} {P : LimitProblem π ζ}
    {t s m η : ℝ} {T : PositivePart P t} {S : PositivePart P s}
    {G G' : Polarized ζ} {z : Z.S} {y : S.C.S}
    {J : Marked S m η y} {A : Extraction J.v} {R : Tilt J A}

lemma Chart.frame (N : Chart S G' z) (hz : IsNormal Z.S) (Q : Curve Z)
    {u : Q.T.S ⟶ G'.W.S} (hu : u ≫ G'.a.f = Q.f)
    {L : Divisor Q.T} (hL : Restricts (u ≫ G'.b) G'.L L) :
    mapDeg Q (u ≫ N.q) S.L = L.sum (fun _ t => t) := by
  have h₀ : u ≫ G'.W.toSpec = Q.T.toSpec := by
    rw [← G'.a.projective.2,← Category.assoc,hu,Q.overK]
  have hk : (u ≫ G'.b) ≫ G'.Y.toSpec = Q.T.toSpec := by
    rw [Category.assoc,← N.eqb,N.b.projective.2,h₀]
  rw [← mapDegEval hz G'.normalY Q hk hL,
    mapDegRestriction hz G'.normalY S.stein.2.1 Q hk N.overK N.rel,
    Category.assoc,← N.eqb]

namespace Diagram
variable {D : Chart T G z} {N : Chart S G' z} {v : Place T.φ.Y}
    {M : Late R} (B : Diagram D N v M)

lemma destination (b : Modification W B.r.W) (C : Curve W)
    (Q : Curve Z) (g : C.T.S ⟶ Q.T.S)
    (hs : Function.Surjective g) (he : g ≫ Q.f = C.f ≫ b.f ≫ B.base)
    (hm : Meets Q z) :
    ∃ x y, ((C.f ≫ (chainMod b B.target).f) ≫ M.φ.ρ) x ≠
      ((C.f ≫ (chainMod b B.target).f) ≫ M.φ.ρ) y := by
  obtain ⟨x,hx⟩ := hm
  obtain ⟨w,hw⟩ := hs x
  have hw' : B.base (b.f (C.f w)) = z := by
    change (C.f ≫ b.f ≫ B.base) w = _
    rw [← he,Scheme.Hom.comp_apply,hw,hx]
  by_contra! h
  have hall (t : Q.T.S) : Q.f t = z := by
    obtain ⟨r,rfl⟩ := hs t
    rw [← Scheme.Hom.comp_apply,he]
    exact (B.link _).mpr ((h r w).trans ((B.link _).mp hw'))
  obtain ⟨a,c,hac⟩ := Q.nonconstant
  exact hac ((hall a).trans (hall c).symm)

lemma degreeOnCover (b : Modification W B.r.W) (hw : IsNormal W.S)
    (C : Curve W) (Q : Curve Z) (g : C.T.S ⟶ Q.T.S)
    (hs : Function.Surjective g) (he : g ≫ Q.f = C.f ≫ b.f ≫ B.base)
    (d : ℕ) (i : Q.T.F →+* C.T.F)
    (hi : C.T.S.fromSpecStalk (genericPoint C.T.S) ≫ g =
      Spec.map (CommRingCat.ofHom i) ≫ Q.T.S.fromSpecStalk (genericPoint Q.T.S))
    (hd : letI := i.toAlgebra; Module.finrank Q.T.F C.T.F = d)
    (hm : Meets Q z) {l : ℝ} (hl : GraphDegree G' Q l) :
    mapDeg C (C.f ≫ (chainMod b B.target).f) M.L = (d:ℝ)*l := by
  obtain ⟨u,⟨hu,_⟩,L,hL,rfl⟩ := hl
  obtain ⟨x,hx⟩ := hm
  obtain ⟨r,hr⟩ := hs x
  have hx' : u x = N.w := N.ua _ (by
    rw [← Scheme.Hom.comp_apply,hu,hx,N.src])
  have hv : C.f ≫ b.f ≫ B.l' = g ≫ u :=
    N.sameSource _ _ (by rw [Category.assoc,Category.assoc,B.second,Category.assoc,hu];exact he.symm)
      (x := r) (by rw [Scheme.Hom.comp_apply,hr,hx'])
  have hu' : u ≫ G'.W.toSpec = Q.T.toSpec := by
    rw [← G'.a.projective.2,← Category.assoc,hu,Q.overK]
  have hg : g ≫ Q.T.toSpec = C.T.toSpec := by
    rw [← Q.overK,← Category.assoc,he,Category.assoc,Category.assoc,
      B.baseProjective.2,b.projective.2,C.overK]
  have huq : (u ≫ N.q) ≫ S.C.toSpec = Q.T.toSpec := by rw [Category.assoc,N.qk,hu']
  have hq := N.frame P.contraction.2.1 Q hu hL
  have hp := mapDegRestriction hw M.φ.normal S.stein.2.1 C
    (show (C.f ≫ (chainMod b B.target).f) ≫ M.φ.Y.toSpec = C.T.toSpec by
      rw [Category.assoc,(chainMod b B.target).projective.2,C.overK]) M.φ.projective.2 M.pulls
  have eq : (C.f ≫ (chainMod b B.target).f) ≫ M.φ.ρ = g ≫ u ≫ N.q := by
    change (C.f ≫ b.f ≫ B.target.f) ≫ M.φ.ρ = _
    rw [Category.assoc,Category.assoc,← B.endLift,← Category.assoc b.f,← Category.assoc,hv,
      Category.assoc]
  rw [hp,eq,mapDegCover hw P.contraction.2.1 S.stein.2.1 C Q huq hg hs d i hi hd
    (ampleReal S.ample),hq]

end Diagram
end BCHM.NV.MovingPlace
end
