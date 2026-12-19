module

public import BCHM.Session5.MovLateDegree
public import BCHM.Session5.MovMarkChart
import BCHM.Session4.Places
import BCHM.Session5.DesModels
import BCHM.Session5.DropClasses

/-! A diagram recording both ample bases, the original and the tilted
valuation, and the common graph on which to compare positive parts. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV.MovingPlace
open Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X U Z : Variety k}
    {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S} {P : LimitProblem π ζ}
    {s t m η : ℝ} {T : PositivePart P t} {S : PositivePart P s}
    {G G' : Polarized ζ} {z : Z.S} {x : T.C.S} {y : S.C.S}
    {J : Marked S m η y} {A : Extraction J.v} {R : Tilt J A}

structure Diagram (D : Chart T G z) (N : Chart S G' z)
    (v : Place T.φ.Y) (M : Late R) where
  r : Transition T S
  d : Modification r.W M.φ.W
  e : d.f ≫ M.φ.a.f ≫ A.a.f = r.b.f
  E : Prime r.W
  marked : (chainMod d M.φ.b).f E.val = M.F.val
  value : ∀ f, ord E (r.c.pull f) = v.value f
  ys : y = N.y
  l : r.W.S ⟶ G.W.S
  l' : r.W.S ⟶ G'.W.S
  first : l ≫ G.a.f = r.a.f ≫ P.f
  second : l' ≫ G'.a.f = r.a.f ≫ P.f
  start : l ≫ D.q = r.c.f ≫ T.g
  finish : l' ≫ N.q = r.b.f ≫ S.g

lemma transported {M₀ : Variety k} (r : Transition T S) {W : Variety k} (p : Modification W r.W)
    (hw : IsNormal W.S) (d : Modification W M₀) (b : Modification M₀ S.φ.Y)
    (he : d.f ≫ b.f = p.f ≫ r.b.f) (E : Prime r.W)
    (hv : J.v = ⟨r.W,r.normal,r.b,E⟩) (Q : Prime M₀) (hq : IsNormal M₀.S)
    (hval : ∀ f, ord Q (b.pull f) = J.v.value f)
    (F : Prime W) (hF : p.f F.val = E.val) : d.f F.val = Q.val := by
  refine Session4.centreOfEqualOrder hq ⟨W,hw,d,F⟩ Q ?_
  intro f
  obtain ⟨f,rfl⟩ := b.pull.surjective f
  change ord F (d.pull (b.pull f)) = _
  rw [hval,hv,b.pull_comp d (chainMod p r.b) he,← r.b.pull_comp p (chainMod p r.b) rfl,
    p.ord_pull r.normal hw F E hF]
  rfl

set_option maxHeartbeats 2000000 in
lemma diagram (D : Chart T G z) (N : Chart S G' z)
    (v : Place T.φ.Y) (M : Late R) (hy : y = N.y) (r : Transition T S) (E : Prime r.W)
    (hv : J.v = ⟨r.W,r.normal,r.b,E⟩)
    (hval : ∀ f, ord E (r.c.pull f) = v.value f) : Nonempty (Diagram D N v M) := by
  obtain ⟨W,p,q,hw,h⟩ := commonModel S.φ.normal r.b (chainMod M.φ.a A.a)
  obtain ⟨Y,u,b,hY,hu⟩ := commonModel T.φ.normalW (chainMod p r.v) D.c
  obtain ⟨V,j,c,hV,hj⟩ := commonModel S.φ.normalW (chainMod (chainMod u p) r.u) N.c
  let pt := chainMod (chainMod j u) p
  let d := chainMod (chainMod j u) q
  let r' : Transition T S := ⟨V,hV,chainMod pt r.v,chainMod pt r.u,
    by
      change (pt.f ≫ r.v.f) ≫ T.φ.a.f = (pt.f ≫ r.u.f) ≫ S.φ.a.f
      rw [Category.assoc,r.comm,Category.assoc],r.nested⟩
  have h₁ : (j.f ≫ b.f) ≫ D.c.f = r'.v.f := by
    rw [Category.assoc,← hu]
    change j.f ≫ u.f ≫ p.f ≫ r.v.f = ((j.f ≫ u.f) ≫ p.f) ≫ r.v.f
    simp only [Category.assoc]
  have h₂ : c.f ≫ N.c.f = r'.u.f := by
    rw [← hj]
    change j.f ≫ (u.f ≫ p.f) ≫ r.u.f = ((j.f ≫ u.f) ≫ p.f) ≫ r.u.f
    simp only [Category.assoc]
  have h₃ : d.f ≫ M.φ.a.f ≫ A.a.f = pt.f ≫ r.b.f := by
    change ((j.f ≫ u.f) ≫ q.f) ≫ (chainMod M.φ.a A.a).f =
      ((j.f ≫ u.f) ≫ p.f) ≫ r.b.f
    rw [Category.assoc _ p.f,Category.assoc _ q.f,h]
  have h₄ : pt.f ≫ r.b.f = r'.b.f := (Category.assoc _ _ _).symm
  have h₅ : pt.f ≫ r.c.f = r'.c.f := (Category.assoc _ _ _).symm
  obtain ⟨F,hF,_⟩ := pt.primeOver r.normal E
  have he : d.f F.val = M.E.val := by
    refine transported r pt hV d (chainMod M.φ.a A.a) h₃ E hv M.E M.φ.normalW ?_ F hF
    intro f
    rw [← A.a.pull_comp M.φ.a _ rfl,M.φ.a.ord_pull A.normal M.φ.normalW M.E A.S M.mark,
      A.displays]
  refine ⟨⟨r',d,h₃.trans h₄,F,?_,?_,hy,(j.f ≫ b.f) ≫ D.r,c.f ≫ N.r,?_,?_,?_,?_⟩⟩
  · change M.φ.b.f (d.f F.val) = M.F.val
    rw [he,M.lift]
  · intro f
    rw [← r.c.pull_comp pt _ h₅,pt.ord_pull r.normal hV F E hF,hval]
  · rw [Category.assoc,D.hr,← Category.assoc,h₁,← Category.assoc]
    rfl
  · rw [Category.assoc,N.hr,← Category.assoc,h₂,← Category.assoc,← r'.comm]
    rfl
  · rw [Chart.q,Category.assoc,D.hr',← Category.assoc,h₁,← Category.assoc]
    rfl
  · rw [Chart.q,Category.assoc,N.hr',← Category.assoc,h₂,← Category.assoc]
    rfl

namespace Diagram
variable {D : Chart T G z} {N : Chart S G' z} {v : Place T.φ.Y}
    {M : Late R} (B : Diagram D N v M)

abbrev target := chainMod B.d M.φ.b
abbrev base := B.r.a.f ≫ P.f

lemma endMap : B.target.f ≫ M.φ.ρ = B.r.b.f ≫ S.g := by
  change (B.d.f ≫ M.φ.b.f) ≫ M.φ.ρ = _
  rw [Category.assoc,← M.φ.overBase,← B.e]
  simp only [Category.assoc]

lemma link (w : B.r.W.S) : B.base w = z ↔ M.φ.ρ (B.target.f w) = y := by
  have h : T.g (B.r.c.f w) = D.y ↔ S.g (B.r.b.f w) = N.y :=
    B.r.link D.corr N.corr w
  rw [← Scheme.Hom.comp_apply B.target.f M.φ.ρ,B.endMap]
  exact (D.corr _).trans (h.trans ⟨fun e => e.trans B.ys.symm,fun e => e.trans B.ys⟩)

lemma endLift : B.l' ≫ N.q = B.target.f ≫ M.φ.ρ := B.finish.trans B.endMap.symm

lemma comm : B.target.f ≫ M.φ.ρ ≫ S.b = B.r.c.f ≫ T.φ.ρ := by
  rw [← Category.assoc,B.endMap,Category.assoc,S.comp]
  exact B.r.map.overBase.symm

lemma baseProjective : ProjectiveOver B.base :=
  projectiveCompose B.r.a.projective P.contraction.1

lemma baseSurjective : Function.Surjective B.base :=
  P.contraction.2.2.1.comp (Resolution.surjective B.r.a)

end Diagram
end BCHM.NV.MovingPlace
end
