module

public import BCHM.Session5.PencilEstimate
public import BCHM.Session5.PencilTransfer
public import BCHM.Session5.MovLifts
import BCHM.Session4.DirAmple
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! The mixed degree estimate, via projection of a general member of a
pencil on the target. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NR.Projection
open Bounded Session1 NV NV.Increment
variable {k : Type u} [Field k] [IsAlgClosed k] {X W U : Variety k} {π : X.S ⟶ U.S}
attribute [local instance] Variety.scalars

theorem mixedWithGrowth (hπ : ProjectiveOver π) (G : Polarized π)
    (f : W.S ⟶ X.S) (hk : f ≫ X.toSpec = W.toSpec)
    (hvertical : ∀ x y : W.S, π (f x) = π (f y))
    (hw : IsNormal W.S) (hp : IsHProjective W.toSpec) {H : Divisor W}
    (hh : VeryAmple H) {d : ℝ} (hm : MixedDegree G f H d)
    (C : Curve X) (c : C.T.S ⟶ W.S) (hc : c ≫ f = C.f)
    {A : Divisor C.T} (ha : Restricts c H A)
    (hr : IsoAt G.a.f (C.f (genericPoint C.T.S)))
    (growth : ∀ {T : Variety k} {n : ℕ}, IsNormal T.S → IsHProjective T.toSpec →
      ∀ I : IntersectionForm T (n+1),
        (∀ D : Divisor T, Module.Finite k (Submodule.span k (complete D 1))) ∧
        ∀ D : Divisor T, AbsNef D → Normalized I D) :
    ∃ e : ℝ, GraphDegree G C e ∧ 0 ≤ e ∧ e ≤ d * A.sum (fun _ t => t) := by
  obtain ⟨T,a,h,P,D,n,I,ht,hh',_,hP,hD,hq⟩ := hm
  have hpt : IsHProjective T.toSpec := by
    rw [← a.projective.2]
    exact IsProjectiveMorphism.comp a.projective.1 hp
  have hck : c ≫ W.toSpec = C.T.toSpec := by rw [← hk,← Category.assoc,hc,C.overK]
  have hcn : ∃ x y, c x ≠ c y := by
    obtain ⟨x,y,hne⟩ := C.nonconstant
    rw [← hc] at hne
    exact ⟨x,y,fun e => hne (congrArg f e)⟩
  let F : Curve W := ⟨C.T,C.normal,C.dim,C.proper,c,hck,hcn⟩
  obtain ⟨O,hO,hi⟩ := hr
  have := isProper_of_isProjectiveMorphism _ G.a.projective.1
  obtain ⟨l,hl⟩ := liftCurveOverOpen C G.a.f O hO
  have hli : l ≫ G.a.f = c ≫ f := hl.trans hc.symm
  have hi' : IsoAt G.a.f (G.a.f (l (genericPoint C.T.S))) := by
    rw [← Scheme.Hom.comp_apply,hl]
    exact ⟨O,hO,hi⟩
  have h₀ : (h ≫ G.b) ≫ G.ρ = a.f ≫ f ≫ π := by
    rw [Category.assoc,G.compatible,← Category.assoc,hh',Category.assoc]
  have h₁ : (l ≫ G.b) ≫ G.ρ = c ≫ f ≫ π := by
    rw [Category.assoc,G.compatible,← Category.assoc,hli,Category.assoc]
  have hkt : (h ≫ G.b) ≫ G.Y.toSpec = T.toSpec := by
    rw [← G.projective.2,← Category.assoc,h₀,Category.assoc,Category.assoc,hπ.2,hk,a.projective.2]
  have hv (t) : G.ρ ((h ≫ G.b) t) = π (f (a.f t)) := by
    rw [← Scheme.Hom.comp_apply,h₀]
    rfl
  have hv' (x) : G.ρ ((l ≫ G.b) x) = π (f (c x)) := by
    rw [← Scheme.Hom.comp_apply,h₁]
    rfl
  have hs : (h ≫ G.b) (genericPoint T.S) ⤳ (l ≫ G.b) (genericPoint C.T.S) :=
    (pointAbove a G.a hh' hli hi').map G.b.continuous
  obtain ⟨hf,hvT⟩ := growth ht hpt I
  obtain ⟨m,r,M,hm,he⟩ := G.ample
  have hd := pullNef hw ht a hh (pullFrame hw ht a hh.1 hD)
  obtain ⟨B,hB,hb,hb'⟩ := combine (g := l ≫ G.b) ht hpt G.normalY I hd hkt hP
    (total C.T A) r M (fun i => (hm i).1) he (fun i =>
      estimate hw ht hpt G.normalY I a hh hD F ha hf hvT hs
        (fun x y => by rw [hv,hv,hvertical _ (a.f y)])
        (fun x y => by rw [hv',hv',hvertical _ (c y)])
        (by rw [hv,hv',hvertical _ (c (genericPoint C.T.S))])
        (fun hy hr => transfer a G.a hh' hli hi' G.b hy hr)
        (Directed.ample_multiple G.normalY _ (hm i).2))
  refine ⟨total C.T B,⟨l,⟨hl,O,hO,hi⟩,B,hB,rfl⟩,hb,?_⟩
  rw [← hq]
  exact hb'

end BCHM.NR.Projection
end
