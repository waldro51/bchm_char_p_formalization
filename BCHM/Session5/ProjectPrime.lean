module

public import BCHM.Session5.ProjectionSystem
public import BCHM.Session5.TopRestriction
import BCHM.Session4.DirRepresentative
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceZero

/-! The degree of the normalized prime controls a separating equation at
every point off the prime. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NR.Projection
open Bounded NV
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y W : Variety k}
attribute [local instance] Variety.scalars

private def base (k : Type u) [Field k] : Variety k where
  S := Spec (.of k)
  toSpec := 𝟙 _
  quasiProjective := IsHProjective.isHQuasiProjective
    ⟨0,(projectiveSpaceOver.zeroIsoBase _).inv,inferInstance,
      projectiveSpaceOver.zeroIsoBase_inv_comp_over _⟩

private theorem ampleChart {D : Divisor X} {m : ℕ} {s : Fin m → X.F} (he : Embedding D s) :
    AmpleCartier (U := base k) (X := X) X.toSpec D := by
  have : Subsingleton (base k).S := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  let π : X.S ⟶ (base k).S := X.toSpec
  refine ⟨he.1,fun V x hx => ?_⟩
  obtain ⟨i,hi⟩ := he.2.2.1 x
  obtain ⟨U,_,ha,hgen,_⟩ := he.2.2.2 i
  have hv (y : X.S) : π y ∈ V.val := by rwa [Subsingleton.elim (π y) (π x)]
  refine ⟨1,s i,U,one_pos,?_,(hgen x).mpr hi,ha,fun y => ?_⟩
  · exact ((he.2.1 i).2 : IsSection D ⊤ 1 _).imp_right fun h P _ => h P trivial
  · exact (hgen y).trans ⟨fun h => ⟨hv y,h⟩,fun h => h.2⟩

private theorem genericOfPrime {P : Prime X} {i : Y.S ⟶ X.S}
    (hr : Set.range i = closure ({P.val} : Set X.S)) (a : Modification W Y) :
    (a.f ≫ i) (genericPoint W.S) = P.val := by
  have ha : a.f (genericPoint W.S) = genericPoint Y.S := by
    let e : Y.F →ₐ[k] W.F :=
      { toRingHom := a.pull.toRingHom,
        commutes' := fieldCompatibility a.projective.2 a.generic }
    exact FieldMap.generic (a := e) a.generic
  rw [Scheme.Hom.comp_apply,ha]
  have h₁ : P.val ⤳ i (genericPoint Y.S) := specializes_iff_mem_closure.mpr
    (hr ▸ Set.mem_range_self (genericPoint Y.S))
  obtain ⟨y,hy⟩ := hr.ge (subset_closure (Set.mem_singleton P.val))
  exact (((genericPoint_specializes y).map i.continuous).trans
    (specializes_of_eq hy)).antisymm h₁ |>.eq

theorem projectPrimeOfDegree (hn : IsNormal X.S) (hp : IsHProjective X.toSpec)
    {H : Divisor X} (hh : VeryAmple H) (P : Prime X)
    {i : Y.S ⟶ X.S} [IsClosedImmersion i] (hk : i ≫ X.toSpec = Y.toSpec)
    (hr : Set.range i = closure ({P.val} : Set X.S))
    (a : Modification W Y) [AlgebraicGeometry.IsFinite a.f] (hw : IsNormal W.S)
    {A : Divisor W} (ha : Restricts (a.f ≫ i) H A) {n d : ℕ}
    (I : IntersectionForm W n) (hd : I.value (fun _ => A) = d)
    (x : X.S) (hx : x ∉ Set.range i) :
    ∃ D : Divisor X, LinEq D (d • H) ∧ P.divisor ≤ D ∧ x ∉ support D := by
  obtain ⟨hc,m,s,h⟩ := hh
  have he : Embedding H s := ⟨hc,h⟩
  let f := a.f ≫ i
  have hk' : f ≫ X.toSpec = W.toSpec := by rw [Category.assoc,hk,a.projective.2]
  have hproj : IsHProjective W.toSpec := by
    have hi : IsHProjective i := by
      refine ⟨0,i ≫ (projectiveSpaceOver.zeroIsoBase _).inv,inferInstance,?_⟩
      rw [Category.assoc,projectiveSpaceOver.zeroIsoBase_inv_comp_over,Category.comp_id]
    rw [← hk']
    exact IsProjectiveMorphism.comp (IsProjectiveMorphism.comp a.projective.1 hi) hp
  obtain ⟨B,hb⟩ := Session1.restrictCartier_exists hn f hc
  have hb' := Directed.ample_finite_cartier hn hw (ampleChart he) hb
  have hB : AbsAmple B := by
    refine ⟨base k, f ≫ X.toSpec, inferInstanceAs (IsIso (𝟙 (Spec (.of k)))),
      ⟨hk'.symm ▸ hproj,?_⟩,0,fun _ => 1,fun _ => B,fun _ => ⟨one_pos,hb'⟩,by simp⟩
    change f ≫ X.toSpec ≫ 𝟙 _ = W.toSpec
    rwa [Category.comp_id]
  have hN := Increment.absNef hw hB
  have hB' : Restricts f H B := ⟨1,fun _ => 1,fun _ => H,fun _ => B,fun _ => hb,by simp,by simp⟩
  have heq := (topRestriction hn hw hproj I hk' ha hB' hN).symm.trans hd
  have hpos := (nefBigTop hw hproj I B hN).mp ⟨B,hB,le_rfl⟩
  have := varietyFiniteType X
  have := LocallyOfFiniteType.jacobsonSpace X.toSpec
  rw [hr] at hx
  obtain ⟨y,⟨hy,hyp⟩,hyc⟩ := nonempty_inter_closedPoints
    (Z := closure ({x} : Set X.S) ∩ (closure ({P.val} : Set X.S))ᶜ)
    ⟨x,subset_closure (Set.mem_singleton x),hx⟩
    (isClosed_closure.isLocallyClosed.inter isClosed_closure.isOpen_compl.isLocallyClosed)
  obtain ⟨D,hD,hP,hyD⟩ := projectClosed hn he P hk a hw (genericOfPrime hr a) B hb hB I heq
    hpos y hyc hyp
  have hcl : IsClosed (support D) := isClosed_biUnion_finset fun _ _ => isClosed_closure
  exact ⟨D,hD,hP,fun h => hyD ((specializes_iff_mem_closure.mpr hy).mem_closed hcl h)⟩

end BCHM.NR.Projection
end
