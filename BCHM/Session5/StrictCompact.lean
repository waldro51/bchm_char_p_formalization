module

public import BCHM.Session5.StrictExtension
public import BCHM.Session5.DesCompact
public import BCHM.Session5.NullParameters

/-! Compactification of a relatively projective variety with strict boundary.
The original source is the whole inverse image of the original base. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.CompactPair
variable {k : Type u} [Field k] {X U : Variety k}

structure Model (π : X.S ⟶ U.S) (Z : Closeds X.S) where
  T : Variety k
  V : Variety k
  i : X.S ⟶ T.S
  j : U.S ⟶ V.S
  g : T.S ⟶ V.S
  normal : IsNormal T.S
  projective : ProjectiveOver g
  proper : IsHProjective T.toSpec
  onto : Function.Surjective g
  [source : IsOpenImmersion i]
  [base : IsOpenImmersion j]
  comm : i ≫ g = π ≫ j
  scalars : i ≫ T.toSpec = X.toSpec
  full : g ⁻¹' Set.range j ⊆ Set.range i
  B : Closeds T.S
  contains : ∀ x ∈ Z, i x ∈ B
  strict : ∀ t, StrictAt T.S B t

attribute [instance] Model.source Model.base

theorem compact [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    {π : X.S ⟶ U.S} (hπ : ProjectiveOver π) (hs : Function.Surjective π)
    (hx : IsNormal X.S) (Z : Closeds X.S) (hz : ∀ x, StrictAt X.S Z x) :
    Nonempty (Model π Z) := by
  obtain ⟨V,j,hv,hj,hj'⟩ := NR.Null.compactify U
  obtain ⟨Y,b,q,hy,hb,hq,he⟩ := Complete.compactifyOver X V (π ≫ j) hx
    (by rw [Category.assoc,hj',hπ.2])
  obtain ⟨T,a,i,B,ht,hi,hi',hc,hB⟩ := extend_strict hp b hy Z hz
  let g := a.f ≫ q
  have hg : ProjectiveOver g :=
    ⟨IsProjectiveMorphism.comp a.projective.1 hq.1,
      by unfold g; rw [Category.assoc,hq.2,a.projective.2]⟩
  have eq : i ≫ g = π ≫ j := by unfold g; rw [← Category.assoc,hi',he]
  have ht' : IsHProjective T.toSpec := by
    rw [← hg.2]
    exact IsProjectiveMorphism.comp hg.1 hv
  have ho := Complete.onto hs i j g hg eq
  have hk : i ≫ T.toSpec = X.toSpec := by
    rw [← hg.2,← Category.assoc,eq,Category.assoc,hj',hπ.2]
  refine ⟨⟨T,V,i,j,g,ht,hg,ht',ho,eq,hk,?_,B,hc,hB⟩⟩
  rintro t ⟨u,hu⟩
  obtain ⟨x,_,he'⟩ := (Complete.allFibres hπ i j g hg eq u).ge (show g t = j u from hu.symm)
  exact ⟨x,he'⟩

end BCHM.NV.CompactPair
end
