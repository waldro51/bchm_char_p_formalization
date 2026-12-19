module

public import BCHM.Session5.MovTransport
public import BCHM.Session5.MovPoint
public import BCHM.Session5.FamilyLocus
public import BCHM.Session5.MovConcavity

/-! A null curve at a point generic over the countable field of
definition spreads with the same graph conditions. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}
attribute [local instance] Variety.scalars Coordinates.scalars

theorem closedRowTransport {K : Type u} [Field K] [Algebra K k]
    (σ : k ≃ₐ[K] k) (A : FieldAction σ.symm.toRingEquiv X)
    {m : ℕ} (D : Fin m → Row X) (c : ∀ i, Fin (D i).n → k)
    (h : ∀ i, ∀ y : Fin (D i).n → k,
      A.f ⁻¹ᵁ X.S.basicOpen ((D i).sectionOf y) =
        X.S.basicOpen ((D i).sectionOf (σ.symm.toRingEquiv ∘ y))) :
    A.f '' Row.closedSet D c = Row.closedSet D (fun i j => σ (c i j)) := by
  have he : Row.closedSet D c = A.f ⁻¹' Row.closedSet D (fun i j => σ (c i j)) := by
    ext x
    simp only [Row.closedSet,Set.mem_compl_iff,Set.mem_iUnion,Set.mem_preimage,SetLike.mem_coe]
    refine not_congr (exists_congr fun i => ?_)
    change x ∈ _ ↔ x ∈ A.f ⁻¹ᵁ X.S.basicOpen ((D i).sectionOf (fun j => σ (c i j)))
    rw [h]
    have hh : σ.symm.toRingEquiv ∘ (fun j => σ (c i j)) = c i :=
      funext fun j => σ.symm_apply_apply _
    rw [hh]
  rw [he]
  exact Set.image_preimage_eq _ (show Function.Surjective A.f from A.f.homeomorph.surjective)

set_option maxHeartbeats 1000000 in
theorem wantedFamily [IsAlgClosed k] [Uncountable k] (hp : ProjectiveOver π)
    (G : ℕ → Polarized π) (Q : MapGraph π) (p : Prop)
    (h : ¬ VeryGeneral X (fun x => ∀ C : Curve X, Meets C x → ¬ Wanted G Q p C)) :
    ∃ (B T : Variety k) (g : T.S ⟶ B.S) (h : T.S ⟶ X.S) (β : B.S ⟶ U.S),
      ProjectiveOver g ∧ Flat g ∧ h ≫ X.toSpec = T.toSpec ∧ h ≫ π = g ≫ β ∧ DenseRange h ∧
      VeryGeneral B (fun b => ∃ (C : Curve X) (j : C.T.S ⟶ T.S),
        Set.range j = g ⁻¹' {b} ∧ j ≫ h = C.f ∧ Wanted G Q p C) := by
  obtain ⟨D,-⟩ := coordinatesAtPoint (X := X) (genericPoint X.S)
  obtain ⟨R,hR,hr,hD⟩ := Row.countableSystems X
  obtain ⟨S,hS,hrow⟩ := markRows R hR hr
  obtain ⟨T,hT,ht⟩ := transportWanted hp G Q p (S ∪ D.functions)
    (hS.union (D.S.countable_toSet.image _))
  obtain ⟨K,hK,hc⟩ := countableFieldOfDefinition T hT
  obtain ⟨x,⟨⟨e,hx,he⟩,ht⟩,C,hm,hC⟩ := show ∃ x,
      ((∃ e : Γ(X.S,D.U) →ₐ[k] k, D.affine.fromSpec (pointEval e) = x ∧ D.general K e) ∧
        ∀ C : Curve X, Meets C x → Wanted G Q p C → ∀ σ : k ≃+* k, (∀ c ∈ T, σ c = c) →
         ∃ (A : FieldAction σ X) (L : Curve X), (∀ z ∈ S ∪ D.functions, A.τ z = z) ∧
          Wanted G Q p L ∧ Meets L (A.f x) ∧ Set.range L.f = A.f '' Set.range C.f) ∧
       ∃ C : Curve X, Meets C x ∧ Wanted G Q p C from by
    by_contra hn
    exact h (((D.genericCoordinates K).inter ht).imp fun x h C hm hC => hn ⟨x,h,C,hm,hC⟩)
  have := X.quasiProjective.isSeparated
  have : IsProper (C.f ≫ X.toSpec) := by
    rw [C.overK]
    exact isProper_of_isProjectiveMorphism _ C.proper
  have := IsProper.of_comp C.f X.toSpec
  obtain ⟨m,V,c,hV,hrange⟩ := hD (Set.range C.f) C.f.isClosedMap.isClosed_range
  have hσ (σ : k ≃ₐ[K] k) (a) (ha : a ∈ T) : σ.symm.toRingEquiv a = a :=
    σ.symm.commutes (⟨a,hK ha⟩ : K)
  choose A L hA hL hM hF using fun σ : k ≃ₐ[K] k => ht C hm hC _ (hσ σ)
  have hA' (σ) (z) (hz : z ∈ D.functions) := hA σ z (.inr hz)
  choose q hq using fun σ => D.evalConjugate σ (A σ) (hA' σ) e
  let J := ULift.{u} (Σ i, Fin (V i).n)
  let w : J → k := fun z => c z.down.1 z.down.2
  obtain ⟨B,a,t,hk,hd,hb⟩ := D.orbitParameters e he q hq w
  let β := a ≫ π
  have hβ : β ≫ U.toSpec = B.toSpec := by unfold β;rw [Category.assoc,hp.2,hk]
  obtain ⟨Z,hZ,hz⟩ := universalFamily hp β hβ V (fun i j => t ⟨⟨i,j⟩⟩)
  refine familyOfLocus hp β hβ Z hZ (Wanted G Q p) a hd (hb.imp ?_)
  rintro b ⟨v,σ,hv,hb,ha,ht⟩
  have he' : (A σ).f x = a b := by
    rw [← hx,ha]
    exact D.transportedPoint (A σ) (hA' σ) e (q σ) (hq σ)
  have hm' : Meets (L σ) (a b) := he' ▸ hM σ
  have hF' : Set.range (L σ).f = Row.closedSet V (fun i j => σ (c i j)) := by
    rw [hF,hrange]
    exact closedRowTransport σ (A σ) V c (fun i => hrow _ _ (fun z hz => hA σ z (.inl hz))
      (V i) (hV i))
  have hmem (z : (pullback π β : Scheme.{u})) (h : pullback.snd π β z = b) :
      z ∈ Z ↔ pullback.fst π β z ∈ Set.range (L σ).f := by
    rw [hF',hz v hv z (h.trans hb.symm)]
    simp only [ht]
    rfl
  refine ⟨L σ,hL σ,hm',Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨y,rfl⟩
    obtain ⟨z,hz⟩ := hm'
    have hπ : π ((L σ).f y) = β b := (hL σ).1.1 y z |>.trans (congrArg π hz)
    obtain ⟨u,hu,hu'⟩ := Scheme.Pullback.exists_preimage_pullback _ _ hπ
    exact ⟨u,⟨(hmem u hu').mpr ⟨y,hu.symm⟩,hu'⟩,hu⟩
  · rintro _ ⟨z,⟨h1,h2⟩,rfl⟩
    exact (hmem z h2).mp h1

theorem familyOfVeryGeneral [IsAlgClosed k] [Uncountable k] (hp : ProjectiveOver π)
    (G : ℕ → Polarized π)
    (h : ¬ VeryGeneral X (fun x => ¬ ∃ C : Curve X, Meets C x ∧ NullCurve G C)) :
    NullFamily G := by
  obtain ⟨B,T,g,a,β,hg,hf,hk,hπ,hd,hh⟩ := wantedFamily hp G (G 0).toMapGraph False
    (fun he => h (he.imp fun x hx ⟨C,hm,hc⟩ => hx C hm ⟨hc,False.elim⟩))
  exact ⟨B,T,g,a,β,hg,hf,hk,hπ,hd,hh.imp fun _ ⟨C,j,hj,he,hc⟩ =>
    ⟨C,j,hj,he,hc.1⟩⟩

end BCHM.NV
end
