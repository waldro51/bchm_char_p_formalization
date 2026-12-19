module

public import BCHM.Session4.MultisectionComparison
public import BCHM.Session4.Connected
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.Properties.Normal

/-! Affine localization for the normal and generically trivial steps
of fibrewise semiampleness. Compactness combines the local powers. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BPF
variable {k : Type u} [Field k] {d : ℕ} {C Z T U : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
theorem TrivialPower.precompose {L : Line C} {f : T ⟶ C} (h : TrivialPower L f)
    (i : U ⟶ T) : TrivialPower L (i ≫ f) := by
  obtain ⟨m,s,hm,hu,hs⟩ := h
  refine ⟨m,fun a => i.app _ (s a),hm,fun a y ha => ?_,fun a b y ha hb => ?_⟩
  · have h := (hu a (i y) ha).map (i.stalkMap y).hom
    change IsUnit (i.stalkMap y (T.presheaf.germ _ _ ha (s a))) at h
    erw [Scheme.Hom.germ_stalkMap_apply] at h
    exact h
  · have he := congrArg (i.stalkMap y) (hs a b (i y) ha hb)
    erw [map_mul,map_pow,Scheme.Hom.germ_stalkMap_apply i _ y,
      Scheme.Hom.germ_stalkMap_apply i _ y] at he
    erw [Scheme.Hom.stalkMap_comp,CommRingCat.comp_apply]
    exact he

set_option backward.isDefEq.respectTransparency false in
theorem TrivialPower.toPull {L : Line C} {f : T ⟶ C} {i : U ⟶ T}
    (h : TrivialPower L (i ≫ f)) : TrivialPower (L.pull f) i := by
  obtain ⟨m,s,hm,hu,hs⟩ := h
  refine ⟨m,s,hm,hu,fun a b y ha hb => ?_⟩
  have he := hs a b y ha hb
  erw [Scheme.Hom.stalkMap_comp,CommRingCat.comp_apply,
    Scheme.Hom.germ_stalkMap_apply f _ (i y)] at he
  exact he

theorem TrivialPower.overFactor {π : C ⟶ Z} {L : Line C}
    (u : U ⟶ C) (q : U ⟶ T) (j : T ⟶ Z)
    (he : q ≫ j = u ≫ π) (t : T)
    (h : TrivialPower L (π.fiberι (j t))) : TrivialPower (L.pull u) (q.fiberι t) := by
  let i : q.fiber t ⟶ π.fiber (j t) :=
    pullback.lift (q.fiberι t ≫ u) (q.fiberToSpecResidueField t ≫ Spec.map (j.residueFieldMap t))
      (by rw [Category.assoc,← he,← Category.assoc,Scheme.Hom.fiber_fac,Category.assoc]; simp)
  have hi : i ≫ π.fiberι (j t) = q.fiberι t ≫ u := pullback.lift_fst _ _ _
  exact TrivialPower.toPull (hi ▸ h.precompose i)

namespace FibreProblem

def overAffine (P : FibreProblem k d) (A : P.Y.affineOpens) : FibreProblem k d := by
  let j := (P.π ⁻¹ᵁ A.1).ι
  let q := P.π ∣_ A.1
  have := P.finite
  have : IsAffine A.1.toScheme := A.2
  refine ⟨_,_,A.1.ι ≫ P.base,inferInstance,inferInstance,q,?_,?_,?_,?_,P.L.pull j,?_⟩
  · exact IsProjectiveMorphism.of_iso (pullbackRestrictIsoRestrict P.π A.1) (Iso.refl _)
      (by simp [q]) (IsProjectiveMorphism.baseChange P.projective A.1.ι)
  · exact j.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans P.dim
  · rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := P.surjective y
    exact ⟨⟨x,hy⟩,Subtype.ext (morphismRestrict_base_coe P.π A.1 _)⟩
  · exact P.connected.baseChange (isPullback_morphismRestrict P.π A.1).flip
  · intro t
    obtain ⟨n,hn,hg⟩ := Fibrewise.overFactor P.fibres j q A.1.ι
      (morphismRestrict_ι P.π A.1) t
    exact ⟨n,hn,(generatesPull _ _ _ _ _).mpr hg⟩

theorem ofAffinePowers (P : FibreProblem k d)
    (h : ∀ A : P.Y.affineOpens, Nonempty A.1 → (P.overAffine A).Generated) : P.Generated := by
  have := P.finite
  have := P.compact
  have := LocallyOfFiniteType.isLocallyNoetherian P.base
  have := isProper_of_isProjectiveMorphism _ P.projective
  have := LocallyOfFiniteType.isLocallyNoetherian P.π
  have := QuasiCompact.compactSpace_of_compactSpace P.π
  have : AlgebraicGeometry.IsNoetherian P.X := ⟨⟩
  refine semiPullOfAffinePowers P.π (fun A => ?_)
  rw [Category.id_comp]
  by_cases hA : Nonempty A.1
  swap
  · exact ⟨1,Nat.one_pos,fun x hx => (hA ⟨⟨P.π x,hx⟩⟩).elim⟩
  let j := (P.π ⁻¹ᵁ A.1).ι
  have H : SemiPull (P.π ∣_ A.1) (P.L.pull j) (𝟙 _) := h A hA
  obtain ⟨n,hn,hg⟩ := H
  have : IsAffine A.1.toScheme := A.2
  have ht : Generates (P.L.pull j) (𝟙 _) n ⊤ := hg ⟨⊤,isAffineOpen_top _⟩
  rw [generatesPull,Category.id_comp] at ht
  refine ⟨n,hn,Generates.ofOpen j (P.π ⁻¹ᵁ A.1).range_ι ?_⟩
  rwa [Category.comp_id]

private theorem restrictNormal (P : FibreProblem k d) (hn : IsNormal P.X)
    (hi : IsIntegral P.X) (A : P.Y.affineOpens) (ha : Nonempty A.1) :
    IsAffine (P.overAffine A).Y ∧ IsNormal (P.overAffine A).X ∧ IsIntegral (P.overAffine A).X := by
  let V := P.π ⁻¹ᵁ A.1
  obtain ⟨y,hy⟩ := ha.some
  obtain ⟨x,rfl⟩ := P.surjective y
  have : Nonempty V := ⟨⟨x,hy⟩⟩
  have hV : IsIntegral V.toScheme := isIntegral_of_isOpenImmersion V.ι
  refine ⟨A.2,?_,hV⟩
  change IsNormal V.toScheme
  apply (isNormal_iff_stalk_normal _).mpr
  intro y
  let e := (asIso (V.ι.stalkMap y)).commRingCatIsoToRingEquiv
  have : IsDomain (V.toScheme.presheaf.stalk y) :=
    Function.Injective.isDomain e.symm e.symm.injective
  exact ⟨inferInstance,@IsIntegrallyClosed.of_equiv _ _ _ _ e (hn.stalk_normal _)⟩

theorem normalOfAffine
    (h : ∀ P : FibreProblem k d, IsAffine P.Y → IsNormal P.X → IsIntegral P.X → P.Generated) :
    NormalCase k d := by
  intro P hn hi
  refine P.ofAffinePowers (fun A ha => ?_)
  obtain ⟨h₁,h₂,h₃⟩ := P.restrictNormal hn hi A ha
  exact h _ h₁ h₂ h₃

theorem trivialOfAffine
    (h : ∀ P : FibreProblem k d, IsAffine P.Y → IsNormal P.X → IsIntegral P.X →
      ∀ (_ : IsIntegral P.Y), TrivialPower P.L (P.π.fiberι (genericPoint P.Y)) → P.Generated)
    (P : FibreProblem k d) (hn : IsNormal P.X) (hi : IsIntegral P.X)
    (hy : IsIntegral P.Y) (hg : TrivialPower P.L (P.π.fiberι (genericPoint P.Y))) :
    P.Generated := by
  refine P.ofAffinePowers (fun A ha => ?_)
  obtain ⟨h₁,h₂,h₃⟩ := P.restrictNormal hn hi A ha
  have hI : IsIntegral A.1.toScheme := isIntegral_of_isOpenImmersion A.1.ι
  refine h _ h₁ h₂ h₃ hI ?_
  exact TrivialPower.overFactor (P.π ⁻¹ᵁ A.1).ι (P.π ∣_ A.1) A.1.ι
    (morphismRestrict_ι P.π A.1) (genericPoint A.1.toScheme)
    (by rw [genericPoint_eq_of_isOpenImmersion]; exact hg)

end FibreProblem
end BCHM.BPF
end
