module

public import BCHM.Divisors
public import BCHM.Session2.ResolutionProduct
import BCHM.Session2.ResolutionTransport
import BCHM.Session2.ResolutionLocus
import BCHM.Session3.Crossings
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Dominant

/-! Isomorphism loci of a tower of modifications. The argument for
crossings near a prime is also used in Graphs, downstream of comparison. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Refinement
variable {k : Type u} [Field k] {X Y Z : Variety k}

private theorem strict_at_iso (a : Modification Y X) (C : Closeds Y.S) (B : Closeds X.S)
    (he : (B : Set X.S) = a.f '' (C : Set Y.S)) {V : X.S.Opens} (hi : IsIso (a.f ∣_ V))
    (x : Y.S) (hx : a.f x ∈ V) (h : StrictAt Y.S C x) : StrictAt X.S B (a.f x) := by
  have hc (y : Y.S) (hy : a.f y ∈ V) : y ∈ C ↔ a.f y ∈ B := by
    change y ∈ C ↔ a.f y ∈ (B : Set X.S)
    rw [he]
    refine ⟨fun h => ⟨_,h,rfl⟩,?_⟩
    rintro ⟨z,hz,e⟩
    let y' : a.f ⁻¹ᵁ V := ⟨y,hy⟩
    let z' : a.f ⁻¹ᵁ V := ⟨z,show a.f z ∈ V by rwa [e]⟩
    have hh : z' = y' := by
      apply (a.f ∣_ V).isOpenEmbedding.injective
      exact Subtype.ext ((morphismRestrict_base_coe a.f V z').trans
        (e.trans (morphismRestrict_base_coe a.f V y').symm))
    have ez : z = y := congrArg (fun t : a.f ⁻¹ᵁ V => t.val) hh
    exact ez ▸ hz
  obtain ⟨hr,W,hw,d,t,I,hd,hgen,hI⟩ := h
  obtain ⟨U,hU,hu,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (a.f x))
  obtain ⟨hiso,hg⟩ := Resolution.restrict_germ B C a.f V hi hc x hx ⟨U,hU⟩ W hu hw
  let e := (asIso (a.f.stalkMap x)).commRingCatIsoToRingEquiv
  refine ⟨IsRegularLocalRing.of_ringEquiv e.symm,⟨U,hU⟩,hu,d,e.symm ∘ t,I,?_,?_,?_⟩
  · exact (ringKrullDim_eq_of_ringEquiv e).trans hd
  · rw [Set.range_comp,← Ideal.map_span,hgen,IsLocalRing.map_ringEquiv_maximalIdeal]
  apply e.idealComapOrderIso.symm.injective
  rw [RingEquiv.idealComapOrderIso_symm_apply,RingEquiv.idealComapOrderIso_symm_apply,
    Ideal.map_span,Set.image_singleton,map_prod]
  change _ = Ideal.span {∏ i ∈ I, e (e.symm (t i))}
  simp only [RingEquiv.apply_symm_apply]
  exact hg.trans hI

theorem snc_at_prime [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime) (hx : IsNormal X.S) (P : Prime X) (D : Divisor X) :
    ∃ V : X.S.Opens, P.val ∈ V ∧ ∀ x ∈ V, SNCAt D x := by
  have : Fact p.Prime := ⟨hp⟩
  have hfrob : (frobenius k p).Finite :=
    RingHom.Finite.of_surjective _ (surjective_frobenius k p)
  let Z : Closeds X.S := ⟨support D,Session3.supportClosed _⟩
  have hnot : Z ≠ ⊤ := by
    intro he
    have hmem : genericPoint X.S ∈ Z := by rw [he]; trivial
    exact Session3.genericOutside D hmem
  let M : Markings X :=
    ⟨{Z},fun z hz => (Finset.mem_singleton.mp hz).symm ▸ hnot,∅,by simp,∅,∅,by simp⟩
  have hM : M.closedUnion = Z := by simp [M,Markings.closedUnion]
  have hgood : M.GoodOn ⊥ := by simp [Markings.GoodOn,M]
  obtain ⟨W,a,_,hw,_,_,_,⟨C,hC,-,hstrict⟩,_⟩ := simultaneousResolution hfrob hx M ⊥ hgood
  have := isProper_of_isProjectiveMorphism _ a.projective.1
  let B : Closeds X.S := ⟨a.f '' (C : Set W.S),a.f.isClosedMap _ C.isClosed⟩
  have hB : support D ⊆ B := by
    intro x hx
    obtain ⟨y,rfl⟩ := Resolution.surjective a x
    rw [hM] at hC
    exact ⟨y,hC hx,rfl⟩
  obtain ⟨V,hV,hi⟩ := a.isoAtPrime hx P
  refine ⟨V,hV,fun x hx' => Session3.sncAtOfStrictAt finiteOrderSupport hx B _ hB x ?_⟩
  obtain ⟨y,rfl⟩ := Resolution.surjective a x
  exact strict_at_iso a C B rfl hi y hx' (hstrict y)

theorem generic (a : Modification Y X) : a.f (genericPoint Y.S) = genericPoint X.S := by
  have h := a.birational.bijOn.mapsTo (show genericPoint Y.S ∈ genericPoints Y.S by
    rw [genericPoints_eq_singleton]; rfl)
  rwa [genericPoints_eq_singleton,Set.mem_singleton_iff] at h

theorem localHeight {V : X.S.Opens} {f : Y.S ⟶ X.S} (hi : IsIso (f ∣_ V))
    (y : Y.S) (hy : f y ∈ V) : Order.coheight (f y) = Order.coheight y := by
  let x : (f ⁻¹ᵁ V).toScheme := ⟨y,hy⟩
  calc
    _ = Order.coheight ((f ∣_ V) x) := by
      rw [← morphismRestrict_base_coe f V x]
      exact coheight_eq_of_isOpenImmersion V.ι
    _ = Order.coheight x := coheight_eq_of_isOpenImmersion (f ∣_ V)
    _ = Order.coheight y := (coheight_eq_of_isOpenImmersion (f ⁻¹ᵁ V).ι).symm

theorem factor (a : Modification Y X) (b : Modification Z X)
    (f : Y.S ⟶ Z.S) (he : f ≫ b.f = a.f) :
    ∃ g : Modification Y Z, g.f = f := by
  have := isProper_of_isProjectiveMorphism _ b.projective.1
  have hp : ProjectiveOver f := ⟨IsProjectiveMorphism.of_comp f b.f (by rw [he];exact a.projective.1),
    by rw [← b.projective.2,← Category.assoc,he,a.projective.2]⟩
  apply Resolution.modification_of_birational f hp
  have hη : b.f (f (genericPoint Y.S)) = genericPoint X.S := by
    rw [← Scheme.Hom.comp_apply,he,generic]
  obtain ⟨V,hv,hi⟩ := Resolution.iso_generic b
  let y : b.f ⁻¹ᵁ V := ⟨_,show b.f (f (genericPoint Y.S)) ∈ V by rw [hη]; exact hv⟩
  let z : b.f ⁻¹ᵁ V := ⟨_,show b.f (genericPoint Z.S) ∈ V by rw [generic];exact hv⟩
  have hyz : y = z := by
    apply (b.f ∣_ V).isOpenEmbedding.injective
    exact Subtype.ext ((morphismRestrict_base_coe b.f V y).trans
      ((hη.trans (generic b).symm).trans (morphismRestrict_base_coe b.f V z).symm))
  have hgen : f (genericPoint Y.S) = genericPoint Z.S := congrArg Subtype.val hyz
  refine Resolution.generic_birational _ hgen ?_
  have hcomp : IsBirational (f ≫ b.f) := he.symm ▸ a.birational
  have h := hcomp.isIso_stalkMap (genericPoint Y.S) (by rw [genericPoints_eq_singleton];rfl)
  rw [Scheme.Hom.stalkMap_comp] at h
  have hb := b.birational.isIso_stalkMap (f (genericPoint Y.S))
    (by rw [hgen,genericPoints_eq_singleton];rfl)
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ hb h

theorem isoFactor {f : Y.S ⟶ Z.S} {g : Z.S ⟶ X.S} {V : X.S.Opens}
    (h : IsIso ((f ≫ g) ∣_ V)) (hg : IsIso (g ∣_ V)) :
    IsIso (f ∣_ g ⁻¹ᵁ V) := by
  rw [morphismRestrict_comp] at h
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hg h

end BCHM.Comparison.Refinement
end
