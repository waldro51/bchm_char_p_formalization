module

public import BCHM.Resolution
public import BCHM.Divisors
import BCHM.Session2.ResolutionProduct
import BCHM.Session2.DilutionRegular
import StacksFrontier.AlgebraicGeometry.Morphisms.Closure.ImmersionImage
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.OrdPreimmersion
import StacksFrontier.RingTheory.IntegrallyClosed.Stability

/-! Compactify the chosen immersion, resolve its normalized closure,
and restrict the resolution back to the given variety. Prime closures
are Cartier on the regular compactification. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Foundations
variable {k : Type u} [Field k] {X Y W V : Variety k}

private theorem compact (V : Variety k) :
    ∃ (X : Variety k) (i : V.S ⟶ X.S), IsHProjective X.toSpec ∧ IsOpenImmersion i ∧
      i ≫ X.toSpec = V.toSpec := by
  obtain ⟨n, j, hj, hq, he⟩ := V.quasiProjective
  let g := j.imageι ≫ (projectiveSpaceOver n (Spec (.of k)) ↘ Spec (.of k))
  have hp : IsProjectiveMorphism g := ⟨n, j.imageι, inferInstance, rfl⟩
  have := isProper_of_isProjectiveMorphism g hp
  have : IsLocallyNoetherian j.image := LocallyOfFiniteType.isLocallyNoetherian g
  have : IrreducibleSpace j.image := by
    apply (irreducibleSpace_def _).mpr
    change IsIrreducible (Set.univ : Set j.image)
    rw [← j.toImage.denseRange.closure_range]
    simpa only [Set.image_univ] using
      ((IrreducibleSpace.isIrreducible_univ V.S).image j.toImage j.toImage.continuous.continuousOn).closure
  have : AlgebraicGeometry.IsIntegral j.image := isIntegral_of_irreducibleSpace_of_isReduced _
  let X : Variety k := ⟨j.image, g, hp.isHQuasiProjective⟩
  refine ⟨X, j.toImage, hp, isOpenImmersion_toImage j (Or.inl hq), ?_⟩
  change j.toImage ≫ j.imageι ≫ _ = _
  rw [← Category.assoc, Scheme.Hom.toImage_imageι]
  exact he

private theorem restrictModel (i : X.S ⟶ V.S) [IsOpenImmersion i] (hi : i ≫ V.toSpec = X.toSpec)
    (b : Modification Y V) :
    ∃ (W : Variety k) (_ : Modification W X) (j : W.S ⟶ Y.S), IsOpenImmersion j ∧
      j ≫ Y.toSpec = W.toSpec := by
  let U := i.opensRange
  let O := b.f ⁻¹ᵁ U
  have : Nonempty U.toScheme := ⟨i.isoOpensRange.hom (genericPoint X.S)⟩
  have : Nonempty O.toScheme := by
    obtain ⟨y,hy⟩ := Resolution.surjective b (i (genericPoint X.S))
    exact ⟨⟨y,show b.f y ∈ U from hy.symm ▸ Set.mem_range_self _⟩⟩
  let g := b.f ∣_ U ≫ i.isoOpensRange.inv
  have hp : IsProjectiveMorphism g := by
    have hr : IsProjectiveMorphism (b.f ∣_ U) := IsHProjective.comp_isClosedImmersion
      (pullbackRestrictIsoRestrict b.f U).inv (IsProjectiveMorphism.baseChange b.projective.1 U.ι)
    exact IsProjectiveMorphism.of_iso (Iso.refl _) i.isoOpensRange.symm (by simp [g]) hr
  have he : IsBirational i.isoOpensRange.inv := by
    simp only [isBirational_iff,genericPoints_eq_singleton,Set.bijOn_singleton,
      Set.mem_singleton_iff,forall_eq]
    refine ⟨?_,inferInstance⟩
    obtain ⟨x,hx⟩ := i.isoOpensRange.inv.surjective (genericPoint X.S)
    exact ((show i.isoOpensRange.inv (genericPoint U.toScheme) ⤳ genericPoint X.S from
      hx ▸ (genericPoint_specializes x).map i.isoOpensRange.inv.continuous).antisymm
      (genericPoint_specializes _)).eq
  have hb : IsBirational g := ((Resolution.birational b).morphismRestrict U).comp he
  have : AlgebraicGeometry.IsIntegral O.toScheme := inferInstance
  let W : Variety k := ⟨O.toScheme, g ≫ X.toSpec, Resolution.quasiProjective_comp (X := X) g hp⟩
  obtain ⟨a,_⟩ := Resolution.modification_of_birational (T := W) (X := X) g ⟨hp,rfl⟩ hb
  refine ⟨W,a,O.ι,inferInstance,?_⟩
  change O.ι ≫ Y.toSpec = g ≫ X.toSpec
  rw [← hi, ← b.projective.2, ← Category.assoc, ← Category.assoc, show g ≫ i = O.ι ≫ b.f by
    unfold g
    rw [Category.assoc, Scheme.Hom.isoOpensRange_inv_comp, morphismRestrict_ι]]

private theorem integralOnRegular (hr : ∀ x : X.S, IsRegularLocalRing (X.S.presheaf.stalk x))
    (D : Divisor X) (hD : IntegralDiv D) : Cartier D := by
  have hx : IsNormal X.S := ⟨fun _ => inferInstance, fun x => by
    have := hr x
    exact isIntegrallyClosed_of_isRegularLocalRing _⟩
  intro x
  choose n hn using hD
  choose V f hv hf he using fun P => Dilution.primeCartierOnRegular hx hr P x
  let U : X.S.Opens := ⟨⋂ P ∈ D.support, (V P : Set X.S),
    isOpen_biInter_finset (fun P _ => (V P).isOpen)⟩
  have hx : x ∈ U := Set.mem_iInter₂.mpr fun P _ => hv P
  have hne (P : Prime X) (_ : P ∈ D.support) : f P ^ n P ≠ 0 := zpow_ne_zero _ (hf P)
  refine ⟨U, ∏ P ∈ D.support, f P ^ n P, hx, Finset.prod_ne_zero_iff.mpr hne, ?_⟩
  intro Q hQ
  unfold ord
  rw [Scheme.ord_prod _ _ _ hne, Int.cast_sum]
  have hm (P : Prime X) (hP : P ∈ D.support) := he P Q (Set.mem_iInter₂.mp hQ P hP)
  have eq (P : Prime X) (hP : P ∈ D.support) :
      (Scheme.ord (f P ^ n P) Q.val : ℝ) = D P * P.divisor Q := by
    rw [Scheme.ord_zpow, Int.cast_mul, ← hn, hm P hP]
    rfl
  rw [Finset.sum_congr rfl eq, Finset.sum_eq_single Q]
  · simp [Prime.divisor]
  · intro P _ hne
    simp [Prime.divisor,hne]
  · intro h
    simp [Finsupp.notMem_support_iff.mp h]

private theorem extension (j : W.S ⟶ Y.S) [IsOpenImmersion j]
    (hy : ∀ x : Y.S, IsRegularLocalRing (Y.S.presheaf.stalk x)) (G : Divisor W) (hg : Cartier G) :
    ∃ E : Divisor Y, Cartier E ∧ ∀ (P : Prime W) (Q : Prime Y), j P.val = Q.val → G P = E Q := by
  have : IsDominant j := ⟨j.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty j)⟩
  let e : Prime W ↪ Prime Y := ⟨fun P => ⟨j P.val,
      (Stacks.Chow.coheight_eq_of_isDominant_of_isPreimmersion j _).trans P.property⟩,
    fun _ _ h => Subtype.ext (j.isOpenEmbedding.injective (congrArg Subtype.val h))⟩
  refine ⟨G.embDomain e,integralOnRegular hy _ ?_,?_⟩
  · intro Q
    by_cases h : Q ∈ Set.range e
    · obtain ⟨P,rfl⟩ := h
      obtain ⟨_,f,hv,_,hf⟩ := hg P.val
      rw [Finsupp.embDomain_apply_self]
      exact ⟨ord P f,hf P hv⟩
    · exact ⟨0,by rw [Finsupp.embDomain_of_notMem_range e G Q h,Int.cast_zero]⟩
  · intro P Q h
    rw [← show e P = Q from Subtype.ext h,Finsupp.embDomain_apply_self]

theorem compactModel [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime) (X : Variety k)
    (hx : IsNormal X.S) :
    ∃ (W Y : Variety k) (g : Modification W X) (j : W.S ⟶ Y.S),
      (∀ x : W.S, IsRegularLocalRing (W.S.presheaf.stalk x)) ∧
      (∀ y : Y.S, IsRegularLocalRing (Y.S.presheaf.stalk y)) ∧
      IsHProjective Y.toSpec ∧ IsOpenImmersion j ∧ j ≫ Y.toSpec = W.toSpec ∧
      ∀ D : Divisor X, Cartier D → ∃ (G : Divisor W) (E : Divisor Y),
        PullsTo g D G ∧ Cartier E ∧ ∀ (P : Prime W) (Q : Prime Y), j P.val = Q.val → G P = E Q := by
  have : Fact p.Prime := ⟨hp⟩
  have hf : (frobenius k p).Finite := RingHom.Finite.of_surjective _ (surjective_frobenius k p)
  obtain ⟨V,i,hv,hi,hk⟩ := compact X
  obtain ⟨T,ν,ht,_⟩ := Resolution.normalization V
  obtain ⟨Y,a,_,hy,_⟩ := initialResolution hf ht
  let b := Resolution.compose ν a
  obtain ⟨W,g,j,hj,he⟩ := restrictModel i hk b
  refine ⟨W,Y,g,j,?_,hy,?_,hj,he,?_⟩
  · intro w
    have := hy (j w)
    exact IsRegularLocalRing.of_ringEquiv (asIso (j.stalkMap w)).commRingCatIsoToRingEquiv
  · rw [← b.projective.2]
    exact IsProjectiveMorphism.comp b.projective.1 hv
  · intro D hD
    obtain ⟨G,hg,hc⟩ := hD.pull hx g
    obtain ⟨E,he,h⟩ := extension j hy G hc
    exact ⟨G,E,hg,he,h⟩

end BCHM.Foundations
end
