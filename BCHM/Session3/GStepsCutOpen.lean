module

public import BCHM.Session3.GStepsSingle
public import BCHM.Session3.OpenDiscrepancy
import BCHM.Session2.AdjunctionResidue
import BCHM.Session3.Exterior
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport

/-! Keeping the whole normalized prime while restricting the ambient
variety. The same differential on the normalization and the same
different work on the ambient open. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Graphs.Cuts
open Session3
variable {k : Type u} [Field k] [IsAlgClosed k] {X W V : Variety k}
    {P : Prime W}

attribute [local instance] Variety.scalars

theorem open_form (i : W.S ⟶ X.S) [IsOpenImmersion i] [IsDominant i]
    (hi : i ≫ X.toSpec = W.toSpec) {K : Divisor X} {n : ℕ} {t : Fin n → X.F} {u : X.F}
    (hK : FormDivisor t u K) :
    FormDivisor (dominantFunctionFieldMap i ∘ t) (dominantFunctionFieldMap i u)
      (Open.divisor i K) := by
  let e : X.F ≃ₐ[k] W.F :=
    AlgEquiv.ofCommutes (RingEquiv.ofBijective _ (Open.open_bijective i)) (Open.constants i hi)
  have reg (E : Prime W) (z : X.F) :
      e z ∈ Set.range (algebraMap (W.S.presheaf.stalk E.val) W.S.functionField) ↔
        z ∈ Set.range (algebraMap (X.S.presheaf.stalk (i E.val)) X.S.functionField) := by
    constructor
    · rintro ⟨t,ht⟩
      obtain ⟨s,rfl⟩ := (asIso (i.stalkMap E.val)).commRingCatIsoToRingEquiv.surjective t
      exact ⟨s,e.injective ((dominant_stalk i E.val s).trans ht)⟩
    · rintro ⟨s,rfl⟩
      exact ⟨_,(dominant_stalk i E.val s).symm⟩
  obtain ⟨hn,hω,hK⟩ := hK
  let ω := u • Adjunction.wedge X t
  change ω ≠ 0 at hω
  have hn' : topologicalKrullDim W.S = n := by
    rw [W.genericDimension.2, ← e.trdeg_eq, ← X.genericDimension.2, hn]
  obtain ⟨g, hsmul, hd⟩ := exterior_transport e n
  have hnz : g ω ≠ 0 := by
    obtain ⟨s, hs⟩ := exists_nonzero_wedge (fun x : W.F => x)
      (KaehlerDifferential.span_range_derivation k W.F) (W.topLine n hn')
    obtain ⟨r, hr⟩ := exists_smul_eq_of_finrank_eq_one (X.topLine n hn) hω
      (exteriorPower.ιMulti X.F n fun i => KaehlerDifferential.D k X.F (e.symm (s i)))
    have he := hd fun i => e.symm (s i)
    simp only [← hr, hsmul, AlgEquiv.apply_symm_apply] at he
    intro h
    exact hs (by simpa [h] using he.symm)
  have hinj : Function.Injective g := by
    intro x y h
    obtain ⟨r, rfl⟩ := exists_smul_eq_of_finrank_eq_one (X.topLine n hn) hω x
    obtain ⟨s, rfl⟩ := exists_smul_eq_of_finrank_eq_one (X.topLine n hn) hω y
    rw [hsmul r ω, hsmul s ω] at h
    rw [e.injective ((smul_left_injective W.F hnz) h)]
  have hw : g ω = dominantFunctionFieldMap i u •
      Adjunction.wedge W (dominantFunctionFieldMap i ∘ t) := by
    unfold ω Adjunction.wedge
    rw [hsmul,hd]
    rfl
  refine ⟨hn',hw ▸ hnz,fun E => ?_⟩
  obtain ⟨m,hm,hs⟩ := hK (Open.prime i E)
  refine ⟨m,hm,?_⟩
  change IsLeast (frameOrders E (dominantFunctionFieldMap i u •
    Adjunction.wedge W (dominantFunctionFieldMap i ∘ t))) (-m)
  rw [← hw]
  suffices eq : frameOrders E (g ω) = frameOrders (Open.prime i E) ω by rw [eq]; exact hs
  ext z
  constructor
  · rintro ⟨s,r,hr,hr',hv,rfl⟩
    refine ⟨fun l => e.symm (s l), e.symm r, fun l => ?_,
      (map_ne_zero_iff _ e.symm.injective).mpr hr', hinj ?_, ?_⟩
    · apply (reg E _).mp
      rw [e.apply_symm_apply]
      exact hr l
    · rw [hd,hsmul]
      simpa only [AlgEquiv.apply_symm_apply] using hv
    · change ord E r = Scheme.ord (e.symm r) (i E.val)
      rw [← ord_dominantFunctionFieldMap_of_isOpenImmersion i]
      change ord E r = ord E (e (e.symm r))
      rw [e.apply_symm_apply]
  · rintro ⟨s,r,hr,hr',hv,rfl⟩
    exact ⟨fun l => e (s l),e r,fun l => (reg E _).mpr (hr l),
      (map_ne_zero_iff _ e.injective).mpr hr',by rw [← hd,hv,hsmul],
      (ord_dominantFunctionFieldMap_of_isOpenImmersion i r E.val).symm⟩

theorem open_function (i : W.S ⟶ X.S) [IsOpenImmersion i] [IsDominant i]
    (j : V.S ⟶ W.S) {t : X.F} {s : V.F} (h : RestrictsFunction (j ≫ i) t s) :
    RestrictsFunction j (dominantFunctionFieldMap i t) s := by
  obtain ⟨a,ha,hb⟩ := h
  rw [Scheme.Hom.stalkMap_comp] at hb
  refine ⟨i.stalkMap (j (genericPoint V.S)) a,?_,hb⟩
  exact (dominant_stalk i _ a).symm.trans (congrArg (dominantFunctionFieldMap i) ha)

theorem open_proper (i : W.S ⟶ X.S) [IsOpenImmersion i] (j : V.S ⟶ W.S)
    {D : Divisor X} {G : Divisor V} (h : ProperRestriction (j ≫ i) D G) :
    ProperRestriction j (Open.divisor i D) G := by
  have := Open.dominant i
  obtain ⟨n,c,A,hA,rfl,h⟩ := h
  refine ⟨n,c,fun l => Open.divisor i (A l),fun l => Open.cartier i (hA l),?_,fun Q => ?_⟩
  · ext R
    simp [Finset.sum_apply']
  obtain ⟨a,b,ha,hb⟩ := h Q
  refine ⟨dominantFunctionFieldMap i ∘ a,b,fun l => ⟨?_,open_function i j (ha l).2.1,
    (ha l).2.2⟩,hb⟩
  obtain ⟨U,hu,hn,he⟩ := (ha l).1
  refine ⟨i ⁻¹ᵁ U,hu,(map_ne_zero _).mpr hn,fun P hp => ?_⟩
  rw [Open.coeff,he (Open.prime i P) hp,Function.comp_apply,ord,ord,
    ord_dominantFunctionFieldMap_of_isOpenImmersion]
  rfl

def extend (i : W.S ⟶ X.S) [IsOpenImmersion i] (hi : i ≫ X.toSpec = W.toSpec)
    (hs : (Open.prime i P).locus ⊆ Set.range i) (N : PrimeNormalization P) :
    PrimeNormalization (Open.prime i P) := by
  have him : Set.range (N.i ≫ i) = (Open.prime i P).locus := by
    rw [Scheme.Hom.comp_base,TopCat.coe_comp,Set.range_comp,N.image]
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨x,hx,rfl⟩
      exact specializes_iff_mem_closure.mp ((specializes_iff_mem_closure.mpr hx).map i.continuous)
    · intro y hy
      obtain ⟨x,rfl⟩ := hs hy
      exact ⟨x,specializes_iff_mem_closure.mp (i.isOpenEmbedding.isInducing.specializes_iff.mp
        (specializes_iff_mem_closure.mpr hy)),rfl⟩
  have := N.closed
  exact ⟨N.S,N.T,N.i ≫ i,.of_isPreimmersion _ (by rw [him]; exact isClosed_closure),
    by rw [Category.assoc,hi,N.overK],him,N.n,N.finite,N.normal⟩

theorem extend_ν (i : W.S ⟶ X.S) [IsOpenImmersion i] (hi : i ≫ X.toSpec = W.toSpec)
    (hs : (Open.prime i P).locus ⊆ Set.range i) (N : PrimeNormalization P) :
    (extend i hi hs N).ν = N.ν ≫ i := (Category.assoc _ _ _).symm

theorem open_residue (i : W.S ⟶ X.S) [IsOpenImmersion i] (hi : i ≫ X.toSpec = W.toSpec)
    (hs : (Open.prime i P).locus ⊆ Set.range i) (N : PrimeNormalization P)
    {K : Divisor X} {L : Divisor N.T}
    (hr : ResiduePair (extend i hi hs N) K L) :
    ResiduePair N (Open.divisor i K) L := by
  have := Open.dominant i
  obtain ⟨d,e,u,v,t,s,he,hu,hv,ht,hK,hL⟩ := hr
  rw [extend_ν] at hu
  refine ⟨d,dominantFunctionFieldMap i e,dominantFunctionFieldMap i u,v,
    dominantFunctionFieldMap i ∘ t,s,?_,open_function i N.ν hu,hv,fun j => ?_,?_,hL⟩
  · rw [ord,ord_dominantFunctionFieldMap_of_isOpenImmersion]
    exact he
  · exact open_function i N.ν (by rw [← extend_ν i hi hs]; exact ht j)
  · have h := open_form i hi hK
    rw [map_div₀,show dominantFunctionFieldMap i ∘ (Fin.cons (α := fun _ => X.F) e t) =
        Fin.cons (α := fun _ => W.F) (dominantFunctionFieldMap i e) (dominantFunctionFieldMap i ∘ t)
          by funext j; cases j using Fin.cases <;> simp] at h
    exact h

theorem open_diff (i : W.S ⟶ X.S) [IsOpenImmersion i] (hi : i ≫ X.toSpec = W.toSpec)
    (hs : (Open.prime i P).locus ⊆ Set.range i) (N : PrimeNormalization P)
    {K B : Divisor X} {K' B' : Divisor W} {L Θ : Divisor N.T}
    (hk : ProperRestriction i K K') (hb : ProperRestriction i B B')
    (hd : IsDifferent (extend i hi hs N) K (B-(Open.prime i P).divisor) L Θ) :
    IsDifferent N K' (B'-P.divisor) L Θ := by
  have := Open.dominant i
  obtain ⟨hz,J,⟨t,ht⟩,hr,hp⟩ := hd
  rw [extend_ν] at hp
  have h : Open.divisor i (J+(Open.prime i P).divisor+(B-(Open.prime i P).divisor)) =
      Open.divisor i J + P.divisor + (B'-P.divisor) := by
    ext R
    simp only [Open.coeff,Finsupp.add_apply,Finsupp.sub_apply,((Open.proper i).mp hb).2]
    abel
  refine ⟨?_,Open.divisor i J,⟨dominantFunctionFieldMap i t,(map_ne_zero _).mpr ht.1,
    fun R => ?_⟩,open_residue i hi hs N hr,h ▸ open_proper i N.ν hp⟩
  · simpa [Prime.divisor,((Open.proper i).mp hb).2] using hz
  rw [Finsupp.sub_apply,Open.coeff,((Open.proper i).mp hk).2,
    ← Finsupp.sub_apply,ht.2,ord,ord,ord_dominantFunctionFieldMap_of_isOpenImmersion]
  rfl

end BCHM.Graphs.Cuts
end
