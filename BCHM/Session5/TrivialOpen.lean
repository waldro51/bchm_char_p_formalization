module

public import BCHM.Session5.TrivialClosed
public import BCHM.NefReductionSteps
import BCHM.Session5.LocalNegativity
import BCHM.Session1.Restriction
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport
import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.OrdPreimmersion
import StacksFrontier.AlgebraicGeometry.Morphisms.Dominant.FunctionFieldMap

/-! The corrected descent of a numerically trivial class only uses
normality on a neighbourhood of the projected fibre. Outside this
neighbourhood no compatibility of Weil equations is needed. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Stacks.Chow
open scoped Classical
universe u
namespace BCHM.NR
open BCHM.NV Session1
variable {k : Type u} [Field k] {X T W Y U : Variety k} {π : X.S ⟶ U.S}

private theorem equationOnOpenIff (i : Y.S ⟶ X.S) [IsOpenImmersion i] [IsDominant i]
    (D : Divisor X) (y : Y.S) (a : X.F) :
    LocalEquation (openDiv i D) y (dominantFunctionFieldMap i a) ↔ LocalEquation D (i y) a := by
  constructor
  · rintro ⟨V,hy,ha,he⟩
    refine ⟨i ''ᵁ V,⟨y,hy,rfl⟩,(map_ne_zero _).mp ha,fun P hp => ?_⟩
    obtain ⟨z,hz,heq⟩ := hp
    change i z = P.val at heq
    have hz' : Order.coheight z = 1 := by
      rw [← coheight_eq_of_isOpenImmersion i,heq,P.property]
    let Q : Prime Y := ⟨z,hz'⟩
    have eq : primeInclusion i Q = P := Subtype.ext heq
    rw [← eq,← openDiv_apply i D Q,he Q hz]
    exact congrArg Int.cast (ord_dominantFunctionFieldMap_of_isOpenImmersion i a Q.val)
  · rintro ⟨V,hy,ha,he⟩
    refine ⟨i ⁻¹ᵁ V,hy,(map_ne_zero _).mpr ha,fun Q hQ => ?_⟩
    rw [openDiv_apply,he (primeInclusion i Q) hQ]
    exact congrArg Int.cast (ord_dominantFunctionFieldMap_of_isOpenImmersion i a Q.val).symm

private theorem functionOnOpenIff (i : Y.S ⟶ X.S) [IsOpenImmersion i] [IsDominant i]
    (f : T.S ⟶ Y.S) (a : X.F) (s : T.F) :
    RestrictsFunction f (dominantFunctionFieldMap i a) s ↔ RestrictsFunction (f ≫ i) a s := by
  let x := f (genericPoint T.S)
  constructor
  · rintro ⟨b,hb,hs⟩
    obtain ⟨c,hc⟩ := (asIso (i.stalkMap x)).commRingCatIsoToRingEquiv.surjective b
    change i.stalkMap x c = b at hc
    subst b
    exact ⟨c,(dominantFunctionFieldMap i).injective
      ((dominantFunctionFieldMap_algebraMap i x c).trans hb),by rw [Scheme.Hom.stalkMap_comp]; exact hs⟩
  · rintro ⟨c,hc,hs⟩
    refine ⟨i.stalkMap x c,?_,?_⟩
    · exact (dominantFunctionFieldMap_algebraMap i x c).symm.trans (congrArg _ hc)
    · rw [Scheme.Hom.stalkMap_comp] at hs
      exact hs

private theorem cartierOnOpenIff (i : Y.S ⟶ X.S) [IsOpenImmersion i] (f : T.S ⟶ Y.S)
    {D : Divisor X} (hd : Cartier D) (B : Divisor T) :
    RestrictsCartier f (openDiv i D) B ↔ RestrictsCartier (f ≫ i) D B := by
  have : IsDominant i := ⟨i.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty i)⟩
  have surj : Function.Surjective (dominantFunctionFieldMap i) := by
    intro s
    let y := genericPoint Y.S
    obtain ⟨a,ha⟩ := (asIso (i.stalkMap y)).commRingCatIsoToRingEquiv.surjective s
    refine ⟨algebraMap _ X.S.functionField a,?_⟩
    rw [dominantFunctionFieldMap_algebraMap]
    change Y.S.presheaf.stalkSpecializes (specializes_refl y) _ = _
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    exact ha
  constructor
  · rintro ⟨-,hb,t,s,ht,hs,h⟩
    obtain ⟨t,rfl⟩ := surj t
    refine ⟨hd,hb,t,s,(equationOnOpenIff i _ _ _).mp ht,hs,fun P => ?_⟩
    obtain ⟨a,b,ha,hf,hb',he⟩ := h P
    obtain ⟨a,rfl⟩ := surj a
    exact ⟨a,b,(equationOnOpenIff i _ _ _).mp ha,(functionOnOpenIff i f _ _).mp
      (by rw [map_div₀]; exact hf),hb',he⟩
  · rintro ⟨-,hb,t,s,ht,hs,h⟩
    refine ⟨(openCartier i hd).2.1,hb,_,s,(equationOnOpenIff i D _ t).mpr ht,hs,fun P => ?_⟩
    obtain ⟨a,b,ha,hf,hb',he⟩ := h P
    exact ⟨_,b,(equationOnOpenIff i D _ a).mpr ha,by
      rw [← map_div₀]
      exact (functionOnOpenIff i f _ _).mpr hf,hb',he⟩

private theorem trivialThroughOpen [IsAlgClosed k]
    (i : Y.S ⟶ X.S) [IsOpenImmersion i] (hi : i ≫ X.toSpec = Y.toSpec) (hn : IsNormal Y.S)
    (hw : IsNormal W.S) (hp : IsHProjective W.toSpec) (ht : IsNormal T.S)
    (f : W.S ⟶ X.S) (hf : f ≫ X.toSpec = W.toSpec) (hfi : Set.range f ⊆ Set.range i)
    (g : T.S ⟶ X.S) (hg : g ≫ X.toSpec = T.toSpec) (hgf : Set.range g ⊆ Set.range f)
    {L : Divisor X} {N : Divisor W} (h : Restricts f L N) (hN : AbsTrivial N) :
    ∃ M : Divisor T, Restricts g L M ∧ AbsTrivial M := by
  let a := IsOpenImmersion.lift i f hfi
  let b := IsOpenImmersion.lift i g (hgf.trans hfi)
  have ea : a ≫ i = f := IsOpenImmersion.lift_fac _ _ _
  have eb : b ≫ i = g := IsOpenImmersion.lift_fac _ _ _
  have ha : a ≫ Y.toSpec = W.toSpec := by rw [← hi,← Category.assoc,ea,hf]
  have hb : b ≫ Y.toSpec = T.toSpec := by rw [← hi,← Category.assoc,eb,hg]
  obtain ⟨n,c,A,B,hB,hL,hM⟩ := h
  let E := fun j => openDiv i (A j)
  have he (j) : Cartier (E j) := (openCartier i (hB j).1).2.1
  let H := ∑ j, c j • E j
  have hr : Restricts a H N :=
    ⟨n,c,E,B,fun j => (cartierOnOpenIff i a (hB j).1 _).mpr (by rw [ea]; exact hB j),rfl,hM⟩
  choose D hD using fun j => restrictCartier_exists hn b (he j)
  let M := ∑ j, c j • D j
  have hm : Restricts b H M := ⟨n,c,E,D,hD,rfl,rfl⟩
  refine ⟨M,⟨n,c,A,D,fun j => ?_,hL,rfl⟩,⟨n,c,D,fun j => (hD j).2.1,rfl⟩,fun C => ?_⟩
  · rw [← eb]
    exact (cartierOnOpenIff i b (hB j).1 _).mp (hD j)
  rcases restrictDegree hn ht b hb hm C with h₀|⟨P,hP,h₀⟩
  · exact h₀
  refine h₀.trans (trivialOnImage hn hw hp ha ⟨n,c,E,he,rfl⟩ hr hN P ?_)
  rw [hP]
  rintro _ ⟨z,rfl⟩
  obtain ⟨w,hw⟩ := hgf (Set.mem_range_self (C.f z))
  refine ⟨w,i.isOpenEmbedding.injective ?_⟩
  change (a ≫ i) w = (b ≫ i) (C.f z)
  rwa [ea,eb]

/-- It suffices to have a normal open containing the projected fibre.
Nefness away from it is not used. -/
theorem graphFibreNormalOpen [IsAlgClosed k]
    (Q : MapGraph π) (G : Graph X) (r : GraphImage Q G)
    (L : Divisor X)
    (y : G.Y.S) (hy : IsClosed ({y} : Set G.Y.S))
    (F : NormalizedFibre Q.b (r.e.hom y)) (N : Divisor F.F)
    (hr : Restricts (F.a.f ≫ F.i ≫ Q.a.f) L N) (ht : AbsTrivial N)
    (V : X.S.Opens) (hn : IsNormal V.toScheme) (hv : G.fibre y ⊆ V) :
    ∃ (D : NormalizedFibre G.q y) (M : Divisor D.F),
      Restricts (D.a.f ≫ D.i ≫ G.p.f) L M ∧ AbsTrivial M := by
  let t := F.a.f ≫ F.i ≫ r.h
  have hrange : Set.range t = G.q ⁻¹' {y} := by
    unfold t
    rw [← Category.assoc,Scheme.Hom.comp_base, TopCat.coe_comp,Set.range_comp,
      normalizedFibreRange]
    have he (u : Q.W.S) : r.e.hom (G.q (r.h u)) = Q.b u :=
      congrArg (fun l : Q.W.S ⟶ Q.Y.S => l u) r.second
    ext z
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact r.e.hom.homeomorph.injective ((he u).trans hu)
    · obtain ⟨u,rfl⟩ := r.surj z
      exact fun hu => ⟨u,(he u).symm.trans (congrArg r.e.hom hu),rfl⟩
  have hi : IsIrreducible (G.q ⁻¹' {y}) := by
    rw [← hrange,← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image t t.continuous.continuousOn
  obtain ⟨D⟩ := normalizedFibreOfIrreducible _ G.proj y hy hi
  let f := D.a.f ≫ D.i ≫ G.p.f
  have hk : f ≫ X.toSpec = D.F.toSpec := by
    unfold f
    rw [Category.assoc,Category.assoc,G.p.projective.2,D.overK,D.a.projective.2]
  let g := F.a.f ≫ F.i ≫ Q.a.f
  have hk' : g ≫ X.toSpec = F.F.toSpec := by
    unfold g
    rw [Category.assoc,Category.assoc,Q.a.projective.2,F.overK,F.a.projective.2]
  have hg : Set.range g = G.fibre y := by
    have he : t ≫ G.p.f = g := by
      unfold t g
      rw [Category.assoc,Category.assoc,r.first]
    rw [← he,Scheme.Hom.comp_base,TopCat.coe_comp,Set.range_comp,hrange]
    rfl
  have hv' : Set.range g ⊆ Set.range V.ι := by rw [Scheme.Opens.range_ι,hg]; exact hv
  have hvn : (V : Set X.S).Nonempty := (Set.range_nonempty g).mono (hg.le.trans hv)
  refine ⟨D,trivialThroughOpen (Y := openPart X V hvn) V.ι rfl hn F.normal F.proper
    D.normal g hk' hv' f hk ?_ hr ht⟩
  rw [hg]
  rintro _ ⟨z,rfl⟩
  exact ⟨_,(normalizedFibreRange D).le (Set.mem_range_self z),rfl⟩

end BCHM.NR
end
