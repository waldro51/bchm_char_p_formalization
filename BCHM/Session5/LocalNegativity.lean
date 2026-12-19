module

public import BCHM.Session5.IncidenceOpen
public import BCHM.Session5.MovCovers
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport
import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.OrdPreimmersion
import StacksFrontier.AlgebraicGeometry.Morphisms.Dominant.FunctionFieldMap
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Stability

/-! Cartier restrictions to open parts and the negativity lemma on just
the open set where the exceptional difference is numerically trivial. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV
open Session1 NR
variable {k : Type u} [Field k] {X Y W U Z : Variety k}

theorem avoidNongeneric {ι : Type*} (y : ι → Y.S) (s : Finset ι) :
    ∃ O : Y.S.Opens, genericPoint Y.S ∈ O ∧ ∀ i ∈ s, y i ∈ O → y i = genericPoint Y.S := by
  let C : Set Y.S := ⋃ i ∈ s.filter (fun i => y i ≠ genericPoint Y.S), closure {y i}
  have hc : IsClosed C := isClosed_biUnion_finset fun _ _ => isClosed_closure
  refine ⟨⟨Cᶜ,hc.isOpen_compl⟩,?_,fun i hi hm => by_contra (fun h => hm ?_)⟩
  · intro h
    obtain ⟨i,hi,he⟩ := Set.mem_iUnion₂.mp h
    exact (Finset.mem_filter.mp hi).2
      (((specializes_iff_mem_closure.mpr he).antisymm (genericPoint_specializes _)).eq)
  · exact Set.mem_iUnion₂.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,h⟩,subset_closure (Set.mem_singleton _)⟩

def primeInclusion (i : Y.S ⟶ X.S) [IsOpenImmersion i] : Prime Y ↪ Prime X :=
  ⟨fun P => ⟨i P.val,(coheight_eq_of_isOpenImmersion i).trans P.property⟩,
    fun _ _ h => Subtype.ext (i.isOpenEmbedding.injective (congrArg Subtype.val h))⟩

def openDiv (i : Y.S ⟶ X.S) [IsOpenImmersion i] (D : Divisor X) : Divisor Y :=
  Finsupp.comapDomain _ D (primeInclusion i).injective.injOn

@[simp] theorem openDiv_apply (i : Y.S ⟶ X.S) [IsOpenImmersion i] (D : Divisor X) (Q : Prime Y) :
    openDiv i D Q = D (primeInclusion i Q) := rfl

theorem fieldOnDominant (i : Y.S ⟶ X.S) [IsDominant i] (t : X.F) :
    RestrictsFunction i t (dominantFunctionFieldMap i t) := by
  have hη : i (genericPoint Y.S) = genericPoint X.S :=
    ((tfae_isDominant_of_isIntegral i).out 1 2).mp (inferInstance : IsDominant i)
  obtain ⟨b, hb⟩ : ∃ b : X.S.presheaf.stalk (i (genericPoint Y.S)),
      algebraMap (X.S.presheaf.stalk (i (genericPoint Y.S))) X.S.functionField b = t := by
    rw [hη]
    refine ⟨t, ?_⟩
    change X.S.presheaf.stalkSpecializes (specializes_refl (genericPoint X.S)) t = t
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    rfl
  refine ⟨b, hb, ?_⟩
  rw [← hb, dominantFunctionFieldMap_algebraMap]
  change _ = Y.S.presheaf.stalkSpecializes (specializes_refl (genericPoint Y.S)) _
  rw [TopCat.Presheaf.stalkSpecializes_refl]
  rfl

theorem openCartier (i : Y.S ⟶ X.S) [IsOpenImmersion i] {D : Divisor X} (hd : Cartier D) :
    RestrictsCartier i D (openDiv i D) := by
  have : IsDominant i := ⟨i.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty i)⟩
  let e := dominantFunctionFieldMap i
  have hc : Cartier (openDiv i D) := by
    intro x
    obtain ⟨V,t,hv,ht,he⟩ := hd (i x)
    refine ⟨i ⁻¹ᵁ V,e t,hv,(map_ne_zero e).mpr ht,fun Q hQ => ?_⟩
    rw [openDiv_apply,he (primeInclusion i Q) hQ]
    exact congrArg Int.cast (ord_dominantFunctionFieldMap_of_isOpenImmersion i t Q.val).symm
  obtain ⟨t,ht⟩ := frames_of_cartier hd (i (genericPoint Y.S))
  have ht0 : t ≠ 0 := by obtain ⟨_,_,h,_⟩ := ht; exact h
  have hne := (map_ne_zero e).mpr ht0
  refine ⟨hd,hc,t,e t,ht,hne,fun P => ?_⟩
  obtain ⟨a,ha⟩ := frames_of_cartier hd (i P.val)
  refine ⟨a,e (a/t),ha,fieldOnDominant i _,?_,?_⟩
  · obtain ⟨_,_,ha,_⟩ := ha
    exact (map_ne_zero e).mpr (div_ne_zero ha ht0)
  · obtain ⟨_,hv,_,ha⟩ := ha
    rw [openDiv_apply,ha _ hv,map_div₀,mul_div_cancel₀ _ hne]
    exact congrArg Int.cast (ord_dominantFunctionFieldMap_of_isOpenImmersion i a P.val).symm

theorem openRestricts (i : Y.S ⟶ X.S) [IsOpenImmersion i] {D : Divisor X} (hd : RCartier D) :
    Restricts i D (openDiv i D) := by
  obtain ⟨n,c,A,hA,rfl⟩ := hd
  refine ⟨n,c,A,fun j => openDiv i (A j),fun j => openCartier i (hA j),rfl,?_⟩
  ext P
  simp only [openDiv_apply,Finset.sum_apply',Finsupp.smul_apply]

theorem openReal (i : Y.S ⟶ X.S) [IsOpenImmersion i] {D : Divisor X} (hd : RCartier D) :
    RCartier (openDiv i D) := by
  obtain ⟨n,c,_,B,hB,_,e⟩ := openRestricts i hd
  exact ⟨n,c,B,fun j => (hB j).2.1,e⟩

def Curve.onAmbient (i : Y.S ⟶ X.S) [IsOpenImmersion i] (hi : i ≫ X.toSpec = Y.toSpec)
    (C : Curve Y) : Curve X where
  T := C.T
  normal := C.normal
  dim := C.dim
  proper := C.proper
  f := C.f ≫ i
  overK := by rw [Category.assoc,hi,C.overK]
  nonconstant := by
    obtain ⟨x,y,h⟩ := C.nonconstant
    exact ⟨x,y,fun he => h (i.isOpenEmbedding.injective he)⟩

theorem openDegree [IsAlgClosed k] (i : Y.S ⟶ X.S) [IsOpenImmersion i]
    (hi : i ≫ X.toSpec = Y.toSpec) (hx : IsNormal X.S) (hy : IsNormal Y.S)
    {D : Divisor X} (hd : RCartier D) (C : Curve Y) :
    degree C (openDiv i D) = degree (Curve.onAmbient i hi C) D :=
  mapDegRestriction hy hy hx C C.overK hi (openRestricts i hd)

theorem openModel (a : Modification W X) (V : X.S.Opens) (hv : (V : Set X.S).Nonempty)
    (hw : ((a.f ⁻¹ᵁ V) : Set W.S).Nonempty) :
    ∃ b : Modification (openPart W _ hw) (openPart X _ hv), b.f = a.f ∣_ V := by
  have hp : IsProjectiveMorphism (a.f ∣_ V) :=
    IsHProjective.comp_isClosedImmersion (pullbackRestrictIsoRestrict a.f V).inv
      (IsProjectiveMorphism.baseChange a.projective.1 V.ι)
  have ho : ProjectiveOver (X := openPart W _ hw) (U := openPart X _ hv) (a.f ∣_ V) :=
    ⟨hp,by
      change (a.f ∣_ V) ≫ V.ι ≫ X.toSpec = (a.f ⁻¹ᵁ V).ι ≫ W.toSpec
      rw [morphismRestrict_ι_assoc,a.projective.2]⟩
  exact Resolution.modification_of_birational _ ho (a.birational.morphismRestrict V)

theorem localExceptionalZero [IsAlgClosed k] (a : Modification W X) (hx : IsNormal X.S)
    (hw : IsNormal W.S) {D : Divisor W} (hd : RCartier D) (V : X.S.Opens)
    (hp : ∀ E : Prime W, a.f E.val ∈ V → Order.coheight (a.f E.val) = 1 → D E = 0)
    (hz : ∀ C : Curve W, C.Vertical a.f → a.f (C.f (genericPoint C.T.S)) ∈ V → degree C D = 0) :
    ∀ E : Prime W, a.f E.val ∈ V → D E = 0 := by
  intro E hE
  let O := a.f ⁻¹ᵁ V
  let X' := openPart X V ⟨_,hE⟩
  let W' := openPart W O ⟨_,hE⟩
  let i : W'.S ⟶ W.S := O.ι
  have : IsOpenImmersion i := inferInstanceAs (IsOpenImmersion O.ι)
  have hx' : IsNormal X'.S := normalOpenPart X hx V
  have hw' : IsNormal W'.S := normalOpenPart W hw O
  obtain ⟨b,hb⟩ := openModel a V ⟨_,hE⟩ ⟨_,hE⟩
  have he : i ≫ a.f = b.f ≫ V.ι := by rw [hb,morphismRestrict_ι]
  let G := openDiv i D
  have hG : RCartier G := openReal i hd
  have hpush : PushesTo b G 0 := by
    intro P F hF
    have he' : a.f (i F.val) = V.ι P.val := by
      change (i ≫ a.f) F.val = _
      rw [he,Scheme.Hom.comp_apply,hF]
    exact hp _ (show a.f (i F.val) ∈ V from he'.symm ▸ P.val.property)
      (show Order.coheight (a.f (i F.val)) = 1 by
        rw [he',coheight_eq_of_isOpenImmersion V.ι]; exact P.property)
  have h0 (C : Curve W') (hv : C.Vertical b.f) : degree C G = 0 := by
    rw [show G = openDiv i D from rfl,openDegree i rfl hw hw' hd C]
    apply hz
    · intro x y
      change (i ≫ a.f) (C.f x) = (i ≫ a.f) (C.f y)
      rw [he]
      exact congrArg V.ι (hv x y)
    · exact (show i (C.f (genericPoint C.T.S)) ∈ O from (C.f (genericPoint C.T.S)).property)
  have hn : Nef b.f G := (nefCurveCriterion _ b.projective hw' _ hG).mpr
    (fun C hv => (h0 C hv).ge)
  have hm : Nef b.f (-G) := by
    have h := realSmul hG (-1)
    rw [neg_one_smul] at h
    apply (nefCurveCriterion _ b.projective hw' _ h).mpr
    intro C hv
    simpa [h0 C hv] using (degree_smul hw' C hG (-1)).ge
  have hp' : PushesTo b (-G) 0 := by
    intro P F hF
    rw [Finsupp.neg_apply,hpush P F hF,Finsupp.zero_apply,neg_zero]
  have hG0 : G = 0 := le_antisymm
    (neg_nonneg.mp (negativity b hx' hw' (-G) 0 (by rwa [neg_neg]) hp' le_rfl))
    (negativity b hx' hw' G 0 hm hpush le_rfl)
  let z : O.toScheme := ⟨E.val,hE⟩
  let F : Prime W' := ⟨z,(coheight_eq_of_isOpenImmersion O.ι).symm.trans E.property⟩
  have hr : primeInclusion i F = E := Subtype.ext rfl
  rw [← hr,← openDiv_apply,show openDiv i D = 0 from hG0]
  rfl

end BCHM.NV
end
