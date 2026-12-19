module

public import BCHM.Session2.ResolutionBlowup
public import BCHM.Session2.ResolutionIdeal
public import BCHM.Session3.OpenModel
public import BCHM.Session5.DesBaseIdeal
public import BCHM.Session5.DimCurve
public import BCHM.Session5.GraphOpen
public import BCHM.Session5.LocalNegativity
public import BCHM.Session5.NormalBase
public import BCHM.Session5.NullParameters
import BCHM.Session1.HilbertLower
import BCHM.Session1.ProjectiveAmple
import BCHM.Session5.MovGeneral
import BCHM.Session5.MovLifts
import Mathlib.Tactic.Linarith
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport
import StacksFrontier.AlgebraicGeometry.Morphisms.Closure.ImmersionImage
import StacksFrontier.AlgebraicGeometry.Morphisms.Dominant.FunctionFieldMap
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Extend a real Cartier divisor on a normal open by modifying only the
boundary. For one Cartier divisor, first add a Cartier divisor to its Weil
closure to make it effective. Its divisorial ideal is invertible over the
original open, so the normalized blowup retains this open. Successive
such modifications treat a finite real linear combination. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.Complete
open Session1 Dimension.CurveTheory
variable {k : Type u} [Field k] {X Y W T : Variety k}

lemma openSurj (i : Y.S ⟶ X.S) [IsOpenImmersion i] [IsDominant i] :
    Function.Surjective (dominantFunctionFieldMap i) := by
  let f := i.stalkMap (genericPoint Y.S)
  have hη := genericPoint_eq_of_isOpenImmersion i
  have h : ∀ x : X.S, ∀ g : X.S.presheaf.stalk x ⟶ Y.S.functionField,
      IsIso g → ∀ e : x = genericPoint X.S, Function.Surjective ((e ▸ g :
        X.S.presheaf.stalk (genericPoint X.S) ⟶ Y.S.functionField).hom) := by
    rintro _ g h rfl
    exact (asIso g).commRingCatIsoToRingEquiv.surjective
  exact h _ f inferInstance hη

lemma polar (hx : IsNormal X.S) (hp : IsHProjective X.toSpec) :
    ∃ H : Divisor X, AbsAmple H ∧ Cartier H := by
  let f : X.S ⟶ (point k).S := X.toSpec
  have hf : ProjectiveOver f := ⟨hp, Category.comp_id _⟩
  obtain ⟨H,ha,_⟩ := effectiveAmple hx hf
  exact ⟨H,⟨_,f,inferInstanceAs (IsIso (𝟙 (Spec (.of k)))),hf,ampleOfCartier ha⟩,ha.1⟩

lemma clear (hx : IsNormal X.S) (hp : IsHProjective X.toSpec) {D : Divisor X}
    (hd : ∀ P ∈ D.support, ∃ t : X.F, t ≠ 0 ∧ D P = (ord P t : ℝ)) :
    ∃ H : Divisor X, Cartier H ∧ 0 ≤ D + H := by
  obtain ⟨A,⟨B,f,hB,_,ha⟩,hc⟩ := polar hx hp
  let e := Fintype.equivFin D.support
  choose t ht he using fun P : D.support => hd P P.property
  obtain ⟨m,w,_,hw,hs,h⟩ := clear_family hB hc ha (t ∘ e.symm)
  obtain ⟨J,hJ,_⟩ := principalExists w hw
  have hcJ : Cartier J := fun _ => ⟨⊤,w,trivial,hw,fun Q _ => hJ.2 Q⟩
  refine ⟨J + m • A,cartier_add hcJ (cartierNat hc m),fun P => ?_⟩
  simp only [Finsupp.zero_apply,Finsupp.add_apply,hJ.2 P,Finsupp.smul_apply,nsmul_eq_mul]
  by_cases hP : P ∈ D.support
  · let Q : D.support := ⟨P,hP⟩
    have h' : IsSection A ⊤ m (w * t Q) := by simpa using h (e Q)
    have h'' := (unroundedSectionTest A ⊤ m _ (mul_ne_zero hw (ht Q))).mp h' P trivial
    rw [ord,Scheme.ord_mul hw (ht Q),Int.cast_add] at h''
    rw [show D P = _ from he Q]
    unfold ord
    linarith
  rw [Finsupp.notMem_support_iff.mp hP,zero_add]
  exact (unroundedSectionTest A ⊤ m _ hw).mp hs P trivial

end BCHM.NV.Complete
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Stacks.Chow
open scoped Classical
universe u
namespace BCHM.NV.Complete
open Session1
variable {k : Type u} [Field k] {X Y W T : Variety k}

lemma localEquations (i : Y.S ⟶ X.S) [IsOpenImmersion i] {D : Divisor Y}
    (hd : Cartier D) : ∃ E : Divisor X, openDiv i E = D ∧
      (∀ P ∈ E.support, ∃ t : X.F, t ≠ 0 ∧ E P = (ord P t : ℝ)) ∧
      ∀ x : Y.S, ∃ t : X.F, LocalEquation E (i x) t := by
  have : IsDominant i := ⟨i.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty i)⟩
  let E := Finsupp.embDomain (primeInclusion i) D
  have he (Q : Prime Y) : E (primeInclusion i Q) = D Q := Finsupp.embDomain_apply_self _ _ Q
  have hl (x : Y.S) : ∃ t : X.F, LocalEquation E (i x) t := by
    obtain ⟨U,z,hx,hz,hu⟩ := hd x
    obtain ⟨t,rfl⟩ := openSurj i z
    refine ⟨t,i ''ᵁ U,⟨x,hx,rfl⟩,(map_ne_zero _).mp hz,fun P hP => ?_⟩
    obtain ⟨y,hy,h⟩ := hP
    change i y = P.val at h
    let Q : Prime Y := ⟨y,by rw [← coheight_eq_of_isOpenImmersion i,h]; exact P.property⟩
    have hq : primeInclusion i Q = P := Subtype.ext h
    rw [← hq,he,hu Q hy]
    exact congrArg Int.cast (ord_dominantFunctionFieldMap_of_isOpenImmersion i t Q.val)
  refine ⟨E,Finsupp.ext he,?_,hl⟩
  intro P hP
  rw [show E = _ from rfl,Finsupp.support_embDomain] at hP
  obtain ⟨Q,_,rfl⟩ := Finset.mem_map.mp hP
  obtain ⟨t,V,hv,ht,hh⟩ := hl Q.val
  exact ⟨t,ht,hh _ hv⟩

lemma effectiveOn (hx : IsNormal X.S) (i : Y.S ⟶ X.S) [IsOpenImmersion i]
    {D : Divisor X} (hd : 0 ≤ D)
    (hl : ∀ x : Y.S, ∃ t : X.F, LocalEquation D (i x) t) :
    Stacks.Divisors.IsEffectiveCartierDivisor ((vanishingSheaf hx D).comap i.opensRange.ι) := by
  apply isEffectiveCartierDivisor_of_stalk_regular_principal
  intro x _
  have eq : ∃ t : X.F, LocalEquation D (i.opensRange.ι x) t := by
    obtain ⟨y,hy⟩ := (show i.opensRange.ι x ∈ Set.range i from x.property)
    rw [← hy]; exact hl y
  obtain ⟨t,ht⟩ := eq
  obtain ⟨z,hz,he⟩ := vanishingStalk hx hd ht
  obtain ⟨_,_,ht,_⟩ := ht
  have hz0 : z ≠ 0 := fun he => ht (hz.symm.trans (by rw [he,map_zero]))
  let e := (asIso (i.opensRange.ι.stalkMap x)).commRingCatIsoToRingEquiv
  refine ⟨i.opensRange.ι.stalkMap x z,isRegular_iff_ne_zero.mpr
    ((map_ne_zero_iff e e.injective).mpr hz0),?_⟩
  rw [stalk_comap,he,Ideal.map_span,Set.image_singleton]

end BCHM.NV.Complete
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Stacks.Divisors
open scoped Classical
universe u
namespace BCHM.NV.Complete
open Session1
variable {k : Type u} [Field k] {X Y W T : Variety k}

lemma effectivePull (a : Modification W X) (I : X.S.IdealSheafData)
    (he : IsEffectiveCartierDivisor I) : IsEffectiveCartierDivisor (I.comap a.f) := by
  apply isEffectiveCartierDivisor_of_stalk_regular_principal
  intro x _
  obtain ⟨z,hz,he⟩ := exists_isRegular_stalk_eq_span_of_isEffectiveCartierDivisor I he (a.f x)
  have hz0 := isRegular_iff_ne_zero.mp hz
  have hn : a.f.stalkMap x z ≠ 0 := by
    intro h
    exact (map_ne_zero a.pull).mpr (Scheme.algebraMap_functionField_ne_zero hz0)
      ((a.pull_stalk x z).symm.trans (by rw [h,map_zero]))
  refine ⟨a.f.stalkMap x z,isRegular_iff_ne_zero.mpr hn,?_⟩
  rw [stalk_comap,he,Ideal.map_span,Set.image_singleton]

lemma blowOn (i : Y.S ⟶ X.S) [IsOpenImmersion i] (hy : IsNormal Y.S)
    (I : X.S.IdealSheafData) (hn : I ≠ ⊥)
    (he : IsEffectiveCartierDivisor (I.comap i.opensRange.ι)) :
    ∃ (W : Variety k) (a : Modification W X) (j : Y.S ⟶ W.S),
      IsNormal W.S ∧ IsOpenImmersion j ∧ j ≫ a.f = i ∧
        IsEffectiveCartierDivisor (I.comap a.f) := by
  obtain ⟨T,b,hb,hi⟩ := Resolution.blowUp_open (X := X) I hn i.opensRange he
  let r := i.isoOpensRange.hom ≫ inv (b.f ∣_ i.opensRange) ≫ (b.f ⁻¹ᵁ i.opensRange).ι
  have hr : r ≫ b.f = i := by
    unfold r
    rw [Category.assoc,Category.assoc,← morphismRestrict_ι,IsIso.inv_hom_id_assoc]
    exact i.isoOpensRange_hom_ι
  obtain ⟨W,c,hw,hc⟩ := Resolution.normalization T
  obtain ⟨j,hj,h⟩ := Session3.Open.lift_normalization r hy c
  refine ⟨W,chainMod c b,j,hw,hj,?_,?_⟩
  · change j ≫ c.f ≫ b.f = i
    rw [← Category.assoc,h,hr]
  change IsEffectiveCartierDivisor (I.comap (c.f ≫ b.f))
  rw [Scheme.IdealSheafData.comap_comp]
  exact effectivePull c _ hi

lemma extendEffective (hx : IsNormal X.S) (i : Y.S ⟶ X.S) [IsOpenImmersion i]
    (hy : IsNormal Y.S) {D : Divisor X} (hd : 0 ≤ D)
    (hl : ∀ x : Y.S, ∃ t : X.F, LocalEquation D (i x) t) :
    ∃ (W : Variety k) (a : Modification W X) (j : Y.S ⟶ W.S) (_hj : IsOpenImmersion j) (G : Divisor W),
      IsNormal W.S ∧ j ≫ a.f = i ∧ Cartier G ∧ openDiv j G = openDiv i D := by
  let I := vanishingSheaf hx D
  have hn : I ≠ ⊥ := by
    obtain ⟨t,ht⟩ := hl (genericPoint Y.S)
    rw [genericPoint_eq_of_isOpenImmersion i] at ht
    obtain ⟨z,hz,he⟩ := vanishingStalk hx hd ht
    obtain ⟨_,_,ht,_⟩ := ht
    have hz0 : z ≠ 0 := fun he => ht (hz.symm.trans (by rw [he,map_zero]))
    have hu : IsUnit z := (isUnit_iff_ne_zero (G₀ := X.F)).mpr hz0
    have hh := (stalk_eq_top_iff_notMem_support I _).mp (he.trans (Ideal.span_singleton_eq_top.mpr hu))
    intro hi
    rw [hi,Scheme.IdealSheafData.support_bot] at hh
    exact hh trivial
  obtain ⟨W,a,j,hw,hj,he,ha⟩ := blowOn i hy I hn (effectiveOn hx i hd hl)
  obtain ⟨G,hG,_,_,hg⟩ := Resolution.ExceptionalDivisor.divisor (Y := W) _ ha
  refine ⟨W,a,j,hj,G,hw,he,hG,?_⟩
  ext Q
  let P := primeInclusion j Q
  have hp : a.f P.val = (primeInclusion i Q).val :=
    congrArg (fun g : Y.S ⟶ X.S => g Q.val) he
  obtain ⟨t,ht⟩ := hl Q.val
  have hP : LocalEquation D (a.f P.val) t := hp.symm ▸ ht
  obtain ⟨z,hz,h⟩ := vanishingStalk hx hd hP
  obtain ⟨U,hu,h0,hu'⟩ := ht
  rw [openDiv_apply,openDiv_apply,hu' _ hu,hg _ (a.pull t) ((map_ne_zero _).mpr h0)]
  · rw [a.ord_pull hx hw P _ hp]
  refine ⟨a.f.stalkMap P.val z,(a.pull_stalk _ _).trans (congrArg a.pull hz),?_⟩
  rw [stalk_comap,h,Ideal.map_span,Set.image_singleton]

end BCHM.NV.Complete
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Stacks.Divisors
open scoped Classical
universe u
namespace BCHM.NV.Complete
open Session1
variable {k : Type u} [Field k] {X Y W T : Variety k}

def Extends (i : Y.S ⟶ X.S) (D : Divisor Y) : Prop :=
  ∃ (W : Variety k) (a : Modification W X) (j : Y.S ⟶ W.S) (_hj : IsOpenImmersion j) (G : Divisor W),
    IsNormal W.S ∧ j ≫ a.f = i ∧ RCartier G ∧ openDiv j G = D

lemma pullOpen (i : Y.S ⟶ X.S) [IsOpenImmersion i] (j : Y.S ⟶ W.S)
    [IsOpenImmersion j] (a : Modification W X) (he : j ≫ a.f = i)
    {L : Divisor W} {H : Divisor X} (ht : PushesTo a L H) : openDiv j L = openDiv i H := by
  ext Q
  exact ht (primeInclusion i Q) (primeInclusion j Q) (congrArg (fun f : Y.S ⟶ X.S => f Q.val) he)

lemma add {i : Y.S ⟶ X.S} {D E : Divisor Y} (hp : IsHProjective X.toSpec)
    (hd : Extends i D) (he : ∀ (Z : Variety k) (j : Y.S ⟶ Z.S) [IsOpenImmersion j],
      IsNormal Z.S → IsHProjective Z.toSpec → Extends j E) :
    Extends i (D+E) := by
  obtain ⟨W,a,j,hj,L,hw,ha,hl,rfl⟩ := hd
  have hp' : IsHProjective W.toSpec := by
    rw [← a.projective.2]
    exact IsProjectiveMorphism.comp a.projective.1 hp
  obtain ⟨T,b,r,hr,M,ht,hb,hm,rfl⟩ := he W j hw hp'
  obtain ⟨N,_,hn,hs⟩ := pullbackExists hw ht b L hl
  refine ⟨T,chainMod b a,r,hr,N+M,ht,?_,realAdd hn hm,?_⟩
  · change r ≫ b.f ≫ a.f = i
    rw [← Category.assoc,hb,ha]
  rw [← pullOpen j r b hb hs]
  exact Finsupp.ext fun _ => rfl

lemma scale {i : Y.S ⟶ X.S} {D : Divisor Y} (c : ℝ) (hd : Extends i D) :
    Extends i (c • D) := by
  obtain ⟨W,a,j,hj,L,hw,ha,hl,rfl⟩ := hd
  exact ⟨W,a,j,hj,c • L,hw,ha,realSmul hl c,Finsupp.ext fun _ => rfl⟩

lemma extendCartier (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (i : Y.S ⟶ X.S) [IsOpenImmersion i] (hy : IsNormal Y.S) {D : Divisor Y}
    (hd : Cartier D) : Extends i D := by
  obtain ⟨E,hE,hp',hl⟩ := localEquations i hd
  obtain ⟨H,hH,hh⟩ := clear hx hp hp'
  have hm (x : Y.S) : ∃ t, LocalEquation (E+H) (i x) t := by
    obtain ⟨u,hu⟩ := hl x
    obtain ⟨v,hv⟩ := frames_of_cartier hH (i x)
    exact ⟨u*v,frame_mul hu hv⟩
  obtain ⟨W,a,j,hj,G,hw,he,hG,hg⟩ := extendEffective hx i hy hh hm
  obtain ⟨L,_,hL,ht⟩ := pullbackExists hx hw a H (realCartier hH)
  refine ⟨W,a,j,hj,G-L,hw,he,realSub (realCartier hG) hL,?_⟩
  have eq : openDiv j (G-L) = openDiv j G - openDiv j L := Finsupp.ext fun _ => rfl
  rw [eq,hg,pullOpen i j a he ht,← hE]
  ext P
  simp only [openDiv_apply,Finsupp.add_apply,Finsupp.sub_apply,add_sub_cancel_right]

lemma extendReal (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (i : Y.S ⟶ X.S) [IsOpenImmersion i] (hy : IsNormal Y.S) {D : Divisor Y}
    (hd : RCartier D) : Extends i D := by
  obtain ⟨n,c,A,hA,rfl⟩ := hd
  have h (s : Finset (Fin n)) : Extends i (∑ l ∈ s, c l • A l) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact ⟨X,Modification.identity X,i,inferInstance,0,hx,Category.comp_id _,realZero,
        Finsupp.ext fun _ => rfl⟩
    | @insert l s hls ih =>
      rw [Finset.sum_insert hls,add_comm]
      exact add hp ih fun W j _ hw hW => scale _ (extendCartier hw hW j hy (hA l))
  exact h _

end BCHM.NV.Complete
end

/-! Reduction of spreading to a projective morphism of normal projective
varieties. The total space is compactified over the compactification of
the base, then modified along its boundary to extend the test divisor.
Properness retains the whole of every original fibre. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.Complete
variable {k : Type u} [Field k] {X U Y V : Variety k} {π : X.S ⟶ U.S}

lemma compactifyOver (X V : Variety k) (f : X.S ⟶ V.S) (hx : IsNormal X.S)
    (he : f ≫ V.toSpec = X.toSpec) :
    ∃ (Y : Variety k) (i : X.S ⟶ Y.S) (q : Y.S ⟶ V.S), IsNormal Y.S ∧
      IsOpenImmersion i ∧ ProjectiveOver q ∧ i ≫ q = f := by
  obtain ⟨n,u,hu,_,eu⟩ := X.quasiProjective
  let p := projectiveSpaceOver n (Spec (.of k)) ↘ Spec (.of k)
  have h : u ≫ p = f ≫ V.toSpec := eu.trans he.symm
  let r := pullback.lift u f h
  have : IsImmersion r := by
    have : IsImmersion (r ≫ pullback.fst p V.toSpec) := by
      rw [show r ≫ pullback.fst p V.toSpec = u from pullback.lift_fst _ _ _]
      exact hu
    exact IsImmersion.of_comp r (pullback.fst p V.toSpec)
  have : QuasiCompact r := by
    have := X.compact
    have : AlgebraicGeometry.IsNoetherian X.S := {}
    exact quasiCompact_of_compactSpace _
  let q := r.imageι ≫ pullback.snd p V.toSpec
  have hp : IsProjectiveMorphism p := ⟨n,𝟙 _,inferInstance,Category.id_comp _⟩
  have hq : IsProjectiveMorphism q :=
    IsHProjective.comp_isClosedImmersion r.imageι (IsProjectiveMorphism.baseChange hp V.toSpec)
  have := isProper_of_isProjectiveMorphism q hq
  have : IsLocallyNoetherian r.image := LocallyOfFiniteType.isLocallyNoetherian q
  have : IrreducibleSpace r.image := by
    apply (irreducibleSpace_def _).mpr
    change IsIrreducible (Set.univ : Set r.image)
    rw [← r.toImage.denseRange.closure_range]
    simpa only [Set.image_univ] using
      ((IrreducibleSpace.isIrreducible_univ X.S).image r.toImage r.toImage.continuous.continuousOn).closure
  have : AlgebraicGeometry.IsIntegral r.image := isIntegral_of_irreducibleSpace_of_isReduced _
  let Z : Variety k := ⟨r.image,q ≫ V.toSpec,Resolution.quasiProjective_comp (X := V) q hq⟩
  have hr : r.toImage ≫ q = f := by
    unfold q
    rw [← Category.assoc,Scheme.Hom.toImage_imageι]
    exact pullback.lift_snd _ _ _
  obtain ⟨W,b,hw,hb⟩ := Resolution.normalization Z
  have : IsOpenImmersion r.toImage := isOpenImmersion_toImage r (Or.inl inferInstance)
  obtain ⟨j,hj,ej⟩ := Session3.Open.lift_normalization (X := Z) r.toImage hx b
  refine ⟨W,j,b.f ≫ q,hw,hj,⟨IsProjectiveMorphism.comp b.projective.1 hq,?_⟩,?_⟩
  · rw [Category.assoc]; exact b.projective.2
  rw [← Category.assoc,ej]
  exact hr

lemma allFibres (hπ : ProjectiveOver π) (i : X.S ⟶ Y.S) [IsOpenImmersion i]
    (j : U.S ⟶ V.S) [IsOpenImmersion j] (q : Y.S ⟶ V.S) (hq : ProjectiveOver q)
    (he : i ≫ q = π ≫ j) (u : U.S) :
    i '' (π ⁻¹' {u}) = q ⁻¹' {j u} := by
  let l := pullback.lift i π he
  let t := pullback.fst q j
  have ht : l ≫ t = i := pullback.lift_fst _ _ _
  have hl : IsProper (l ≫ pullback.snd q j) := by
    rw [show l ≫ pullback.snd q j = π from pullback.lift_snd _ _ _]
    exact isProper_of_isProjectiveMorphism _ hπ.1
  have := hq.1.isSeparated
  have := IsProper.of_comp l (pullback.snd q j)
  have hn : Nonempty (pullback q j : Scheme.{u}) := ⟨l (genericPoint X.S)⟩
  have := isIntegral_of_isOpenImmersion t
  have hsur (w : (pullback q j : Scheme.{u})) : w ∈ Set.range l := by
    apply (genericPoint_specializes w).mem_closed l.isClosedMap.isClosed_range
    refine ⟨genericPoint X.S,t.isOpenEmbedding.injective ?_⟩
    change (l ≫ t) _ = _
    rw [ht,genericPoint_eq_of_isOpenImmersion i,genericPoint_eq_of_isOpenImmersion t]
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (congrArg (fun g : X.S ⟶ V.S => g x) he).trans (congrArg j hx)
  · intro hy
    obtain ⟨w,h₁,h₂⟩ := Scheme.Pullback.exists_preimage_pullback (f := q) (g := j) y u hy
    obtain ⟨x,rfl⟩ := hsur w
    refine ⟨x,?_,?_⟩
    · exact (congrArg (fun g : X.S ⟶ U.S => g x) (pullback.lift_snd _ _ he)).symm.trans h₂
    exact (congrArg (fun g : X.S ⟶ Y.S => g x) ht).symm.trans h₁

lemma onto (hs : Function.Surjective π) (i : X.S ⟶ Y.S)
    (j : U.S ⟶ V.S) [IsOpenImmersion j] (q : Y.S ⟶ V.S) (hq : ProjectiveOver q)
    (he : i ≫ q = π ≫ j) : Function.Surjective q := by
  have := isProper_of_isProjectiveMorphism _ hq.1
  intro v
  apply (genericPoint_specializes v).mem_closed q.isClosedMap.isClosed_range
  obtain ⟨x,hx⟩ := hs (genericPoint U.S)
  exact ⟨i x,(congrArg (fun g : X.S ⟶ V.S => g x) he).trans
    ((congrArg j hx).trans (genericPoint_eq_of_isOpenImmersion j))⟩

end BCHM.NV.Complete
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.Complete
variable {k : Type u} [Field k] {X U Y V : Variety k} {π : X.S ⟶ U.S}

def TrivialAlong (π : X.S ⟶ U.S) (D : Divisor X) (u : U.S) : Prop :=
  ∀ C : Curve X, Set.range C.f ⊆ π ⁻¹' {u} → degree C D = 0

def GeneralTest (π : X.S ⟶ U.S) (D : Divisor X) : Prop :=
  VeryGeneral U fun u => IsIrreducible (π ⁻¹' {u}) ∧ TrivialAlong π D u

def OpenTest (π : X.S ⟶ U.S) (D : Divisor X) : Prop :=
  ∃ O : U.S.Opens, genericPoint U.S ∈ O ∧
    ∀ u ∈ O, IsClosed ({u} : Set U.S) → TrivialAlong π D u

def graph (hπ : ProjectiveOver π) (hs : Function.Surjective π)
    (hn : IsNormal U.S) (hp : IsHProjective U.toSpec) :
    NR.Graph X := by
  have := U.quasiProjective.isSeparated
  have h : 𝟙 X.S ≫ X.toSpec = π ≫ U.toSpec := (Category.id_comp _).trans hπ.2.symm
  have hg : IsClosedImmersion (pullback.lift (𝟙 X.S) π h) := by
    have : IsClosedImmersion (pullback.lift (𝟙 X.S) π h ≫ pullback.fst X.toSpec U.toSpec) := by
      rw [pullback.lift_fst]; infer_instance
    exact IsClosedImmersion.of_comp _ (pullback.fst X.toSpec U.toSpec)
  exact ⟨X,U,hn,hp,Modification.identity _,π,hπ,hs,h,hg⟩

lemma fromNormal (hπ : ProjectiveOver π) (hs : Function.Surjective π)
    (hx : IsNormal X.S) (hp : IsHProjective U.toSpec) (D : Divisor X)
    (hd : GeneralTest π D)
    (hnorm : ∀ (V : Variety k) (q : X.S ⟶ V.S), ProjectiveOver q →
      Function.Surjective q → IsNormal V.S → IsHProjective V.toSpec →
      GeneralTest q D → OpenTest q D) : OpenTest π D := by
  obtain ⟨B⟩ := normalBaseExists U
  obtain ⟨q,he,_⟩ := B.lift X π hx hs
  have := B.a.projective.1.isSeparated
  have hq : ProjectiveOver q :=
    ⟨IsProjectiveMorphism.of_comp _ B.a.f (by rw [he]; exact hπ.1),
      by rw [← B.a.projective.2,← Category.assoc,he,hπ.2]⟩
  have := isProper_of_isProjectiveMorphism _ B.a.projective.1
  obtain ⟨O,⟨u,hu⟩,hO⟩ := isoOpenOfBirational B.a.f B.a.birational
  have hf (v : B.V.S) (hv : B.a.f v ∈ O) : q ⁻¹' {v} = π ⁻¹' {B.a.f v} := by
    ext x
    rw [← he]
    exact ⟨fun h => congrArg B.a.f h,fun h => NR.pointUnique ⟨O,hv,hO⟩ h⟩
  have hvs := Resolution.surjective B.a
  have hG : GeneralTest q D := by
    have H := VeryGeneral.inter hd (VeryGeneral.ofOpen O ⟨_,hu⟩)
    apply (H.pull B.a.f B.a.projective.2 hvs.denseRange).imp
    rintro v ⟨⟨hI,hT⟩,hv⟩
    refine ⟨(hf v hv).symm ▸ hI,fun C hC => hT C ?_⟩
    rwa [hf v hv] at hC
  obtain ⟨A,hA,h⟩ := hnorm B.V q hq (B.onto hπ hs he) B.normal (B.projects hp) hG
  let F := B.a.f '' (A : Set B.V.S)ᶜ
  have hF : IsClosed F := B.a.f.isClosedMap _ A.isOpen.isClosed_compl
  let V : U.S.Opens := ⟨Fᶜ,hF.isOpen_compl⟩
  have ho : genericPoint U.S ∈ O := (genericPoint_specializes u).mem_open O.isOpen hu
  have hv : genericPoint U.S ∈ V := by
    rintro ⟨x,hx,hx'⟩
    have he' : B.a.f (genericPoint B.V.S) = genericPoint U.S :=
      ((tfae_isDominant_of_isIntegral B.a.f).out 1 2).mp (show IsDominant B.a.f from ⟨hvs.denseRange⟩)
    have hxe := NR.pointUnique (a := B.a.f) (x := genericPoint B.V.S) ⟨O,he'.symm ▸ ho,hO⟩
      (hx'.trans he'.symm)
    exact hx (hxe.symm ▸ hA)
  refine ⟨O ⊓ V,⟨ho,hv⟩,fun u hu hc C hC => ?_⟩
  obtain ⟨v,rfl⟩ := hvs u
  have hV : v ∈ A := by_contra fun hv' => hu.2 ⟨v,hv',rfl⟩
  have := B.finite
  have : DiscreteTopology (B.a.f ⁻¹' {B.a.f v}) :=
    isDiscrete_iff_discreteTopology.mp (B.a.f.isDiscrete_preimage_singleton _)
  have hv' := (hc.preimage B.a.f.continuous).isClosedEmbedding_subtypeVal.isClosedMap
    {⟨v,rfl⟩} isClosed_singleton
  exact h v hV (by simpa only [Set.image_singleton] using hv') C (by rw [hf _ hu.1]; exact hC)

end BCHM.NV.Complete
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.Complete
variable {k : Type u} [Field k] [IsAlgClosed k] [Uncountable k]
  {X U Y V : Variety k} {π : X.S ⟶ U.S}

lemma transferTest (hπ : ProjectiveOver π) (i : X.S ⟶ Y.S) [IsOpenImmersion i]
    (j : U.S ⟶ V.S) [IsOpenImmersion j] (hj : j ≫ V.toSpec = U.toSpec)
    (q : Y.S ⟶ V.S) (hq : ProjectiveOver q) (he : i ≫ q = π ≫ j)
    (hx : IsNormal X.S) (hy : IsNormal Y.S) {D : Divisor Y} (hd : RCartier D)
    (hg : GeneralTest π (openDiv i D)) : GeneralTest q D := by
  have hi : i ≫ Y.toSpec = X.toSpec := by
    rw [← hq.2,← Category.assoc,he,Category.assoc,hj,hπ.2]
  apply (VeryGeneral.push hg j hj (j.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty j))).imp
  rintro _ ⟨u,_,rfl,hI,hT⟩
  have hr := allFibres hπ i j q hq he u
  refine ⟨hr ▸ hI.image i i.continuous.continuousOn,fun C hC => ?_⟩
  rw [← hr] at hC
  have hsub : Set.range C.f ⊆ Set.range i := hC.trans (Set.image_subset_range _ _)
  let f := IsOpenImmersion.lift i C.f hsub
  have hf : f ≫ i = C.f := IsOpenImmersion.lift_fac _ _ _
  let A : Curve X := ⟨C.T,C.normal,C.dim,C.proper,f,by rw [← hi,← Category.assoc,hf,C.overK],by
    obtain ⟨x,y,hne⟩ := C.nonconstant
    exact ⟨x,y,fun h => hne (by rw [← hf,Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,h])⟩⟩
  have hA : Set.range A.f ⊆ π ⁻¹' {u} := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨z,hz,he⟩ := hC (Set.mem_range_self x)
    have hx : z = A.f x := i.isOpenEmbedding.injective
      (he.trans (congrArg (fun g : C.T.S ⟶ Y.S => g x) hf).symm)
    exact hx ▸ hz
  have eq : degree (Curve.onAmbient i hi A) D = degree C D := by
    change degree (Curve.mk C.T C.normal C.dim C.proper (f ≫ i) _ _) D = _
    simp only [hf]
  rw [← eq,← openDegree i hi hy hx hd]
  exact hT A hA

lemma transferOpen (hπ : ProjectiveOver π) (i : X.S ⟶ Y.S) [IsOpenImmersion i]
    (j : U.S ⟶ V.S) [IsOpenImmersion j] (hj : j ≫ V.toSpec = U.toSpec)
    (q : Y.S ⟶ V.S) (hq : ProjectiveOver q) (he : i ≫ q = π ≫ j)
    (hx : IsNormal X.S) (hy : IsNormal Y.S) {D : Divisor Y} (hd : RCartier D)
    (hg : OpenTest q D) : OpenTest π (openDiv i D) := by
  have hi : i ≫ Y.toSpec = X.toSpec := by
    rw [← hq.2,← Category.assoc,he,Category.assoc,hj,hπ.2]
  obtain ⟨A,hA,h⟩ := hg
  refine ⟨j ⁻¹ᵁ A,show j _ ∈ A from (genericPoint_eq_of_isOpenImmersion j).symm ▸ hA,?_⟩
  intro u hu hc C hC
  rw [openDegree i hi hy hx hd]
  apply h (j u) hu (NR.closedImage j hj u hc)
  rintro _ ⟨t,rfl⟩
  exact (congrArg (fun f : X.S ⟶ V.S => f (C.f t)) he).trans
    (congrArg j (show π (C.f t) = u from hC (Set.mem_range_self t)))

lemma reduction (hπ : ProjectiveOver π) (hs : Function.Surjective π)
    (hx : IsNormal X.S) (D : Divisor X) (hd : RCartier D) (hg : GeneralTest π D)
    (hproj : ∀ (Y V : Variety k) (q : Y.S ⟶ V.S), ProjectiveOver q →
      Function.Surjective q → IsNormal Y.S → IsNormal V.S → IsHProjective V.toSpec →
      ∀ E : Divisor Y, RCartier E → GeneralTest q E → OpenTest q E) : OpenTest π D := by
  obtain ⟨V,j,hv,hj,hj'⟩ := NR.Null.compactify U
  obtain ⟨Y,i,q,hy,hi,hq,he⟩ := compactifyOver X V (π ≫ j) hx
    (by rw [Category.assoc,hj',hπ.2])
  have hp : IsHProjective Y.toSpec := by
    rw [← hq.2]
    exact IsProjectiveMorphism.comp hq.1 hv
  obtain ⟨W,a,r,hr,E,hw,ha,hE,rfl⟩ := extendReal hy hp i hx hd
  have eq : r ≫ a.f ≫ q = π ≫ j := by rw [← Category.assoc,ha,he]
  have hf : ProjectiveOver (a.f ≫ q) :=
    ⟨IsProjectiveMorphism.comp a.projective.1 hq.1,by rw [Category.assoc,hq.2,a.projective.2]⟩
  apply transferOpen hπ r j hj' _ hf eq hx hw hE
  exact fromNormal hf (onto hs r j _ hf eq) hw hv E (transferTest hπ r j hj' _ hf eq hx hw hE hg)
    fun Z g ht hgs hz hz' => hproj W Z g ht hgs hw hz hz' E hE

end BCHM.NV.Complete
end
