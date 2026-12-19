module
public import BCHM.GraphsSpread
import BCHM.Session3.SpreadGeometry
import BCHM.Session3.NegativeOpen
import BCHM.Session3.ExtraBase
import BCHM.Session3.Frames
import BCHM.Session3.FlipOpen
import BCHM.Session3.OpenModel
import BCHM.Numerical
import BCHM.Session1.Linear
import BCHM.Session2.ResolutionProduct
import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceZero
import BCHM.Session2.ResolutionStalk

/-! Shrinking over a smooth base by excluding affine failures. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X W U : Variety k}
variable [alg : IsAlgClosed k] {p : ℕ} [ch : CharP k p]

omit alg in
theorem flip_on_top (a : Modification X W) (hfac : QFactorial X)
    (K B : Divisor X) (h : FlipExists a K B) : FlipOn a K B ⊤ := by
  have he (D : Divisor X) : ProperRestriction (𝟙 X.S) D D := by
    refine (Session3.Open.proper _).mpr ⟨realCartierOfFactorial hfac D,fun P => ?_⟩
    exact congrArg D (Subtype.ext rfl)
  refine ⟨X,W,𝟙 _,𝟙 _,a,K,B,inferInstance,inferInstance,
    Category.id_comp _,Category.id_comp _,by simp,?_,?_,he K,he B,h⟩
  · exact Set.range_eq_univ.mpr Function.surjective_id
  · exact Set.range_eq_univ.mpr Function.surjective_id

include alg in
/-- Restricting at a point of failure preserves the dimension, rank and
negative floor hypotheses. Thus the affine case excludes every failure. -/
theorem no_failure_of_affine
    (ha : ∀ {Y T : Variety k}, InRange p Y → ∀ (b : Modification Y T),
      IsAffine T.S → ∀ (L G : Divisor Y) (P : Prime Y), NegativeFloor b L P G →
        FlipExists b L (P.divisor+G))
    (hd : InRange p X) (a : Modification X W) (S : Prime X) (K B : Divisor X)
    (h : NegativeFloor a K S B) (x : W.S) : ¬ FailsAt a K (S.divisor+B) x := by
  intro hx
  obtain ⟨V,hv,hxV,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  let t : V.toScheme := ⟨x,hxV⟩
  obtain ⟨hpre,c,L,G,P,hc,hfail⟩ := Session3.Open.restrict_failure a K S B h V t hx
  let X' := Session3.Open.openPart X _ hpre
  have hd' : InRange p X' :=
    ⟨hd.1,(Session3.ExtraBase.dimension X _ hpre).trans_lt hd.2⟩
  exact hfail ⊤ trivial (flip_on_top c hc.1 L (P.divisor+G) (ha hd' c hv L G P hc))

include alg in
theorem shrinking_of_affine
    (ha : ∀ {Y T : Variety k}, InRange p Y → ∀ (b : Modification Y T),
      IsAffine T.S → ∀ (L G : Divisor Y) (P : Prime Y), NegativeFloor b L P G →
        FlipExists b L (P.divisor+G))
    (hd : InRange p X) (a : Modification X W) (S : Prime X) (K B : Divisor X)
    (h : NegativeFloor a K S B) (f : W.S ⟶ U.S) (hf : f ≫ U.toSpec = W.toSpec)
    (hdom : DenseRange f) :
    ∃ V : U.S.Opens, (V : Set U.S).Nonempty ∧ FlipOn a K (S.divisor+B) (f ⁻¹ᵁ V) := by
  apply glueOverOpen a S K B h f hf hdom
  exact Set.eq_empty_of_forall_notMem fun x hx => no_failure_of_affine ha hd a S K B h x hx.2

variable {Y T : Variety k}

omit alg in
private theorem iso_modification (i : Y.S ⟶ X.S) [IsIso i] (hi : i ≫ X.toSpec = Y.toSpec) :
    ∃ a : Modification Y X, a.f = i := by
  apply Resolution.modification_of_birational
  · refine ⟨⟨0,i ≫ (projectiveSpaceOver.zeroIsoBase _).inv,inferInstance,?_⟩,hi⟩
    rw [Category.assoc,projectiveSpaceOver.zeroIsoBase_inv_comp_over,Category.comp_id]
  · rw [isBirational_iff,genericPoints_eq_singleton,genericPoints_eq_singleton,Set.bijOn_singleton]
    refine ⟨IsGenericPoint.eq ?_ (genericPoint_spec _),fun _ _ => inferInstance⟩
    have hs : Function.Surjective i := i.homeomorph.surjective
    simpa only [Set.image_univ,hs.range_eq,closure_univ] using
      (genericPoint_spec Y.S).image i.continuous

omit alg in
private theorem transport_ample (r : Y.S ⟶ T.S) (j : T.S ⟶ W.S) [IsIso j]
    (D : Divisor Y) (h : Ample r D) : Ample (r ≫ j) D := by
  obtain ⟨n,c,A,ha,e⟩ := h
  refine ⟨n,c,A,fun l => ⟨(ha l).1,(ha l).2.1,fun V y hy => ?_⟩,e⟩
  exact (ha l).2.2 ⟨_, V.property.preimage j⟩ y hy

omit alg in
private theorem transport_flip (hw : IsNormal W.S) (a : Modification X W) (b : Modification Y T)
    (i : Y.S ⟶ X.S) (j : T.S ⟶ W.S) [IsIso i] [IsIso j]
    (hi : i ≫ X.toSpec = Y.toSpec) (hj : j ≫ W.toSpec = T.toSpec)
    (he : i ≫ a.f = b.f ≫ j)
    {K B : Divisor X} {L G : Divisor Y}
    (hK : ProperRestriction i K L) (hB : ProperRestriction i B G)
    (h : FlipExists b L G) : FlipExists a K B := by
  obtain ⟨u,hu⟩ := iso_modification i hi
  obtain ⟨v,hv⟩ := iso_modification j hj
  obtain ⟨φ,c,D,hc,hs,hcon,hfac,htr,ha⟩ := h
  let c' := Resolution.compose v c
  let ψ : BirationalContraction a.f := {
    Y := φ.Y
    normal := φ.normal
    ρ := c'.f
    projective := c'.projective
    W := φ.W
    normalW := φ.normalW
    a := Resolution.compose u φ.a
    b := φ.b
    overBase := by
      change (φ.a.f ≫ u.f) ≫ a.f = φ.b.f ≫ c.f ≫ v.f
      rw [hu,hv,Category.assoc,he,← Category.assoc,φ.overBase,Category.assoc,hc]
    noExtraction := by
      intro E hE
      change Order.coheight (u.f (φ.a.f E.val)) = 1
      rw [hu,coheight_eq_of_isOpenImmersion i]
      exact φ.noExtraction E hE }
  refine ⟨ψ,c',D,rfl,?_,⟨c'.projective,hw,?_,?_⟩,hfac,?_,?_⟩
  · intro E
    change Order.coheight (v.f (c.f E.val)) = 1
    rw [hv,coheight_eq_of_isOpenImmersion j,hs]
  · change Function.Surjective (v.f ∘ c.f)
    rw [hv]
    exact j.homeomorph.surjective.comp hcon.2.2.1
  · intro V
    change IsIso ((c.f ≫ v.f).app V)
    rw [hv,Scheme.Hom.comp_app]
    have h₁ : IsIso (j.app V) := inferInstance
    have h₂ : IsIso (c.f.app (j ⁻¹ᵁ V)) := hcon.2.2.2 _
    exact (asIso (j.app V) ≪≫ asIso (c.f.app (j ⁻¹ᵁ V))).isIso_hom
  · intro E P Q hE hQ
    change u.f (φ.a.f E.val) = P.val at hE
    rw [hu] at hE
    let P' : Prime Y := ⟨φ.a.f E.val,by rw [← coheight_eq_of_isOpenImmersion i,hE,P.property]⟩
    have hp : Session3.Open.prime i P' = P := Subtype.ext hE
    change D Q = _
    rw [htr E P' Q rfl hQ,Finsupp.add_apply,Finsupp.add_apply,
      ((Session3.Open.proper i).mp hK).2,((Session3.Open.proper i).mp hB).2,hp]
  · change Ample (c.f ≫ v.f) D
    rw [hv]
    exact transport_ample c.f j D ha

omit alg in
theorem point_flip_of_shrinking (a : Modification X W) (hw : IsNormal W.S)
    (K B : Divisor X) (f : W.S ⟶ U.S) [IsIso U.toSpec]
    (h : ∃ V : U.S.Opens, (V : Set U.S).Nonempty ∧ FlipOn a K B (f ⁻¹ᵁ V)) :
    FlipExists a K B := by
  obtain ⟨V,⟨x,hx⟩,Y,T,i,j,b,L,G,hi,hj,hi',hj',he,hr,hr',hK,hB,h⟩ := h
  have ht : (V : Set U.S) = Set.univ := by
    exact Set.eq_univ_of_forall fun y =>
      U.toSpec.homeomorph.injective (Subsingleton.elim (U.toSpec x) (U.toSpec y)) ▸ hx
  have ht' : (↑(f ⁻¹ᵁ V) : Set W.S) = Set.univ := by
    change f ⁻¹' (V : Set U.S) = _
    rw [ht,Set.preimage_univ]
  have : IsIso i := isIso_of_isOpenImmersion_of_opensRange_eq_top i
    (TopologicalSpace.Opens.ext (hr.trans (by rw [ht',Set.preimage_univ];rfl)))
  have : IsIso j := isIso_of_isOpenImmersion_of_opensRange_eq_top j
    (TopologicalSpace.Opens.ext (hr'.trans ht'))
  exact transport_flip hw a b i j hi' hj' he hK hB h

omit alg in
theorem shrinking_of_flip (a : Modification X W) (hfac : QFactorial X)
    (K B : Divisor X) (h : FlipExists a K B) (f : W.S ⟶ U.S) :
    ∃ V : U.S.Opens, (V : Set U.S).Nonempty ∧ FlipOn a K B (f ⁻¹ᵁ V) := by
  exact ⟨⊤,Set.univ_nonempty,flip_on_top a hfac K B h⟩

include alg in
private theorem identity_ample (hx : IsNormal X.S) {D : Divisor X} (hd : RCartier D) :
    Ample (Modification.identity X).f D := by
  let a := Modification.identity X
  have hA : AmpleCartier a.f 0 := by
    refine ⟨fun _ => ⟨⊤,1,trivial,one_ne_zero,fun _ _ => by simp [ord]⟩,fun V x hx => ?_⟩
    refine ⟨1,1,V.val,one_pos,Or.inr (fun _ _ => by simp [ord]),hx,V.property,fun y =>
      ⟨fun h => ⟨h,one_ne_zero,⊤,trivial,fun _ _ => by simp [ord]⟩,fun h => h.1⟩⟩
  have h := Session1.ampleOfCartier hA
  apply (ampleConeCriterion _ a.projective hx _ hd).mpr
  intro α hα hne
  have he (C : Curve X) (hv : C.Vertical a.f) : degree C D = degree C 0 := by
    obtain ⟨x,y,hxy⟩ := C.nonconstant
    exact (hxy (hv x y)).elim
  rw [Session1.cone_eq hd (Session1.ampleReal h) he hα]
  exact (ampleConeCriterion _ a.projective hx _ (Session1.ampleReal h)).mp h α hα hne

include alg in
private theorem identity_flip (hx : IsNormal X.S) (hf : QFactorial X) (K B : Divisor X) :
    FlipExists (Modification.identity X) K B := by
  let b := Modification.identity X
  let φ : BirationalContraction b.f :=
    { Y := X, normal := hx, ρ := b.f, projective := b.projective, W := X, normalW := hx
      a := b, b := b, overBase := rfl, noExtraction := fun _ h => h }
  refine ⟨φ,b,K+B,rfl,fun P => P.property,
    ⟨b.projective,hx,fun y => ⟨y,rfl⟩,fun V => ?_⟩,hf,?_,
    identity_ample hx (realCartierOfFactorial hf _)⟩
  · change IsIso (Scheme.Hom.app (𝟙 X.S) V)
    infer_instance
  · intro E P Q hp hq
    exact congrArg (K+B) (Subtype.ext (hq.symm.trans hp))

open Session3.Open

include alg in
theorem flip_on_iso (a : Modification X W) (hx : IsNormal X.S) (hf : QFactorial X)
    (K B : Divisor X) (V : W.S.Opens) (hv : (V : Set W.S).Nonempty)
    (hi : IsIso (a.f ∣_ V)) : FlipOn a K B V := by
  obtain ⟨w,hw⟩ := hv
  obtain ⟨x,rfl⟩ := Resolution.surjective a w
  let U := a.f ⁻¹ᵁ V
  let Y := Session3.Open.openPart X U ⟨x,hw⟩
  let i : Y.S ⟶ X.S := U.ι
  let j := i ≫ a.f
  have he : j = (a.f ∣_ V) ≫ V.ι := (morphismRestrict_ι _ _).symm
  have : IsOpenImmersion i := by change IsOpenImmersion U.ι; infer_instance
  have : IsOpenImmersion j := by rw [he]; infer_instance
  let L := Session3.Open.divisor i K
  let G := Session3.Open.divisor i B
  refine ⟨Y,Y,i,j,Modification.identity Y,L,G,inferInstance,inferInstance,rfl,
    by rw [show j = i ≫ a.f from rfl,Category.assoc,a.projective.2],
    (Category.id_comp _).symm,?_,?_,?_,?_,
    identity_flip (normalOpenPart X hx U) (Session3.Open.factorial i hf) _ _⟩
  · exact U.range_ι
  · apply Set.Subset.antisymm
    · rintro _ ⟨z,rfl⟩
      exact z.property
    · intro w hw
      obtain ⟨x,rfl⟩ := Resolution.surjective a w
      exact ⟨⟨x,hw⟩,rfl⟩
  · exact (Session3.Open.proper i).mpr ⟨realCartierOfFactorial hf _,fun _ => rfl⟩
  · exact (Session3.Open.proper i).mpr ⟨realCartierOfFactorial hf _,fun _ => rfl⟩

include alg in
theorem small_prime_floor_flip (a : Modification X W) (S : Prime X) (K B : Divisor X)
    (h : NegativeFloor a K S B) (f : W.S ⟶ U.S) (hf : f ≫ U.toSpec = W.toSpec)
    (hdom : DenseRange f) (hd : topologicalKrullDim X.S ≤ topologicalKrullDim U.S + 2) :
    (∃ V : U.S.Opens, (V : Set U.S).Nonempty ∧ FlipOn a K (S.divisor+B) (f ⁻¹ᵁ V)) ∧
    (IsIso U.toSpec → FlipExists a K (S.divisor+B)) := by
  have hx := h.2.1.1.2.1.1
  have hc := h.2.2.2.2.2.2.1
  obtain ⟨V,hv,hi⟩ := smallDimension a hx h.2.2.2.2.2.1 hc f hf hdom hd
  have hr := flip_on_iso a hx h.1 K (S.divisor+B) (f ⁻¹ᵁ V)
    (hdom.exists_mem_open V.isOpen hv) hi
  exact ⟨⟨V,hv,hr⟩,fun _ => point_flip_of_shrinking a hc.2.1 K _ f ⟨V,hv,hr⟩⟩

end BCHM.Graphs
end
