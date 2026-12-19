module

public import BCHM.Session1.BBBaseGrowth
public import BCHM.Session1.BBPointModel
public import BCHM.Session1.BBProdAll
public import BCHM.Session1.BBProduct
public import BCHM.Session1.BBRestriction
public import BCHM.Session1.FrameRelations
public import BCHM.Session1.RealDegree
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
public import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-! A smooth embedded curve meets the exceptional divisor of a point blowup
with degree one precisely when the centre belonged to that curve. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BB.Centres
open Session1 Line
variable {k : Type u} [Field k] {X Y : Variety k} {a : Modification Y X}
    {E : Divisor Y} {x : X.S}

theorem generic_avoids (C : Curve X) (hc : IsClosed ({x} : Set X.S)) :
    C.f (genericPoint C.T.S) ≠ x := by
  intro h
  have he (z) : C.f z = x := ((genericPoint_specializes z).map C.f.continuous).mem_closed hc (Set.mem_singleton_iff.mpr h)
  obtain ⟨p,q,hpq⟩ := C.nonconstant
  exact hpq ((he p).trans (he q).symm)

theorem trivial_away (hf : PointFrames a x E) (hc : IsClosed ({x} : Set X.S))
    {y : Y.S} (hy : a.f y ≠ x) : LocalEquation E y 1 := by
  let U : X.S.Opens := ⟨{x}ᶜ,hc.isOpen_compl⟩
  refine ⟨a.f ⁻¹ᵁ U,hy,one_ne_zero,fun P hp => ?_⟩
  obtain ⟨b,_,⟨V,hv,_,hh⟩,_,hu⟩ := hf P.val
  rw [hh P hv,ord,Scheme.ord_algebraMap_eq_zero_of_isUnit (hu hp),ord,Scheme.ord_one]
  rfl

theorem point_order (hf : PointFrames a x E) (C : Curve Y)
    (hi : IsClosedImmersion (C.f ≫ a.f)) (P : Prime C.T) :
    ∃ u v, LocalEquation E (C.f P.val) u ∧ RestrictsFunction C.f u v ∧
      v ≠ 0 ∧ (ord P v : ℝ) = if a.f (C.f P.val) = x then 1 else 0 := by
  have := primeStalkDVR C.normal P
  obtain ⟨b,_,hb,h,h'⟩ := hf (C.f P.val)
  let t := C.f.stalkMap P.val b
  have hn : t ≠ 0 ∧ (ord P (algebraMap _ C.T.S.functionField t) : ℝ) =
      if a.f (C.f P.val) = x then 1 else 0 := by
    split
    · rename_i he
      have hs := IsLocalRing.map_maximalIdeal_of_surjective
        ((C.f ≫ a.f).stalkMap P.val).hom ((C.f ≫ a.f).stalkMap_surjective P.val)
      erw [Scheme.Hom.stalkMap_comp,CommRingCat.hom_comp,← Ideal.map_map,h he,
        Ideal.map_span,Set.image_singleton] at hs
      have ht := (IsDiscreteValuationRing.irreducible_iff_uniformizer t).mpr hs.symm
      exact ⟨ht.ne_zero,by rw [ord,Scheme.ord_algebraMap_irreducible ht,Int.cast_one]⟩
    · rename_i he
      have ht : IsUnit t := (h' he).map (C.f.stalkMap P.val).hom
      exact ⟨ht.ne_zero,by rw [ord,Scheme.ord_algebraMap_eq_zero_of_isUnit ht,Int.cast_zero]⟩
  exact ⟨_,_,hb,restrict_germ _ _ b,(map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hn.1,hn.2⟩

theorem point_degree [IsAlgClosed k] (hy : IsNormal Y.S) (hE : Cartier E)
    (hf : PointFrames a x E) (hc : IsClosed ({x} : Set X.S)) (C : Curve Y)
    (hi : IsClosedImmersion (C.f ≫ a.f)) :
    degree C E = if x ∈ Set.range (C.f ≫ a.f) then 1 else 0 := by
  let B : Curve X := ⟨C.T,C.normal,C.dim,C.proper,C.f ≫ a.f,
    by rw [Category.assoc,a.projective.2,C.overK],by
      obtain ⟨u,v,h⟩ := Dimension.CurveTheory.nonconstantIdentity C.dim
      exact ⟨u,v,fun e => h ((C.f ≫ a.f).isClosedEmbedding.injective e)⟩⟩
  have hg := generic_avoids B hc
  have he : ∃ D : Divisor C.T, Cartier D ∧
      total C.T D = (if x ∈ Set.range (C.f ≫ a.f) then 1 else 0) ∧
      ∀ P : Prime C.T, D P = if a.f (C.f P.val) = x then 1 else 0 := by
    split
    · rename_i hm
      obtain ⟨y,hy⟩ := hm
      let Q : Prime C.T := ⟨y,Products.primeOfNe C.dim y (by rintro rfl;exact hg hy)⟩
      refine ⟨Q.divisor,Dimension.CurveTheory.primeCartier C.dim C.normal Q,
        Dimension.CurveTheory.primeTotal Q,fun P => ?_⟩
      have h : a.f (C.f P.val) = x ↔ Q = P := by
        rw [← hy]
        exact ⟨fun t => Subtype.ext ((C.f ≫ a.f).isClosedEmbedding.injective t).symm,
          fun t => congrArg (C.f ≫ a.f) (congrArg Subtype.val t).symm⟩
      simp [Prime.divisor,h,Finsupp.single_apply]
    · rename_i hm
      refine ⟨0,(restrict_zero (𝟙 C.T.S)).1,map_zero _,fun P => ?_⟩
      rw [if_neg (show a.f (C.f P.val) ≠ x from fun e => hm ⟨_,e⟩),Finsupp.zero_apply]
  obtain ⟨D,hD,hdeg,hord⟩ := he
  have hr : RestrictsCartier C.f E D := by
    refine ⟨hE,hD,1,1,trivial_away hf hc hg,one_ne_zero,fun P => ?_⟩
    obtain ⟨u,v,hu,hv,hv',he⟩ := point_order hf C hi P
    exact ⟨u,v,hu,by rwa [div_one],hv',by rw [one_mul,he,hord]⟩
  rw [← hdeg]
  exact (degreeRestriction C E (realCartier hE) hy).2 D
    ⟨1,fun _ => 1,fun _ => E,fun _ => D,fun _ => hr,by simp,by simp⟩
end BCHM.BB.Centres
end

/-! Embedded curves lift as embedded curves, and degrees of divisors pulled
from below are unchanged on these lifts. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BB.Centres
open Session1 Line
variable {k : Type u} [Field k] {X Y : Variety k} {a : Modification Y X}
    {E : Divisor Y} {x : X.S}

structure Strict (a : Modification Y X) (C : Curve X) where
  f : C.T.S ⟶ Y.S
  immersion : IsClosedImmersion f
  comp : f ≫ a.f = C.f

variable {C : Curve X}
def Strict.curve (h : Strict a C) : Curve Y where
  T := C.T
  normal := C.normal
  dim := C.dim
  proper := C.proper
  f := h.f
  overK := by rw [← a.projective.2,← Category.assoc,h.comp,C.overK]
  nonconstant := by
    obtain ⟨u,v,huv⟩ := C.nonconstant
    refine ⟨u,v,fun e => huv ?_⟩
    rw [← h.comp,Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,e]

theorem Strict.old [IsAlgClosed k] (h : Strict a C) (hx : IsNormal X.S)
    (hy : IsNormal Y.S) {D : Divisor X} (hr : RestrictsCartier a.f D E) :
    degree h.curve E = degree C D := by
  obtain ⟨F,hF⟩ := restrictCartier_exists hx C.f hr.1
  rw [(degreeRestriction C D (realCartier hr.1) hx).2 F
    ⟨1,fun _ => 1,fun _ => D,fun _ => F,fun _ => hF,by simp,by simp⟩]
  have ht : RestrictsCartier h.f E F := restrictCartierThrough hx hr (by rwa [h.comp])
  exact (degreeRestriction h.curve E (realCartier hr.2.1) hy).2 F
    ⟨1,fun _ => 1,fun _ => E,fun _ => F,fun _ => ht,by simp,by simp;exact (one_smul ℝ F).symm⟩

theorem Strict.hit [IsAlgClosed k] (h : Strict a C) (hi : IsClosedImmersion C.f)
    (hy : IsNormal Y.S) (hE : Cartier E) (hf : PointFrames a x E)
    (hc : IsClosed ({x} : Set X.S)) :
    degree h.curve E = if x ∈ Set.range C.f then 1 else 0 := by
  have he : h.curve.f ≫ a.f = C.f := h.comp
  have hm : IsClosedImmersion (h.curve.f ≫ a.f) := he.symm ▸ hi
  rw [point_degree hy hE hf hc h.curve hm,he]
  rfl

theorem strictLift (C : Curve X) (hi : IsClosedImmersion C.f) (hp : IsHProjective Y.toSpec)
    (V : X.S.Opens) (hV : C.f (genericPoint C.T.S) ∈ V) (hv : IsIso (a.f ∣_ V)) :
    Nonempty (Strict a C) := by
  have := isProper_of_isProjectiveMorphism _ a.projective.1
  let η := genericPoint C.T.S
  let b := C.T.S.fromSpecStalk η
  have hb : IsDominant b := by
    refine ⟨?_⟩
    have h : η ∈ Set.range b := ⟨_,Scheme.fromSpecStalk_closedPoint⟩
    exact fun y => closure_mono (Set.singleton_subset_iff.mpr h)
      (specializes_iff_mem_closure.mp (genericPoint_specializes y))
  have hr : Set.range (b ≫ C.f) ⊆ Set.range V.ι := by
    rintro _ ⟨z,rfl⟩
    have hz : b z = η := by
      exact (congrArg b (show z = IsLocalRing.closedPoint _ from
        @Subsingleton.elim (Spec (.of C.T.F)) _ _ _)).trans Scheme.fromSpecStalk_closedPoint
    rw [Scheme.Hom.comp_apply,hz]
    exact ⟨⟨_,hV⟩,rfl⟩
  let j := IsOpenImmersion.lift V.ι (b ≫ C.f) hr
  let u := j ≫ inv (a.f ∣_ V) ≫ (a.f ⁻¹ᵁ V).ι
  have hu : u ≫ a.f = b ≫ C.f := by
    unfold u j
    rw [Category.assoc,Category.assoc,← morphismRestrict_ι,IsIso.inv_hom_id_assoc,
      IsOpenImmersion.lift_fac]
  obtain ⟨g,hg,_⟩ := extendCurve (pointProjective hp) C.normal C.dim C.proper
    (𝟙 _) (Category.id_comp _) u (by
      change u ≫ Y.toSpec = b ≫ C.T.toSpec ≫ 𝟙 _
      rw [← a.projective.2,← Category.assoc,hu,Category.assoc,C.overK,Category.comp_id])
  have := separated X
  have he : g ≫ a.f = C.f := by
    apply ext_of_isDominant b
    rw [← Category.assoc]
    exact (congrArg (· ≫ a.f) hg).trans hu
  have : IsClosedImmersion (g ≫ a.f) := he.symm ▸ hi
  exact ⟨g,IsClosedImmersion.of_comp g a.f,he⟩
end BCHM.BB.Centres
end
