module

public import BCHM.Session4.InductionBound
public import BCHM.Session5.OpenEffective
public import BCHM.Session5.SteinBase
public import BCHM.Session5.DropBound
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.Properties.Dimension
import StacksFrontier.AlgebraicGeometry.Variety.FibreDimension
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NonemptyOpen
import Mathlib.Tactic.Abel

/-! Numerical triviality descends through a generically finite target,
and numerical effectivity on an open base can be used on that open. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {X W U V : Variety k}
variable {π : X.S ⟶ U.S} {g : W.S ⟶ V.S} {ρ : V.S ⟶ U.S}

set_option backward.isDefEq.respectTransparency.types false in
theorem finiteNull (hp : ProjectiveOver ρ) (hs : Function.Surjective ρ)
    (hd : topologicalKrullDim V.S ≤ topologicalKrullDim U.S)
    {D : Divisor W} (h : TrivialOnOpen g D) : TrivialOnOpen (g ≫ ρ) D := by
  have := NR.varietyFiniteType V
  have := NR.varietyFiniteType U
  have := isProper_of_isProjectiveMorphism ρ hp.1
  have hdim : ((topologicalKrullDim V.S).unbotD 0).toNat ≤
      ((topologicalKrullDim U.S).unbotD 0).toNat := by
    rw [dimensionNat V,dimensionNat U] at hd
    exact ENat.natCast_le_natCast.mp (WithBot.coe_le_coe.mp hd)
  obtain ⟨ho,hden⟩ := isOpen_and_dense_setOf_topologicalKrullDimAt_fiber_eq k
    V.toSpec U.toSpec ρ hp.2 0 (by rw [dimImage ρ hs,Nat.sub_eq_zero_of_le hdim])
  let O : V.S.Opens := ⟨_,ho⟩
  have hiso (v : V.S) (hv : v ∈ O) :
      IsOpen ({⟨v,rfl⟩} : Set (ρ ⁻¹' {ρ v})) ∧
      IsClosed ({⟨v,rfl⟩} : Set (ρ ⁻¹' {ρ v})) := by
    have : LocallyOfFiniteType (ρ.fiberToSpecResidueField (ρ v)) :=
      MorphismProperty.pullback_snd _ _ inferInstance
    have : IsLocallyNoetherian (ρ.fiber (ρ v)) :=
      LocallyOfFiniteType.isLocallyNoetherian (ρ.fiberToSpecResidueField (ρ v))
    have he : topologicalKrullDimAt (ρ.fiber (ρ v)) (ρ.asFiber v) = 0 := by
      simpa only [Nat.cast_zero] using (show topologicalKrullDimAt (ρ.fiber (ρ v))
        (ρ.asFiber v) = ((0 : ℕ) : WithBot ℕ∞) from hv)
    have hi : IsOpen ({ρ.asFiber v} : Set (ρ.fiber (ρ v))) :=
      (topologicalKrullDimAt_eq_zero_iff_isIsolatedPoint _ _).mp he
    have := LocallyOfFiniteType.jacobsonSpace (ρ.fiberToSpecResidueField (ρ v))
    obtain ⟨x,hx,hc⟩ := nonempty_inter_closedPoints (Set.singleton_nonempty _) hi.isLocallyClosed
    rw [Set.mem_singleton_iff] at hx
    subst x
    rw [← (ρ.fiberHomeo _).symm.isOpen_image,← (ρ.fiberHomeo _).symm.isClosed_image,
      Set.image_singleton]
    exact ⟨hi,hc⟩
  obtain ⟨A,hA,ht⟩ := h
  obtain ⟨x,hx⟩ := Set.ne_empty_iff_nonempty.mp
    (show (A : Set V.S) ≠ ∅ from fun he => hA (Opens.ext he))
  let η := genericPoint V.S
  have hη : η ∈ A ⊓ O := by
    obtain ⟨v,hv⟩ := hden.nonempty
    exact ⟨(genericPoint_specializes x).mem_open A.isOpen hx,
      (genericPoint_specializes v).mem_open O.isOpen hv⟩
  let B : U.S.Opens := ⟨_,(ρ.isClosedMap _ (A ⊓ O).isOpen.isClosed_compl).isOpen_compl⟩
  have hb : ρ η ∈ B := by
    rintro ⟨y,hy,he⟩
    have hy' : (⟨η,rfl⟩ : ρ ⁻¹' {ρ η}) ⤳ ⟨y,he⟩ :=
      Topology.IsInducing.subtypeVal.specializes_iff.mp (genericPoint_specializes y)
    have hh : y = η := congrArg Subtype.val
      (hy'.mem_closed (hiso η hη.2).2 (Set.mem_singleton _))
    exact hy (hh.symm ▸ hη)
  refine ⟨B,fun e => by rw [e] at hb; exact hb,?_⟩
  intro C hv hC
  have hm (t) : g (C.f t) ∈ A ⊓ O := by
    have h : (g ≫ ρ) (C.f t) ∈ B := (hv _ _).symm ▸ hC
    exact by_contra fun hn => h ⟨_,hn,rfl⟩
  have hg (t) : g (C.f (genericPoint C.T.S)) = g (C.f t) := by
    let r (x : C.T.S) : ρ ⁻¹' {ρ (g (C.f t))} := ⟨g (C.f x),hv x t⟩
    have hr : Continuous r := (g.continuous.comp C.f.continuous).subtype_mk _
    exact congrArg Subtype.val (((genericPoint_specializes t).map hr).mem_open
      (hiso _ (hm t).2).1 (Set.mem_singleton _))
  exact ht C (fun x y => (hg x).symm.trans (hg y)) (hm _).1

variable [IsAlgClosed k]
open Session1

theorem zeroOnOfDegree (hx : IsNormal X.S) (C : Curve X)
    {D : Divisor X} (hd : RCartier D) (hz : degree C D = 0) : ZeroOn D C := by
  obtain ⟨G,hG⟩ := (degreeRestriction C D hd hx).1
  refine ⟨G,hG,?_⟩
  rw [degree_value hx C hG,total_eq] at hz
  simpa [fieldDegreeOne C] using hz



set_option maxHeartbeats 1200000 in
theorem openAdjoint {p : ℕ} [CharP k p] [InductionBound.{u} p] (hp : p.Prime) (hr : InScope p X)
    (hπ : ProjectiveOver π) (hs : Function.Surjective π)
    {K B E : Divisor X} (hk : KltPair K B) (hbig : Big π B) (hsnc : ∀ x, SNCAt B x)
    (he : 0 ≤ E) (ht : TrivialOnOpen π (K+B-E)) : EffectiveOver π (K+B) := by
  obtain ⟨O,ho,h⟩ := ht
  have hu := Set.ne_empty_iff_nonempty.mp
    (show (O : Set U.S) ≠ ∅ from fun e => ho (Opens.ext e))
  have hw : ((π ⁻¹ᵁ O) : Set X.S).Nonempty := by
    obtain ⟨u,hu⟩ := hu
    obtain ⟨x,rfl⟩ := hs u
    exact ⟨x,hu⟩
  let W := NR.openPart X _ hw
  let V := NR.openPart U _ hu
  let i : W.S ⟶ X.S := (π ⁻¹ᵁ O).ι
  let j : V.S ⟶ U.S := O.ι
  let f : W.S ⟶ V.S := π ∣_ O
  have : IsOpenImmersion i := inferInstanceAs (IsOpenImmersion (π ⁻¹ᵁ O).ι)
  have : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion O.ι)
  have hc : i ≫ π = f ≫ j := (morphismRestrict_ι π O).symm
  have hsub : π ⁻¹' Set.range j ⊆ Set.range i := by
    rintro x ⟨y,hy⟩
    exact ⟨⟨x,show π x ∈ O from hy ▸ y.property⟩,rfl⟩
  have hW : IsNormal W.S := NR.normalOpenPart X hk.1.1 _
  have hr' : Regular W := fun x => (openSNC i x (hsnc _)).1
  have hdim : InScope p W := by
    have := NR.varietyFiniteType X
    have heq : topologicalKrullDim X.S = topologicalKrullDim W.S :=
      topologicalKrullDim_eq_of_isOpen k _ X.toSpec _ (π ⁻¹ᵁ O).isOpen hw
    exact ⟨hr.1,heq ▸ hr.2⟩
  have hf : ProjectiveOver f :=
    ⟨IsHProjective.comp_isClosedImmersion (pullbackRestrictIsoRestrict π O).inv
      (IsProjectiveMorphism.baseChange hπ.1 O.ι),by
      change (π ∣_ O) ≫ O.ι ≫ U.toSpec = (π ⁻¹ᵁ O).ι ≫ X.toSpec
      rw [morphismRestrict_ι_assoc,hπ.2]⟩
  have hd : RCartier (K+B-E) :=
    Dilution.realCartierOnRegular hk.1.1 (fun x => (hsnc x).1) _
  refine openEffective i j hc hsub hs hk.1.1 ?_
  have hsum : openDiv i (K+B) = openDiv i K + openDiv i B := by ext; rfl
  rw [hsum]
  refine adjointEffective hp hdim hf (hr'.factorial hW) _ _ (openKlt i rfl hW hk hsnc)
    (bigOpen i j hc hsub hbig)
    ⟨openDiv i E,fun P => he _,Dilution.realCartierOnRegular hW hr' _,
      Dilution.realCartierOnRegular hW hr' _,fun C hv => ?_⟩
  have hV : (Curve.onAmbient i rfl C).Vertical π := by
    intro x y
    change (i ≫ π) (C.f x) = (i ≫ π) (C.f y)
    rw [hc]
    exact congrArg j (hv x y)
  have hzero := zeroOnDegree hk.1.1 _ (h _ hV (C.f (genericPoint C.T.S)).property)
  rw [show openDiv i K + openDiv i B - openDiv i E = openDiv i (K+B-E) by ext; rfl,
    openDegree i rfl hk.1.1 hW hd]
  exact hzero

end BCHM.NV
end
