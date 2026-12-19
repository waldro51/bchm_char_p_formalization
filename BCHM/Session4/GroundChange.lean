module

public import BCHM.Session5.FieldLift
public import BCHM.Session1.BBGround
public import BCHM.Session4.FibreDimensions
import Mathlib.RingTheory.DiscreteValuationRing.TFAE

/-! Scalar extension for normal, possibly nonproper, varieties. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing
open scoped Classical TensorProduct
universe u
namespace BCHM.Session4.Ground
open NV.ScalarExtension
variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {X : Variety k} {Y : Variety Ω}
attribute [local instance] Variety.scalars

/-- The parameter argument of ScalarExtension.unramified uses regularity only
at the two height-one stalks. Both are DVRs by normality. -/
theorem normalUnramified [PerfectField k] [PerfectField Ω] (hx : IsNormal X.S)
    (hy : IsNormal Y.S) {f : Y.S ⟶ X.S} {τ : X.F →+* Y.F}
    (h : IsPullback f Y.toSpec X.toSpec (Spec.map (CommRingCat.ofHom (algebraMap k Ω))))
    (hτ : Y.S.fromSpecStalk (genericPoint Y.S) ≫ f =
      Spec.map (CommRingCat.ofHom τ) ≫ X.S.fromSpecStalk (genericPoint X.S))
    (hc : ∀ x, τ (algebraMap k X.F x) = algebraMap Ω Y.F (algebraMap k Ω x))
    (hd : topologicalKrullDim Y.S = topologicalKrullDim X.S) :
    UnramifiedPrime f := by
  intro Q hq t ht
  have := primeStalkDVR hy Q
  have : IsDiscreteValuationRing (X.S.presheaf.stalk (f Q.val)) := primeStalkDVR hx ⟨_,hq⟩
  let u : Fin 1 → X.S.presheaf.stalk (f Q.val) := fun _ => t
  have hu : Ideal.span (Set.range u) = maximalIdeal _ := by
    rw [show Set.range u = {t} by simp [u]]
    exact ((IsDiscreteValuationRing.irreducible_iff_uniformizer t).mp ht).symm
  have hr : ringKrullDim (X.S.presheaf.stalk (f Q.val)) = ((1:ℕ) : WithBot ℕ∞) := by
    simpa using IsDiscreteValuationRing.ringKrullDim_eq_one (X.S.presheaf.stalk (f Q.val))
  obtain ⟨n,hn⟩ := dimensionNatural X
  obtain ⟨w,j,hj,hw⟩ := X.parameters (f Q.val) hn u hr hu
  let := Y.stalkScalars Q.val
  have hm (i) : f.stalkMap Q.val (u i) ∈ maximalIdeal (Y.S.presheaf.stalk Q.val) := by
    have hi : u i ∈ maximalIdeal (X.S.presheaf.stalk (f Q.val)) := by
      rw [← hu]
      exact Ideal.subset_span (Set.mem_range_self i)
    rw [mem_maximalIdeal,mem_nonunits_iff] at hi ⊢
    exact hi ∘ (isUnit_map_iff (f.stalkMap Q.val).hom _).mp
  let v := fun i => f.stalkMap Q.val (w i)
  have hv := differentialPull h hτ hc Q.val w hw
  obtain ⟨m,s,i,hdim,hs,hi⟩ := extendParameters (fun i => ⟨_,hm i⟩)
    (independentParameters v hv (independentFrame Q.val (hd.trans hn) v hv) _ j
      fun i => congrArg (f.stalkMap Q.val) (hj i))
  have hp := (parameterPrime s hdim hs (i 0)).irreducible
  rw [hi 0] at hp
  exact hp

structure Change (X : Variety k) (Y : Variety Ω) [Algebra k Ω] where
  f : Y.S ⟶ X.S
  i : X.F →+* Y.F
  sourceNormal : IsNormal X.S
  normal : IsNormal Y.S
  square : IsPullback f Y.toSpec X.toSpec (Spec.map (CommRingCat.ofHom (algebraMap k Ω)))
  generic : Y.S.fromSpecStalk (genericPoint Y.S) ≫ f =
    Spec.map (CommRingCat.ofHom i) ≫ X.S.fromSpecStalk (genericPoint X.S)
  dimension : topologicalKrullDim Y.S = topologicalKrullDim X.S
  scalars : ∀ x, i (algebraMap k X.F x) = algebraMap Ω Y.F (algebraMap k Ω x)
  unramified : UnramifiedPrime f
  pull : Divisor X →ₗ[ℝ] Divisor Y
  divisors : ExtendsDivisor f pull
  frames : ∀ D, ExtendsEquation f i D (pull D)

variable [IsAlgClosed k] [IsAlgClosed Ω]

theorem extension (Ω : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (hx : IsNormal X.S) :
    ∃ C : Change X (extend Ω X), C.f = proj Ω X := by
  let i := proj Ω X
  have h := square Ω X
  have : Surjective i := ⟨fun x => (fibreGeneric h x).imp (fun _ hz => hz.1)⟩
  have : Flat i := MorphismProperty.of_isPullback h.flip inferInstance
  have hy : IsNormal (extend Ω X).S := BB.Line.pullbackNormal hx Ω
  obtain ⟨τ,φ,hτ,_,hpure⟩ := tensorMap i h
  have hc := constants hpure
  have hd := dimExtend Ω X
  have hu := normalUnramified hx hy h hτ hc hd
  obtain ⟨T,ht,he⟩ := divisorMap hx hy hτ hu
  exact ⟨⟨i,τ,hx,hy,h,hτ,hd,hc,hu,T,ht,he⟩,rfl⟩

namespace Change
variable (C : Change X Y) {D : Divisor X}
theorem surj : Surjective C.f :=
  ⟨fun x => (fibreGeneric C.square x).imp (fun _ hz => hz.1)⟩

theorem flat : Flat C.f := MorphismProperty.of_isPullback C.square.flip inferInstance

theorem primeImage (P : Prime Y) :
    C.f P.val = genericPoint X.S ∨ Order.coheight (C.f P.val) = 1 := by
  have := C.flat
  have := C.surj
  exact or_iff_not_imp_left.mpr (imagePrime C.f P)

theorem real (h : RCartier D) : RCartier (C.pull D) := by
  obtain ⟨r,c,A,hA,rfl⟩ := h
  exact ⟨r,c,fun j => C.pull (A j),fun j => cartier (C.frames _) (hA j),by simp⟩

theorem rational (h : QCartier D) : QCartier (C.pull D) := by
  obtain ⟨m,hm,h⟩ := h
  exact ⟨m,hm,by rw [← map_nsmul]; exact cartier (C.frames _) h⟩
end Change
end BCHM.Session4.Ground
end
