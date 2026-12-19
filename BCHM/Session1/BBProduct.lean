module

public import BCHM.Session1.BBFamily
public import BCHM.Session1.BBGeneration
public import BCHM.Session1.DegreeFrame
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Nullstellensatz
public import StacksFrontier.AlgebraicGeometry.FunctionField.DominantMap
public import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.QuasiProjective
public import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
public import StacksFrontier.AlgebraicGeometry.Properties.RegularCharacterization
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.IrreducibleSeparablyClosed
public import StacksFrontier.AlgebraicGeometry.Variety.Smooth.RegularSmooth

/-! Products of two normal projective curves. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BB.Products
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {T P S : Variety k}

theorem primeOfNe (hd : topologicalKrullDim T.S = 1) (x : T.S)
    (hx : x ≠ genericPoint T.S) : Order.coheight x = 1 := by
  have hlt : x < genericPoint T.S := by
    have h := genericPoint_specializes x
    exact ⟨Scheme.le_iff_specializes.mpr h, fun g =>
      hx (h.antisymm (Scheme.le_iff_specializes.mp g)).eq.symm⟩
  have hle : (Order.coheight x : WithBot ℕ∞) ≤ 1 := by
    rw [← hd, topologicalKrullDim, Order.krullDim_eq_of_orderIso irreducibleSetEquivPoints]
    exact Order.coheight_le_krullDim _
  exact le_antisymm (by exact_mod_cast hle)
    (le_trans le_add_self (Order.coheight_add_one_le hlt))

theorem regularCurve (ht : IsNormal T.S) (hd : topologicalKrullDim T.S = 1) :
    IsRegular T.S := by
  refine ((isRegular_tfae T.S).out 2 1 rfl rfl).mp ⟨inferInstance,fun x => ?_⟩
  by_cases hg : x = genericPoint T.S
  · rw [hg]
    exact inferInstanceAs (IsRegularLocalRing T.S.functionField)
  have h := primeStalkDVR ht ⟨x,primeOfNe hd x hg⟩
  infer_instance

structure Product (T P S : Variety k) where
  a : S.S ⟶ T.S
  b : S.S ⟶ P.S
  prod : IsPullback a b T.toSpec P.toSpec
  overK : a ≫ T.toSpec = S.toSpec
  pT : IsHProjective T.toSpec
  pP : IsHProjective P.toSpec
  nT : IsNormal T.S
  nP : IsNormal P.S
  dT : topologicalKrullDim T.S = 1
  dP : topologicalKrullDim P.S = 1

variable [IsAlgClosed k]

theorem product (hT : IsNormal T.S) (hP : IsNormal P.S)
    (hd : topologicalKrullDim T.S = 1) (he : topologicalKrullDim P.S = 1)
    (hp : IsHProjective T.toSpec) (hq : IsHProjective P.toSpec) :
    ∃ S : Variety k, Nonempty (Product T P S) := by
  let W := pullback T.toSpec P.toSpec
  have := T.locallyFiniteType
  have := P.locallyFiniteType
  have := geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed k T.S T.toSpec
  have : IrreducibleSpace W := inferInstanceAs (IrreducibleSpace (pullback T.toSpec P.toSpec : Scheme))
  have hW : IsRegular W := isRegular_pullback_of_isRegular T.toSpec P.toSpec
    (regularCurve hT hd) (regularCurve hP he)
  have hn := isNormal_of_isRegular W hW
  have : IsIntegral W := isIntegral_of_irreducibleSpace_of_isReduced _
  let a := pullback.fst T.toSpec P.toSpec
  let b := pullback.snd T.toSpec P.toSpec
  have hs : IsProjectiveMorphism (b ≫ P.toSpec) :=
    IsProjectiveMorphism.comp (IsProjectiveMorphism.baseChange hp _) hq
  have : IsProper (b ≫ P.toSpec) := isProper_of_isProjectiveMorphism _ hs
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (b ≫ P.toSpec)
  let S : Variety k := ⟨W,b ≫ P.toSpec,hs.isHQuasiProjective⟩
  exact ⟨S,⟨a,b,IsPullback.of_hasPullback _ _,pullback.condition,hp,hq,hT,hP,hd,he⟩⟩

namespace Product
variable (C : Product T P S)

include C

def flip : Product P T S :=
  ⟨C.b,C.a,C.prod.flip,C.prod.w.symm.trans C.overK,C.pP,C.pT,C.nP,C.nT,C.dP,C.dT⟩

theorem normal : IsNormal S.S := by
  have := T.locallyFiniteType
  have := P.locallyFiniteType
  have := isNormal_of_isRegular _ (isRegular_pullback_of_isRegular T.toSpec P.toSpec
    (regularCurve C.nT C.dT) (regularCurve C.nP C.dP))
  exact isNormal_of_iso C.prod.isoPullback

theorem projective : IsHProjective S.toSpec := by
  rw [← C.overK, C.prod.w,← C.prod.isoPullback_hom_snd]
  exact IsProjectiveMorphism.comp
    (IsHProjective.comp_isClosedImmersion C.prod.isoPullback.hom
      (IsProjectiveMorphism.baseChange C.pT _)) C.pP

end Product
end BCHM.BB.Products
end

/-! Reduction along the generic point of a fibre of a projection. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BB.Products
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {T P S : Variety k}

theorem stalkLift (f : S.S ⟶ P.S) (j : P.F →+* S.F)
    (h : Session1.Degree.Compatible f j)
    (y : S.S) (x : P.S) (he : f y = x) :
    ∃ u : P.S.presheaf.stalk x →+* S.S.presheaf.stalk y,
      IsLocalHom u ∧ ∀ z, algebraMap _ S.S.functionField (u z) =
        j (algebraMap _ P.S.functionField z) := by
  subst x
  exact ⟨(f.stalkMap y).hom,inferInstance,fun z => (h.germ _ z).symm⟩

namespace Product
variable [IsAlgClosed k] (C : Product T P S)
include C

theorem surj : Surjective C.a := by
  have := geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed k P.S P.toSpec
  exact MorphismProperty.of_isPullback C.prod.flip (inferInstance : Surjective P.toSpec)

noncomputable def i : T.F →ₐ[k] S.F :=
  have : Surjective C.a := C.surj
  let h : Session1.Degree.Compatible C.a (functionFieldMap C.a) :=
    (functionFieldMap_fromSpecStalk _).symm
  { functionFieldMap C.a with commutes' := h.scalars C.overK }

theorem compatible : Session1.Degree.Compatible C.a C.i.toRingHom := by
  have : Surjective C.a := C.surj
  exact (functionFieldMap_fromSpecStalk _).symm

theorem spot (Q : Prime P) :
    ∃ (y : S.S) (f : T.F →+* S.S.presheaf.stalk y)
      (g : P.S.presheaf.stalk Q.val →+* S.S.presheaf.stalk y),
      C.a y = genericPoint T.S ∧ C.b y = Q.val ∧
      IsLocalHom g ∧ (∀ z, algebraMap _ S.S.functionField (f z) = C.i z) ∧
      ∀ z, algebraMap _ S.S.functionField (g z) = C.flip.i (algebraMap _ P.S.functionField z) := by
  have := P.locallyFiniteType
  have hc := Dimension.CurveTheory.closedPrime C.dP Q
  let p := pointOfClosedPoint P.toSpec Q.val hc
  have hp : p ≫ P.toSpec = 𝟙 _ := pointOfClosedPoint_comp ..
  have hp' : p (IsLocalRing.closedPoint k) = Q.val := pointOfClosedPoint_apply ..
  have h : 𝟙 T.S ≫ T.toSpec = (T.toSpec ≫ p) ≫ P.toSpec := by simp [hp]
  let q := C.prod.lift (𝟙 T.S) (T.toSpec ≫ p) h
  let y := q (genericPoint T.S)
  have ha : C.a y = genericPoint T.S := by
    change (q ≫ C.a) (genericPoint T.S) = _
    rw [C.prod.lift_fst]
    rfl
  have hb : C.b y = Q.val := by
    change (q ≫ C.b) (genericPoint T.S) = _
    rw [C.prod.lift_snd,Scheme.Hom.comp_apply,Subsingleton.elim (T.toSpec _) (IsLocalRing.closedPoint k)]
    exact hp'
  obtain ⟨f,_,hf⟩ := stalkLift C.a C.i.toRingHom C.compatible y _ ha
  obtain ⟨g,hg,hg'⟩ := stalkLift C.b C.flip.i.toRingHom C.flip.compatible y _ hb
  refine ⟨y,f,g,ha,hb,hg,fun z => ?_,hg'⟩
  rw [hf]
  change C.i (T.S.presheaf.stalkSpecializes (specializes_refl (genericPoint T.S)) z) = _
  rw [TopCat.Presheaf.stalkSpecializes_refl]
  rfl

end Product
end BCHM.BB.Products
end

/-! A nontrivial linear combination of sections from one factor has a
nonzero leading coefficient at every fibre of the other projection. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective IsLocalRing
open scoped Classical
universe u
namespace BCHM.BB.Products
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {T P S : Variety k} {ι : Type*} [Fintype ι]

theorem smallest (v : ι → P.F) (hv : ∃ i, v i ≠ 0) (Q : Prime P) :
    ∃ i, v i ≠ 0 ∧ ∀ j, 0 ≤ ord Q (v j / v i) := by
  let A := Finset.univ.filter (fun i => v i ≠ 0)
  obtain ⟨i,hi⟩ := hv
  obtain ⟨m,hm,hmin⟩ := Finset.exists_min_image A (fun j => ord Q (v j))
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  have hm' := (Finset.mem_filter.mp hm).2
  refine ⟨m,hm',fun j => ?_⟩
  by_cases hj : v j = 0
  · simp [hj,ord]
  rw [ord,Scheme.ord_div _ hj hm',sub_nonneg]
  exact hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)

theorem leadingTerm {R A F : Type u} [CommRing R] [IsLocalRing R]
    [CommRing A] [IsLocalRing A] [Field F] [Algebra k F]
    (f : F →+* A) (g : R →+* A) [IsLocalHom g] (α : k →+* R) (β : R →+* k)
    (hc : ∀ a, f (algebraMap k F a) = g (α a))
    (hβ : ∀ a, β (α a) = a) (hker : ∀ x, β x = 0 ↔ x ∈ maximalIdeal R)
    (v : ι → F) (w : ι → R) :
    IsUnit (∑ j, g (w j) * f (v j)) ↔ ∑ j, β (w j) • v j ≠ 0 := by
  have h (i) : residue A (g (w i)) = residue A (f (algebraMap k F (β (w i)))) := by
    rw [hc,← sub_eq_zero,← map_sub,← map_sub,residue_eq_zero_iff]
    apply map_nonunit
    rw [← hker,map_sub,hβ,sub_self]
  have hu (z : F) : residue A (f z) ≠ 0 ↔ z ≠ 0 := by
    rw [residue_ne_zero_iff_isUnit]
    exact ⟨fun h => by intro e; rw [e,map_zero] at h; exact h.ne_zero rfl,
      fun h => (isUnit_iff_ne_zero.mpr h).map f⟩
  rw [← residue_ne_zero_iff_isUnit,← hu]
  simp only [map_sum,map_mul,h,Algebra.smul_def]

namespace Product
variable [IsAlgClosed k] (C : Product T P S)
include C

theorem independent (Q : Prime P) {v : ι → T.F} (hv : LinearIndependent k v)
    (u : ι → P.F) (hu : ∃ i, u i ≠ 0) :
    ∑ i, C.flip.i (u i) * C.i (v i) ≠ 0 := by
  have := P.locallyFiniteType
  have := primeStalkDVR C.nP Q
  obtain ⟨α,β,hα,hβ,hker⟩ := evaluationAtClosed (X := P) _ (Dimension.CurveTheory.closedPrime C.dP Q)
  obtain ⟨y,f,g,ha,hb,hg,hf,hg'⟩ := C.spot Q
  have hc (c : k) : f (algebraMap k T.F c) = g (α c) := by
    apply IsFractionRing.injective _ S.S.functionField
    rw [hf,hg',hα,AlgHom.commutes,AlgHom.commutes]
  obtain ⟨m,hm,hmin⟩ := smallest u hu Q
  choose w hw using fun i => (Scheme.exists_algebraMap_eq_iff_ord_nonneg
    (x := Q.val) (u i / u m)).mpr (hmin i)
  have h : (∑ i, β (w i) • v i) ≠ 0 := by
    intro e
    have hz := Fintype.linearIndependent_iff.mp hv (fun i => β (w i)) e m
    have he : w m = 1 := IsFractionRing.injective _ P.S.functionField
      (by rw [hw,div_self hm,map_one])
    rw [he,map_one] at hz
    exact one_ne_zero hz
  have h' := (leadingTerm f g α β hc hβ hker v w).mpr h
  have hi := (h'.map (algebraMap _ S.S.functionField)).ne_zero
  simp only [map_sum,map_mul,hf,hg',hw,map_div₀,div_mul_eq_mul_div,← Finset.sum_div] at hi
  exact fun he => hi (by rw [he,zero_div])

end Product
end BCHM.BB.Products
end

/-! A polynomial identity on a nonempty marked slice persists at the generic
point of any parameter curve passing through the marked solution. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective IsLocalRing MvPolynomial
open scoped Classical
universe u
namespace BCHM.BB.Products
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {P : Variety k} {ι : Type} [Fintype ι]

theorem integralAt (hp : IsNormal P.S) (Q : Prime P)
    (α : k →+* P.S.presheaf.stalk Q.val) (β : P.S.presheaf.stalk Q.val →+* k)
    (hα : ∀ c, algebraMap _ P.S.functionField (α c) = algebraMap k P.F c)
    (hβ : ∀ c, β (α c) = c) (hker : ∀ u, β u = 0 ↔ u ∈ maximalIdeal _)
    (z : k) (t : P.F) (hs : t = algebraMap k P.F z ∨ 0 < ord Q (t - algebraMap k P.F z)) :
    ∃ u, algebraMap (P.S.presheaf.stalk Q.val) P.S.functionField u = t ∧ β u = z := by
  have := primeStalkDVR hp Q
  rcases hs with rfl|h
  · exact ⟨α z,hα _,hβ _⟩
  obtain ⟨u,hu⟩ := (Scheme.exists_algebraMap_eq_iff_ord_nonneg (x := Q.val) _).mpr h.le
  have hu0 : u ≠ 0 := by
    intro e
    rw [← hu,e,map_zero] at h
    simp [ord] at h
  have hu' : β u = 0 := (hker u).mpr ((Scheme.mem_maximalIdeal_iff_one_le_ord hu0).mpr
    (by rw [hu]; exact h))
  exact ⟨u+α z,by rw [map_add,hu,hα,sub_add_cancel],by rw [map_add,hu',hβ,zero_add]⟩

variable [IsAlgClosed k]

theorem valid (hp : IsNormal P.S) (hd : topologicalKrullDim P.S = 1) (Q : Prime P)
    (t : ι → P.F) (z : ι → k)
    (hs : ∀ j, t j = algebraMap k P.F (z j) ∨
      0 < ord Q (t j - algebraMap k P.F (z j)))
    (I : Ideal (MvPolynomial ι k)) (he : ∀ p ∈ I, aeval t p = 0)
    (g : MvPolynomial ι k) (hg : eval z g ≠ 0)
    (p : MvPolynomial ι k)
    (h : ∀ x : ι → k, I ≤ RingHom.ker (eval x) → eval x g ≠ 0 → eval x p = 0) :
    aeval t p = 0 := by
  have := P.locallyFiniteType
  obtain ⟨α,β,hα,hβ,hker⟩ := evaluationAtClosed (X := P) _ (Dimension.CurveTheory.closedPrime hd Q)
  choose u hu hu' using fun j => integralAt hp Q α β hα hβ hker (z j) (t j) (hs j)
  have hx : aeval t g ≠ 0 := by
    intro e
    have he' : eval₂ α u g = 0 := by
      apply IsFractionRing.injective _ P.S.functionField
      rw [map_zero,eval₂_comp_left,show (algebraMap _ P.S.functionField).comp α =
        algebraMap k P.F from RingHom.ext hα,show (algebraMap _ P.S.functionField) ∘ u =
        t from funext hu]
      exact e
    apply hg
    have h' := congrArg β he'
    rw [eval₂_comp_left,show β.comp α = RingHom.id k from RingHom.ext hβ,
      show β ∘ u = z from funext hu',map_zero] at h'
    exact h'
  have hr : g * p ∈ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := k) I]
    intro x hx'
    have hm : I ≤ RingHom.ker (MvPolynomial.eval x) := fun u hu => RingHom.mem_ker.mpr (by simpa using hx' u hu)
    change MvPolynomial.aeval x (g*p) = 0
    rw [aeval_eq_eval]
    rw [map_mul]
    by_cases hh : eval x g = 0
    · exact mul_eq_zero_of_left hh _
    exact mul_eq_zero_of_right _ (h x hm hh)
  obtain ⟨m,hm⟩ := hr
  have hz := he _ hm
  rw [map_pow,map_mul] at hz
  exact (mul_eq_zero.mp (eq_zero_of_pow_eq_zero hz)).resolve_left hx

end BCHM.BB.Products
end

/-! Clearing the common poles of a finite family on a normal projective curve. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BB.Products
open Dimension.CurveTheory
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {P : Variety k} {ι : Type*} [Fintype ι]

theorem frameOnCurve (hd : topologicalKrullDim P.S = 1) (D : Divisor P)
    (x : P.S) (f : P.F) (hf : f ≠ 0)
    (he : ∀ Q : Prime P, Q.val = x → D Q = (ord Q f : ℝ)) : LocalEquation D x f := by
  let Z := {Q : Prime P | D Q ≠ (ord Q f : ℝ)}
  have hfin : Z.Finite := (D.support.finite_toSet.union (finiteOrderSupport f)).subset (by
    intro Q h
    by_contra! hn
    simp only [Set.mem_union,Finset.mem_coe,Finsupp.mem_support_iff,not_or,ne_eq,not_not] at hn
    exact h (by simp [hn.1,show ord Q f = 0 from not_ne_iff.mp hn.2]))
  have hc : IsClosed (⋃ Q ∈ Z, ({Q.val} : Set P.S)) :=
    hfin.isClosed_biUnion fun Q _ => closedPrime hd Q
  refine ⟨⟨_,hc.isOpen_compl⟩,?_,hf,fun Q hQ => ?_⟩
  · intro hx
    obtain ⟨Q,hQ,h⟩ := Set.mem_iUnion₂.mp hx
    exact hQ (he Q (Eq.symm h))
  exact of_not_not fun h => hQ (Set.mem_iUnion₂.mpr ⟨Q,h,rfl⟩)

theorem frameAtGeneric (hd : topologicalKrullDim P.S = 1) (D : Divisor P)
    (f : P.F) (hf : f ≠ 0) : LocalEquation D (genericPoint P.S) f := by
  refine frameOnCurve hd D _ f hf fun Q hQ => False.elim ?_
  have h := Q.property
  rw [hQ,Order.coheight_eq_zero.mpr (show IsMax (genericPoint P.S) from
    fun y _ => Scheme.le_iff_specializes.mpr (genericPoint_specializes y))] at h
  exact zero_ne_one h

theorem poleBundle [IsAlgClosed k] (hn : IsNormal P.S) (hp : IsHProjective P.toSpec)
    (hd : topologicalKrullDim P.S = 1) (v : ι → P.F)
    (hc : ∃ a c, c ≠ 0 ∧ v a = algebraMap k P.F c)
    (hv : ∃ j, v j ∉ Set.range (algebraMap k P.F)) :
    ∃ D : Divisor P, Cartier D ∧ 0 < sumDegree D ∧
      (∀ j, IsSection D ⊤ 1 (v j)) ∧
      ∀ Q : Prime P, ∃ i, v i ≠ 0 ∧ LocalEquation D Q.val (v i)⁻¹ ∧
        ∀ j, 0 ≤ ord Q (v j / v i) := by
  obtain ⟨a,c,hc,he⟩ := hc
  have ha : v a ≠ 0 := he.symm ▸ (map_ne_zero (algebraMap k P.F)).mpr hc
  choose m hm hm' using smallest v ⟨a,ha⟩
  let w := fun Q : Prime P => (ord Q (v (m Q))⁻¹ : ℝ)
  have hfin : (Function.support w).Finite := by
    refine (Set.finite_iUnion fun i => finiteOrderSupport (v i)⁻¹).subset fun Q hQ => ?_
    exact Set.mem_iUnion.mpr ⟨m Q,fun h => hQ (by simp [w,h])⟩
  let D : Divisor P := Finsupp.ofSupportFinite w hfin
  have frame (Q : Prime P) : LocalEquation D Q.val (v (m Q))⁻¹ := by
    apply frameOnCurve hd _ _ _ (inv_ne_zero (hm Q))
    intro Q' h
    rw [show Q' = Q from Subtype.ext h]
    rfl
  have hj (j) (hne : v j ≠ 0) (Q : Prime P) : 0 ≤ (ord Q (v j) : ℝ) + D Q := by
    have h := hm' Q j
    change 0 ≤ (ord Q (v j) : ℝ) + w Q
    unfold w ord at *
    rw [Scheme.ord_div _ hne (hm Q)] at h
    rw [Scheme.ord_inv,Int.cast_neg,← sub_eq_add_neg]
    exact_mod_cast h
  have hnn : 0 ≤ D := fun Q => by
    have h := hj a ha Q
    rw [he,Line.constantOrder,Int.cast_zero,zero_add] at h
    exact h
  refine ⟨D,?_,?_,fun j => ?_,fun Q => ⟨m Q,hm Q,frame Q,hm' Q⟩⟩
  · intro x
    obtain ⟨f,V,hV,hf⟩ : ∃ f, LocalEquation D x f := by
      by_cases hx : x = genericPoint P.S
      · exact ⟨1,hx.symm ▸ frameAtGeneric hd D 1 one_ne_zero⟩
      exact ⟨_,frame ⟨x,primeOfNe hd x hx⟩⟩
    exact ⟨V,f,hV,hf⟩
  · refine (totalNonneg hnn).lt_of_ne fun h => ?_
    have hz := totalZero hnn h.symm
    obtain ⟨j,hj'⟩ := hv
    have hnz : v j ≠ 0 := fun h => hj' ⟨0,by rw [map_zero,h]⟩
    apply hj'
    apply constantOfRegular hp hn
    intro Q
    have h := hj j hnz Q
    rw [hz,Finsupp.zero_apply,add_zero] at h
    exact_mod_cast h
  by_cases hne : v j = 0
  · exact Or.inl hne
  exact (unroundedSectionTest _ _ _ _ hne).mpr fun Q _ => by simpa using hj j hne Q

end BCHM.BB.Products
end

/-! A closed subset of a product of two proper curves which misses a whole
fibre and misses the generic point of every other fibre is finite. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BB.Products
variable {k : Type u} [Field k] {T P S : Variety k}

theorem finiteClosed (hd : topologicalKrullDim T.S = 1)
    (Z : Set T.S) (hz : IsClosed Z) (hy : ∃ x, x ∉ Z) :
    ∃ s : Finset (Prime T), ∀ y ∈ Z, ∃ Q ∈ s, Q.val = y := by
  have hg : genericPoint T.S ∉ Z := fun h => hy.choose_spec
    ((genericPoint_specializes hy.choose).mem_closed hz h)
  obtain ⟨A,hA⟩ := Line.awayFinite (Y := T) (O := ⟨_,hz.isOpen_compl⟩) hg
  refine ⟨A,fun y h => ?_⟩
  let Q : Prime T := ⟨y,primeOfNe hd y (fun e => hg (e ▸ h))⟩
  exact ⟨Q,of_not_not (fun he => hA Q he h),rfl⟩

namespace Product
variable [IsAlgClosed k] (C : Product T P S)
include C

set_option maxHeartbeats 800000 in
theorem fiber (Q : Prime P) :
    ∃ q : T.S ⟶ S.S, q ≫ C.a = 𝟙 _ ∧ ∀ y, C.b y = Q.val ↔ q (C.a y) = y := by
  have := P.locallyFiniteType
  have hc := Dimension.CurveTheory.closedPrime C.dP Q
  let p := pointOfClosedPoint P.toSpec Q.val hc
  have hp : p ≫ P.toSpec = 𝟙 _ := pointOfClosedPoint_comp ..
  have h : 𝟙 T.S ≫ T.toSpec = (T.toSpec ≫ p) ≫ P.toSpec := by simp [hp]
  let q := C.prod.lift (𝟙 T.S) (T.toSpec ≫ p) h
  have ha : q ≫ C.a = 𝟙 _ := C.prod.lift_fst ..
  have hb : q ≫ C.b = T.toSpec ≫ p := C.prod.lift_snd ..
  refine ⟨q,ha,fun y => ⟨fun he => ?_,fun he => ?_⟩⟩
  · have hP : P.S.fromSpecResidueField Q.val ≫ P.toSpec ≫ p = P.S.fromSpecResidueField Q.val := by
      rw [← Category.assoc,← SpecMap_residueFieldIsoBase_inv P.toSpec Q.val hc]
      unfold p pointOfClosedPoint
      rw [← Spec.map_comp_assoc,Iso.hom_inv_id,Spec.map_id,Category.id_comp]
    have hy : S.S.fromSpecResidueField y ≫ C.b ≫ P.toSpec ≫ p =
        S.S.fromSpecResidueField y ≫ C.b := by
      rw [← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField_assoc,
        ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField C.b y]
      have hh : P.S.fromSpecResidueField (C.b y) ≫ P.toSpec ≫ p =
          P.S.fromSpecResidueField (C.b y) := by rw [he];exact hP
      rw [hh]
    have hq : S.S.fromSpecResidueField y ≫ C.a ≫ q = S.S.fromSpecResidueField y := by
      apply C.prod.hom_ext
      · simp only [Category.assoc,ha,Category.comp_id]
      rw [Category.assoc,Category.assoc,hb,← Category.assoc C.a,C.prod.w,Category.assoc,hy]
    have hz := congrArg (fun t : Spec (S.S.residueField y) ⟶ S.S => t (Classical.arbitrary _)) hq
    simpa only [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply] using hz
  rw [← he,← Scheme.Hom.comp_apply,hb,Scheme.Hom.comp_apply]
  exact pointOfClosedPoint_apply ..

theorem finiteBad (Z : Set S.S) (hz : IsClosed Z)
    (hQ : ∃ Q : Prime P, ∀ y, C.b y = Q.val → y ∉ Z)
    (hη : ∀ Q : Prime P, ∃ y, C.b y = Q.val ∧ C.a y = genericPoint T.S ∧ y ∉ Z) :
    Z.Finite := by
  have : IsProper C.b := MorphismProperty.of_isPullback C.prod
    (isProper_of_isProjectiveMorphism _ C.pT)
  have hb : IsClosed (C.b '' Z) := C.b.isClosedMap _ hz
  obtain ⟨Q,hQ⟩ := hQ
  obtain ⟨s,hs⟩ := finiteClosed C.dP (C.b '' Z) hb ⟨Q.val,by rintro ⟨y,hz,hy⟩;exact hQ y hy hz⟩
  have each (R : Prime P) : (Z ∩ {y | C.b y = R.val}).Finite := by
    obtain ⟨q,hq,hq'⟩ := C.fiber R
    obtain ⟨z,hz',hh,hnz⟩ := hη R
    obtain ⟨t,ht⟩ := finiteClosed C.dT (q ⁻¹' Z) (hz.preimage q.continuous)
      ⟨C.a z,by rw [Set.mem_preimage,(hq' z).mp hz'];exact hnz⟩
    refine (t.finite_toSet.image (fun R => q R.val)).subset ?_
    rintro y ⟨hy,hy'⟩
    have hq'' := (hq' y).mp hy'
    obtain ⟨U,hU,hU'⟩ := ht (C.a y) (by rw [Set.mem_preimage,hq''];exact hy)
    exact ⟨U,hU,by change q U.val = y;rw [hU'];exact hq''⟩
  refine (s.finite_toSet.biUnion (fun R _ => each R)).subset fun y hy => ?_
  obtain ⟨R,hR,e⟩ := hs (C.b y) ⟨y,hy,rfl⟩
  exact Set.mem_iUnion₂.mpr ⟨R,hR,hy,e.symm⟩
end Product
end BCHM.BB.Products
end

/-! Testing a finite sum by the scalar coordinates of its coefficients. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BB.Products
variable {k F G : Type u} [Field k] [Field F] [Field G] [Algebra k F] [Algebra k G]

theorem transport {ι : Type*} (s : Finset ι) (a : ι → F) (b : ι → G) (i : F →ₐ[k] G)
    (h : ∀ μ : F →ₗ[k] k, ∑ j ∈ s, algebraMap k G (μ (a j)) * b j = 0) :
    ∑ j ∈ s, i (a j) * b j = 0 := by
  let V := Submodule.span k (a '' (s : Set ι))
  have : Module.Finite k V := Module.Finite.of_fg
    (Submodule.fg_span ((s.finite_toSet).image a))
  let e := Module.finBasis k V
  choose f hf using fun j => (e.coord j).exists_extend
  have he (j) (hj : j ∈ s) : i (a j) =
      ∑ l, i (e l) * algebraMap k G (f l (a j)) := by
    let v : V := ⟨a j,Submodule.subset_span (Set.mem_image_of_mem a hj)⟩
    have hs := congrArg (i.toLinearMap.comp V.subtype) (e.sum_repr v)
    rw [map_sum] at hs
    refine hs.symm.trans (Finset.sum_congr rfl fun l _ => ?_)
    rw [map_smul,Algebra.smul_def,mul_comm]
    change i (e l) * _ = _ * algebraMap k G (f l (V.subtype v))
    rw [← LinearMap.comp_apply,hf,Module.Basis.coord_apply]
  refine (Finset.sum_congr rfl (fun j hj => congrArg (· * b j) (he j hj))).trans ?_
  simp only [Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,h,mul_zero,Finset.sum_const_zero]

open MvPolynomial
theorem scalarEval {ι : Type*} (i : F →ₐ[k] G) (p : MvPolynomial ι F)
    (t : ι → G)
    (h : ∀ μ : F →ₗ[k] k,
      aeval t (∑ e ∈ p.support, monomial e (μ (p.coeff e))) = 0) :
    eval₂ i.toRingHom t p = 0 := by
  rw [eval₂_eq]
  refine transport _ _ _ i fun μ => ?_
  simpa only [aeval_def,map_sum,eval₂_monomial,Finsupp.prod] using h μ
end BCHM.BB.Products
end
