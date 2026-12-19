module

public import BCHM.Session4.FibreDimensions
public import BCHM.Session4.ExDimension
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg
import StacksFrontier.AlgebraicGeometry.Variety.FibreDimensionTotal

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.Session4

theorem flatCodimension {A B : Scheme.{u}} (f : A ⟶ B) [Flat f]
    (x : A) (n : ℕ) (h : Order.coheight x ≤ n) : Order.coheight (f x) ≤ n := by
  induction n generalizing x with
  | zero =>
    apply Order.coheight_le_coe_iff.mpr
    intro y hy
    obtain ⟨z,hz,rfl⟩ := Flat.generalizingMap f (Scheme.le_iff_specializes.mp hy.le)
    have hlt : x < z := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr hz)
      (fun he => hy.not_ge (Scheme.le_iff_specializes.mpr
        ((Scheme.le_iff_specializes.mp he).map f.continuous)))
    exact False.elim ((not_lt_of_ge (show (0 : ℕ∞) ≤ Order.coheight z from bot_le))
      (by simpa using Order.coheight_le_coe_iff.mp h z hlt))
  | succ n ih =>
    apply Order.coheight_le_coe_iff.mpr
    intro y hy
    obtain ⟨z,hz,rfl⟩ := Flat.generalizingMap f (Scheme.le_iff_specializes.mp hy.le)
    have hlt : x < z := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr hz)
      (fun he => hy.not_ge (Scheme.le_iff_specializes.mpr
        ((Scheme.le_iff_specializes.mp he).map f.continuous)))
    have hle := Order.coheight_le_coe_iff.mp h z hlt
    rw [Nat.cast_succ,ENat.lt_add_one_iff (by simp)] at hle ⊢
    exact ih z hle

/-- If the closed fibre has a unique prime, pulling a system of parameters
up the local homomorphism gives a primary ideal. -/
private theorem localHeight {R S : Type u} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing R] [IsNoetherianRing S]
    (f : R →+* S) [IsLocalHom f]
    (h : ∀ q : PrimeSpectrum S, q.asIdeal.comap f = maximalIdeal R →
      q = closedPoint S) : ringKrullDim S ≤ ringKrullDim R := by
  obtain ⟨s,hmin,hcard⟩ := (maximalIdeal R).exists_finset_card_eq_height_of_isNoetherianRing
  have hm : maximalIdeal S ∈ (Ideal.span (f '' (s : Set R))).minimalPrimes := by
    refine ⟨⟨inferInstance,Ideal.span_le.mpr ?_⟩,?_⟩
    · rintro _ ⟨x,hx,rfl⟩
      change x ∈ Ideal.comap f (maximalIdeal S)
      rw [maximalIdeal_comap]
      exact hmin.1.2 (Ideal.subset_span hx)
    · intro Q hQ hle
      have : Q.IsPrime := hQ.1
      have hsub : Ideal.span (s : Set R) ≤ Q.comap f := by
        apply Ideal.span_le.mpr
        intro x hx
        exact hQ.2 (Ideal.subset_span (Set.mem_image_of_mem f hx))
      have hle' : Q.comap f ≤ maximalIdeal R := by
        rw [← maximalIdeal_comap f]
        exact Ideal.comap_mono hle
      have heq := h ⟨Q,hQ.1⟩ (le_antisymm hle'
        (hmin.2 ⟨Ideal.comap_isPrime _ _,hsub⟩ hle'))
      exact (show Q = maximalIdeal S from congrArg PrimeSpectrum.asIdeal heq).symm.le
  rw [← maximalIdeal_height_eq_ringKrullDim,← maximalIdeal_height_eq_ringKrullDim]
  apply WithBot.coe_le_coe.mpr
  refine (Ideal.height_le_ncard_of_mem_minimalPrimes_span (s.finite_toSet.image f) hm).trans ?_
  rw [← hcard]
  exact_mod_cast (show (f '' (s : Set R)).ncard ≤ s.card by
    simpa using Set.ncard_image_le (f := f) s.finite_toSet)

/-- At the generic point of an irreducible component of a fibre the
codimension cannot exceed the codimension of the base point. -/
theorem heightAtComponent {X Y : Scheme.{u}} [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (f : X ⟶ Y) (x : X) (h : ∀ z, z ⤳ x → f z = f x → z = x) :
    Order.coheight x ≤ Order.coheight (f x) := by
  have hloc (q : PrimeSpectrum (X.presheaf.stalk x))
      (hq : q.asIdeal.comap (f.stalkMap x).hom = maximalIdeal _) : q = closedPoint _ := by
    have heq : Spec.map (f.stalkMap x) q = closedPoint _ := PrimeSpectrum.ext hq
    apply (X.fromSpecStalk x).isEmbedding.injective
    rw [Scheme.fromSpecStalk_closedPoint]
    apply h
    · exact ((IsLocalRing.specializes_closedPoint q).map (X.fromSpecStalk x).continuous).trans
        (specializes_of_eq Scheme.fromSpecStalk_closedPoint)
    change (X.fromSpecStalk x ≫ f) (show Spec (X.presheaf.stalk x) from q) = f x
    rw [← Scheme.SpecMap_stalkMap_fromSpecStalk,Scheme.Hom.comp_apply]
    exact (congrArg (fun t : Spec (Y.presheaf.stalk (f x)) => Y.fromSpecStalk (f x) t)
      heq).trans Scheme.fromSpecStalk_closedPoint
  have hh := localHeight (f.stalkMap x).hom hloc
  rw [ringKrullDim_stalk_eq_coheight,ringKrullDim_stalk_eq_coheight] at hh
  exact WithBot.coe_le_coe.mp hh

/-- A component of a closed fibre viewed inside the ambient variety. -/
private theorem genericComponent {X Y : Scheme.{u}} (f : X ⟶ Y) (y : Y)
    (hy : IsClosed ({y} : Set Y)) (C : Set (f ⁻¹' {y} : Set X))
    (hC : C ∈ irreducibleComponents (f ⁻¹' {y} : Set X)) :
    ∃ x : X, f x = y ∧ (∀ z, z ⤳ x → f z = f x → z = x) ∧
      topologicalKrullDim C = topologicalKrullDim (closure ({x} : Set X)) := by
  let S := f ⁻¹' ({y} : Set Y)
  have hcl : IsClosed S := hy.preimage f.continuous
  have : QuasiSober S := hcl.isClosedEmbedding_subtypeVal.quasiSober
  let t : S := (genericPoints.ofComponent ⟨C,hC⟩).val
  have ht : IsGenericPoint t C := genericPoints.isGenericPoint_ofComponent ⟨C,hC⟩
  refine ⟨t.val,t.property,?_,?_⟩
  · intro z hz he
    let w : S := ⟨z,he.trans (show f t.val = y from t.property)⟩
    have hwt : w ⤳ t := Topology.IsInducing.subtypeVal.specializes_iff.mp hz
    have hsub : C ⊆ closure ({w} : Set S) := by
      rw [← ht.def]
      exact closure_minimal (Set.singleton_subset_iff.mpr
        (specializes_iff_mem_closure.mp hwt)) isClosed_closure
    have hw : w ∈ C := hC.2 isIrreducible_singleton.closure hsub (subset_closure rfl)
    exact congrArg Subtype.val (hwt.antisymm (ht.specializes hw)).eq
  · let i : C → X := fun x => x.val.val
    have hi : Topology.IsEmbedding i :=
      Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
    have he : Set.range i = closure ({t.val} : Set X) := by
      have hrt : Set.range i = (Subtype.val : S → X) '' C := by
        ext z
        exact ⟨fun ⟨x,hx⟩ => ⟨x.val,x.property,hx⟩,fun ⟨x,hx,e⟩ => ⟨⟨x,hx⟩,e⟩⟩
      rw [hrt,← ht.def,← hcl.isClosedMap_subtype_val.closure_image_eq_of_continuous
        continuous_subtypeVal,Set.image_singleton]
    exact (hi.toHomeomorph.trans (Homeomorph.setCongr he)).isHomeomorph.topologicalKrullDim_eq

variable {k : Type u} [Field k] {B W T : Variety k}

/-- Finite normalization of a flat family is equidimensional, even when
flatness itself is lost on normalization. -/
theorem equidimensionalNormalization (g : T.S ⟶ B.S) [Flat g]
    (c : Modification W T) [AlgebraicGeometry.IsFinite c.f]
    (n : ℕ) (hd : topologicalKrullDim T.S = topologicalKrullDim B.S + n) :
    ∀ y : B.S, IsClosed ({y} : Set B.S) →
      ∀ C ∈ irreducibleComponents ((c.f ≫ g) ⁻¹' {y} : Set W.S),
        topologicalKrullDim C = n := by
  intro y hy C hC
  obtain ⟨z,hz,hm,hzC⟩ := genericComponent _ _ hy C hC
  have := finiteTypeStructure W
  have := finiteTypeStructure B
  have := LocallyOfFiniteType.isLocallyNoetherian W.toSpec
  have := LocallyOfFiniteType.isLocallyNoetherian B.toSpec
  obtain ⟨d,hdB⟩ := dimensionNatural B
  have hcy : Order.coheight y = d := by
    rw [dimensionAt B y,hy.closure_eq,topologicalKrullDim_eq_zero_of_subsingleton,zero_add]
      at hdB
    exact_mod_cast hdB
  have hcz := heightAtComponent (c.f ≫ g) z hm
  rw [hz,hcy] at hcz
  have hct : (d : ℕ∞) ≤ Order.coheight (c.f z) := by
    rw [← hcy,← hz,Scheme.Hom.comp_apply]
    by_cases htop : Order.coheight (c.f z) = ⊤
    · rw [htop]
      exact le_top
    have he := ENat.natCast_toNat htop
    exact (flatCodimension g (c.f z) _ he.symm.le).trans he.le
  have hsub : topologicalKrullDim C ≤
      topologicalKrullDim (closure ({c.f z} : Set T.S)) := by
    rw [hzC]
    simpa using dimClosure c.projective 0 (fun y => by
      simpa using topologicalKrullDim_zero_of_discreteTopology (c.f.fiber y)) z
  have htot : (n : WithBot ℕ∞) + d = topologicalKrullDim T.S := by
    rw [hd,hdB,add_comm]
  have hsum : topologicalKrullDim C + d = (n : WithBot ℕ∞) + d := by
    rw [htot]
    apply le_antisymm
    · rw [dimensionAt T (c.f z)]
      exact add_le_add hsub (by exact_mod_cast hct)
    · rw [← dimensionOfModification c,dimensionAt W z,hzC]
      exact add_le_add le_rfl (by exact_mod_cast hcz)
  have hne : topologicalKrullDim C ≠ ⊥ := by
    rw [hzC]
    exact fun he => ((topologicalKrullDim_eq_bot_iff_isEmpty _).mp he).false
      ⟨z,subset_closure (Set.mem_singleton _)⟩
  obtain ⟨m,he⟩ := WithBot.ne_bot_iff_exists.mp hne
  rw [← he] at hsum ⊢
  have hmn : m + d = (n : ℕ∞) + d := by exact_mod_cast hsum
  exact_mod_cast (ENat.add_le_add_iff_right (ENat.natCast_ne_top d)).mp hmn.le |>.antisymm
    ((ENat.add_le_add_iff_right (ENat.natCast_ne_top d)).mp hmn.ge)

end BCHM.Session4
end
end
