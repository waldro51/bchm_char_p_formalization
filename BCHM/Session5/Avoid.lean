module

public import BCHM.Definitions
public import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.RingTheory.Algebraic.LinearIndependent
import Mathlib.LinearAlgebra.FreeAlgebra

/-! Closed points outside countably many closed subsets. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Cardinal
open scoped Classical
namespace BCHM.NR
universe u
variable {k : Type u} [Field k]

/-- Local finite type follows by writing the structural morphism as an
immersion followed by projective space. -/
theorem varietyFiniteType (X : Variety k) : LocallyOfFiniteType X.toSpec := by
  obtain ⟨n, i, hi, _, he⟩ := X.quasiProjective
  have := isProper_projectiveSpaceOver n (Spec (CommRingCat.of k))
  rw [← he]
  infer_instance

theorem closedImage {X Y : Variety k} (f : X.S ⟶ Y.S) (hf : f ≫ Y.toSpec = X.toSpec)
    (x : X.S) (hx : IsClosed ({x} : Set X.S)) : IsClosed ({f x} : Set Y.S) := by
  have := varietyFiniteType Y
  have := LocallyOfFiniteType.jacobsonSpace Y.toSpec
  have : LocallyOfFiniteType (f ≫ Y.toSpec) := hf.symm ▸ varietyFiniteType X
  have := locallyOfFiniteType_of_comp f Y.toSpec
  exact f.closedPoints_subset_preimage_closedPoints hx

section
variable [Uncountable k]

private theorem integralOfCountableRank (E : Type u) [Field E] [Algebra k E]
    (hr : Module.rank k E ≤ ℵ₀) : Algebra.IsIntegral k E := by
  constructor
  intro x
  apply IsAlgebraic.isIntegral
  by_contra ht
  exact (aleph0_lt_mk (α := k)).not_ge
    ((Transcendental.linearIndependent_sub_inv (F := k) (x := x) ht).cardinal_le_rank.trans hr)

/-- Adjoin the inverses inside the fraction field. The residue field at
a maximal ideal has countable vector-space dimension over k, so cannot
contain a transcendental element. -/
theorem avoidElements (k : Type u) [Field k] [Uncountable k]
    {R : Type u} [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R]
    {ι : Type*} [Countable ι] (t : ι → R) (ht : ∀ i, t i ≠ 0) :
    ∃ x : PrimeSpectrum R, IsClosed ({x} : Set (PrimeSpectrum R)) ∧
      ∀ i, t i ∉ x.asIdeal := by
  let K := FractionRing R
  let f : R →ₐ[k] K := IsScalarTower.toAlgHom k R K
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := R)
  let T := f '' (s : Set R) ∪ Set.range (fun i => (f (t i))⁻¹)
  have hT : T.Countable := (s.countable_toSet.image f).union (Set.countable_range _)
  let A := Algebra.adjoin k T
  have hA : Module.rank k A ≤ ℵ₀ :=
    (Algebra.rank_adjoin_le T).trans (max_le (le_aleph0_iff_set_countable.mpr hT) le_rfl)
  have hmem (r : R) : f r ∈ A := by
    have h : Algebra.adjoin k (s : Set R) ≤ A.comap f :=
      Algebra.adjoin_le fun a ha => Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩)
    rw [hs] at h
    exact h (show r ∈ (⊤ : Subalgebra k R) from trivial)
  let g := f.codRestrict A hmem
  obtain ⟨M, hM⟩ := Ideal.exists_maximal A
  let := Ideal.Quotient.field M
  let q := Ideal.Quotient.mkₐ k M
  have hq : Module.rank k (A ⧸ M) ≤ ℵ₀ :=
    (LinearMap.rank_le_of_surjective q.toLinearMap (Ideal.Quotient.mk_surjective)).trans hA
  let p := q.comp g
  have hint : p.toRingHom.IsIntegral := by
    apply RingHom.IsIntegral.tower_top (algebraMap k R) p.toRingHom
    erw [p.comp_algebraMap, algebraMap_isIntegral_iff]
    exact integralOfCountableRank _ hq
  have hmax : (RingHom.ker p).IsMaximal :=
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal p.toRingHom hint ⊥
  refine ⟨⟨RingHom.ker p, hmax.isPrime⟩,
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr hmax, fun i hi => ?_⟩
  let b : A := ⟨(f (t i))⁻¹, Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)⟩
  have he : g (t i) * b = 1 := by
    apply Subtype.ext
    exact mul_inv_cancel₀ ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (ht i))
  have he' := congrArg q he
  rw [map_mul, map_one, show q (g (t i)) = 0 from hi, zero_mul] at he'
  exact zero_ne_one he'

/-- Work in a nonempty affine open. Each proper closed subset is contained
in the zero set of some nonzero function on this open. -/
theorem avoidClosedScheme {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Spec (.of k)) [LocallyOfFiniteType π] {ι : Type*} [Countable ι]
    (Z : ι → Set X) (hZ : ∀ i, IsClosed (Z i) ∧ Z i ≠ Set.univ)
    (O : X.Opens) (ho : (O : Set X).Nonempty) :
    ∃ x ∈ O, IsClosed ({x} : Set X) ∧ ∀ i, x ∉ Z i := by
  obtain ⟨x, hx⟩ := ho
  obtain ⟨U, hU, hxU, hUO⟩ := exists_isAffineOpen_mem_and_subset (U := O) hx
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  have := LocallyOfFiniteType.jacobsonSpace π
  let R := Γ(X, U)
  let j : Spec R ⟶ X := hU.fromSpec
  obtain ⟨φ, hφ : Spec.map φ = j ≫ π⟩ := Spec.homEquiv.symm.surjective (j ≫ π)
  have : LocallyOfFiniteType (Spec.map φ) := by rw [hφ]; infer_instance
  have hft : RingHom.FiniteType φ.hom := HasRingHomProperty.Spec_iff.mp ‹_›
  let : Algebra k R := φ.hom.toAlgebra
  have : Algebra.FiniteType k R := hft
  have hu : DenseRange j := by
    rw [DenseRange, show Set.range j = U from hU.range_fromSpec]
    exact U.isOpen.dense ⟨x, hxU⟩
  have hex (i : ι) : ∃ r : R, r ≠ 0 ∧ ∀ p : PrimeSpectrum R, j p ∈ Z i → r ∈ p.asIdeal := by
    obtain ⟨s, hs⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus (j ⁻¹' Z i)).mp
      ((hZ i).1.preimage j.continuous)
    have hns : ¬ Set.range j ⊆ Z i := by
      intro h
      exact (hZ i).2 (Set.eq_univ_of_forall fun y => closure_minimal h (hZ i).1 (hu y))
    obtain ⟨_, ⟨p, rfl⟩, hp⟩ := Set.not_subset.mp hns
    have hp' : (p : PrimeSpectrum R) ∉ PrimeSpectrum.zeroLocus s :=
      fun h => hp (hs.ge h)
    obtain ⟨r, hr, hnr⟩ := Set.not_subset.mp hp'
    refine ⟨r, fun he => hnr (he.symm ▸ zero_mem _), fun q hq => ?_⟩
    exact (show q ∈ PrimeSpectrum.zeroLocus s from hs.le hq) hr
  choose t ht htZ using hex
  obtain ⟨p, hp, hp'⟩ := avoidElements k t ht
  refine ⟨j p, hUO ?_, j.closedPoints_subset_preimage_closedPoints hp, fun i h => hp' i (htZ i p h)⟩
  exact hU.range_fromSpec.le ⟨p, rfl⟩

theorem avoidClosed {X : Variety k} {ι : Type*} [Countable ι]
    (Z : ι → Set X.S) (hZ : ∀ i, IsClosed (Z i) ∧ Z i ≠ Set.univ)
    (O : X.S.Opens) (ho : (O : Set X.S).Nonempty) :
    ∃ x ∈ O, IsClosed ({x} : Set X.S) ∧ ∀ i, x ∉ Z i := by
  have := varietyFiniteType X
  exact avoidClosedScheme X.toSpec Z hZ O ho

end
end BCHM.NR
