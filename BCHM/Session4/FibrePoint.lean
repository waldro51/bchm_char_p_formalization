module

public import BCHM.Session4.FibreScalars
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.Session4.Fibre
variable {k R : Type u} [Field k] [CommRing R]

/-- Keep a countable collection of evaluations fixed, and replace the
remaining coordinates by those of a closed point. -/
theorem closedMap (k : Type u) [Field k] [IsAlgClosed k] [Uncountable k] [Algebra k R]
    [Algebra.FiniteType k R] {E : Type u} [Field E] (f : R →+* E)
    (Z : Set R) (hZ : Z.Countable) :
    ∃ (L : Type u) (_ : Field L) (e : E →+* L) (g : R →+* L),
      (RingHom.ker g).IsMaximal ∧ ∀ z ∈ Z, g z = e (f z) := by
  obtain ⟨A,hA,hAZ⟩ := countableRing Z hZ
  have : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  obtain ⟨M,hM,_,h⟩ := specialize k (RingHom.ker f) A
  letI := Ideal.Quotient.field M
  let q := Ideal.Quotient.mk M
  have hk (a : A) : f a = 0 ↔ q a = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem, h a,RingHom.mem_ker]
  obtain ⟨L,_,e,b,hb⟩ := jointField (f.comp A.subtype) (q.comp A.subtype) hk
  refine ⟨L,inferInstance,e,b.comp q,?_,fun z hz => (hb ⟨z,hAZ hz⟩).symm⟩
  rwa [← RingHom.comap_ker,(RingHom.injective_iff_ker_eq_bot _).mp b.injective,
    ← RingHom.ker_eq_comap_bot,Ideal.mk_ker]

variable {S B : Scheme.{u}}
def scalar (b : B ⟶ Spec (.of k)) (U : B.Opens) : CommRingCat.of k ⟶ Γ(B,U) :=
  (Scheme.ΓSpecIso _).inv ≫ b.appLE ⊤ U (by simp)
abbrev algebra (b : B ⟶ Spec (.of k)) (U : B.Opens) : Algebra k Γ(B,U) :=
  (scalar b U).hom.toAlgebra

theorem finiteType (b : B ⟶ Spec (.of k)) [LocallyOfFiniteType b]
    {U : B.Opens} (hU : IsAffineOpen U) :
    letI := algebra b U
    Algebra.FiniteType k Γ(B,U) := by
  let e := (Scheme.ΓSpecIso (CommRingCat.of k)).inv
  have he : e.hom.FiniteType := .of_surjective _ (ConcreteCategory.bijective_of_isIso e).2
  exact (b.finiteType_appLE (isAffineOpen_top _) hU (by simp)).comp he

theorem scalar_comp (b : B ⟶ Spec (.of k)) (π : S ⟶ B) {U : B.Opens}
    {V : S.Opens} (h : V ≤ π ⁻¹ᵁ U) :
    scalar b U ≫ π.appLE U V h = scalar (π ≫ b) V := by
  unfold scalar
  rw [Category.assoc,Scheme.Hom.appLE_comp_appLE]

theorem scalar_res (b : B ⟶ Spec (.of k)) {V W : B.Opens} (h : W ≤ V) :
    scalar b V ≫ B.presheaf.map (homOfLE h).op = scalar b W := by
  simp [scalar]

/-- A large common field lets us compare the original point with a
closed point, fixing any specified countable subset on an affine chart. -/
theorem comparePoint [IsAlgClosed k] [Uncountable k] (b : B ⟶ Spec (.of k)) [LocallyOfFiniteType b]
    {U : B.Opens} (hU : IsAffineOpen U) (y : B) (hy : y ∈ U)
    (Z : Set Γ(B,U)) (hZ : Z.Countable) :
    ∃ (L : Type u) (_ : Field L) (e : B.residueField y ⟶ CommRingCat.of L)
      (a g : Γ(B,U) ⟶ CommRingCat.of L),
      Spec.map a ≫ hU.fromSpec = Spec.map e ≫ B.fromSpecResidueField y ∧
      IsClosed ({(Spec.map g ≫ hU.fromSpec) (closedPoint L)} : Set B) ∧
      ∀ z ∈ Z, g z = a z := by
  letI := algebra b U
  have := finiteType b hU
  have hr : Set.range (B.fromSpecResidueField y) ⊆ Set.range hU.fromSpec := by
    rw [Scheme.range_fromSpecResidueField,hU.range_fromSpec]
    exact Set.singleton_subset_iff.mpr hy
  let t := IsOpenImmersion.lift hU.fromSpec (B.fromSpecResidueField y) hr
  obtain ⟨f,hf : Spec.map f = t⟩ := Spec.homEquiv.symm.surjective t
  obtain ⟨L,_,e,g,hg,he⟩ := closedMap k f.hom Z hZ
  refine ⟨L,inferInstance,CommRingCat.ofHom e,f ≫ CommRingCat.ofHom e,CommRingCat.ofHom g,
    ?_,?_,he⟩
  · erw [Spec.map_comp,Category.assoc,hf,IsOpenImmersion.lift_fac]
  have := LocallyOfFiniteType.jacobsonSpace b
  apply hU.fromSpec.closedPoints_subset_preimage_closedPoints
  apply (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr
  change (Ideal.comap g (closedPoint L).asIdeal).IsMaximal
  rw [show (closedPoint L).asIdeal = ⊥ from IsLocalRing.maximalIdeal_eq_bot]
  exact hg

end BCHM.Session4.Fibre
end
