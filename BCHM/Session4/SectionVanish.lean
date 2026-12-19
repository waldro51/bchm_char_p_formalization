module

public import BCHM.Session4.ChartSystems
public import BCHM.Session1.BBSections
public import BCHM.Session1.BoundedHilbert
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.Session4
open Session1 BB Bounded.GrowthBound
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X : Variety k} {H : Divisor X} {s z : X.F} {U : X.S.Opens}

/-- Vanishing in a specified local trivialization is a linear condition,
including when the section is zero. -/
def vanish (X : Variety k) (x : X.S) (t : X.F) : Submodule k X.F where
  carrier := {z | ∃ a ∈ maximalIdeal (X.S.presheaf.stalk x),
    algebraMap _ X.S.functionField a = t*z}
  zero_mem' := ⟨0,Ideal.zero_mem _,by simp⟩
  add_mem' := by
    rintro y z ⟨a,ha,he⟩ ⟨b,hb,hf⟩
    exact ⟨a+b,Ideal.add_mem _ ha hb,by rw [map_add,he,hf,mul_add]⟩
  smul_mem' := by
    rintro c y ⟨a,ha,he⟩
    letI := stalkScalar X x
    refine ⟨algebraMap k _ c * a,Ideal.mul_mem_left _ _ ha,?_⟩
    rw [map_mul,he,show algebraMap (X.S.presheaf.stalk x) X.S.functionField
      (algebraMap k _ c) = algebraMap k X.F c from (stalkInclusion X x).commutes c,
      Algebra.smul_def,mul_left_comm]

theorem vanish_iff (hx : IsNormal X.S) {x : X.S} {t : X.F} (ht : LocalEquation H x t)
    (hz : IsSection H ⊤ 1 z) : z ∈ vanish X x t ↔ ¬ GeneratesAt H 1 z x := by
  constructor
  · rintro ⟨a,ha,he⟩ hg
    obtain ⟨b,hb,hb'⟩ := Bounded.Loss.gen_unit hx ht hg
    have e := IsFractionRing.injective _ X.S.functionField (he.trans hb'.symm)
    exact ha (e.symm ▸ hb)
  intro h
  obtain ⟨a,ha⟩ := Bounded.Pairing.section_germ hx ht hz
  exact ⟨a,fun hu => h (Bounded.Pairing.unit_generates ht a hu ha),ha⟩

theorem affineRepresentative (hx : IsNormal X.S) [Nonempty U] (hs : Chart H s U)
    (hz : IsSection H ⊤ 1 z) :
    ∃ a : Γ(X.S,U), X.S.germToFunctionField U a * s = z := by
  by_cases h0 : z = 0
  · exact ⟨0,by simp [h0]⟩
  have hh (P : Prime X) (hp : P.val ∈ U) : 0 ≤ ord P (z/s) := by
    obtain ⟨_,V,hv,h⟩ := (hs.2.2.2 P.val).mp hp
    have he := h P hv
    have hn := (unroundedSectionTest _ _ _ _ h0).mp hz P trivial
    rw [ord,Scheme.ord_div _ h0 hs.1,sub_nonneg]
    change ord P s ≤ ord P z
    exact_mod_cast (show (ord P s : ℝ) ≤ ord P z by linarith)
  obtain ⟨a,ha,_⟩ := regularInCodimensionOne hx U _ hh
  exact ⟨a,by rw [ha,div_mul_cancel₀ _ hs.1]⟩

theorem chartGeneration (hx : IsNormal X.S) [Nonempty U] (hs : Chart H s U)
    {a : Γ(X.S,U)} (he : X.S.germToFunctionField U a * s = z) (x : U) :
    GeneratesAt H 1 z x.val ↔ a ∉ (hs.2.2.1.primeIdealOf x).asIdeal := by
  rw [← hs.2.2.1.mem_basicOpen_iff_notMem_primeIdealOf,X.S.mem_basicOpen _ _ x.property]
  have hf : algebraMap _ X.S.functionField (X.S.presheaf.germ U x.val x.property a) = s⁻¹*z := by
    rw [X.S.algebraMap_germ_eq_germToFunctionField,← he,mul_left_comm,inv_mul_cancel₀ hs.1,mul_one]
  have ht := chartEquation hs x.property
  refine ⟨fun h => ?_,fun hu => Bounded.Pairing.unit_generates ht _ hu hf⟩
  obtain ⟨b,hb,hb'⟩ := Bounded.Loss.gen_unit hx ht h
  have e := IsFractionRing.injective _ X.S.functionField (hf.trans hb'.symm)
  exact e.symm ▸ hb

theorem affineZeroSet (hx : IsNormal X.S) [Nonempty U] (hs : Chart H s U)
    {a : Γ(X.S,U)} (he : X.S.germToFunctionField U a * s = z)
    {A : Divisor X} (hz : Principal (A-H) z)
    (hi : IsIrreducible (PrimeSpectrum.zeroLocus {a})) :
    IsIrreducible (support A ∩ (U : Set X.S)) := by
  let e := Scheme.homeoOfIso hs.2.2.1.isoSpec
  let g : PrimeSpectrum Γ(X.S,U) → X.S := fun p => (e.symm p).val
  have hg : Continuous g := continuous_subtypeVal.comp e.symm.continuous
  have hm (x : U) : e x ∈ PrimeSpectrum.zeroLocus {a} ↔ x.val ∈ support A := by
    rw [← not_iff_not, generationLocus hz,chartGeneration hx hs he x]
    exact not_congr Set.singleton_subset_iff
  have h : g '' PrimeSpectrum.zeroLocus {a} = support A ∩ (U : Set X.S) := by
    ext x
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨(hm (e.symm p)).mp (by exact (congrArg (fun p : PrimeSpectrum Γ(X.S,U) => p ∈ PrimeSpectrum.zeroLocus {a}) (e.apply_symm_apply p)).mpr hp),(e.symm p).property⟩
    · rintro ⟨h,hx⟩
      exact ⟨e ⟨x,hx⟩,(hm ⟨x,hx⟩).mpr h,congrArg (fun q : U => q.val) (e.symm_apply_apply ⟨x,hx⟩)⟩
  rw [← h]
  exact hi.image g hg.continuousOn

end BCHM.Session4
end
