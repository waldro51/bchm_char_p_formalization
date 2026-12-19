module

public import BCHM.Basic
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg
import StacksFrontier.AlgebraicGeometry.FunctionField.DominantMap
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.FieldTheory.KaehlerDifferential.CartierEquality
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! The dimension of the canonical line and change of rational frame. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM
variable {k : Type u} [Field k] {X : Variety k}

theorem Variety.locallyFiniteType (X : Variety k) : LocallyOfFiniteType X.toSpec := by
  obtain ⟨n, i, hi, _, he⟩ := X.quasiProjective
  have := isProper_projectiveSpaceOver n (Spec (CommRingCat.of k))
  rw [← he]
  infer_instance

theorem Variety.genericDimension (X : Variety k) :
    letI := X.scalars
    Algebra.EssFiniteType k X.F ∧
      topologicalKrullDim X.S = (Cardinal.toNat (Algebra.trdeg k X.F) : WithBot ℕ∞) := by
  let := X.scalars
  have := X.locallyFiniteType
  let η := genericPoint X.S
  let : Algebra k (X.S.residueField η) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop ≫ X.S.Γevaluation η).hom.toAlgebra
  let e : X.F ≃ₐ[k] X.S.residueField η :=
    AlgEquiv.ofCommutes (genericResidueEquiv X.S) (fun _ => rfl)
  have : Algebra.EssFiniteType k X.F :=
    (Algebra.EssFiniteType.iff_of_algEquiv e).mpr (residueField_essFiniteType k X.toSpec η)
  refine ⟨this, ?_⟩
  have hd := topologicalKrullDim_eq_trdeg_residueField k X.S X.toSpec η (genericPoint_spec X.S)
  rw [← e.trdeg_eq] at hd
  rw [hd, Cardinal.toENat_eq_natCast.mpr
    (Cardinal.cast_toNat_of_lt_aleph0 (trdeg_lt_aleph0 k X.F)).symm]
  rfl

theorem Variety.differentialDimension [PerfectField k] (X : Variety k) :
    letI := X.scalars
    FiniteDimensional X.F (KaehlerDifferential k X.F) ∧
      topologicalKrullDim X.S = (Module.finrank X.F (KaehlerDifferential k X.F) : WithBot ℕ∞) := by
  let := X.scalars
  obtain ⟨hft, hd⟩ := X.genericDimension
  have : Algebra.FormallySmooth k X.F := Algebra.formallySmooth_of_perfectField _ _
  have h0 : Module.finrank X.F (Algebra.H1Cotangent k X.F) = 0 :=
    Module.finrank_zero_of_subsingleton
  obtain ⟨hΩ, _, h⟩ := trdeg_eq_finrank_kaehlerDifferential_sub_finrank_h1Cotangent k X.F
  rw [h0, Nat.cast_zero, sub_zero] at h
  exact ⟨hΩ, by rwa [← Int.ofNat_inj.mp h]⟩

theorem Variety.topLine [PerfectField k] (X : Variety k) (n : ℕ)
    (hn : topologicalKrullDim X.S = n) :
    letI := X.scalars
    Module.finrank X.F (⋀[X.F]^n (KaehlerDifferential k X.F)) = 1 := by
  let := X.scalars
  obtain ⟨h, hd⟩ := X.differentialDimension
  have he : Module.finrank X.F (KaehlerDifferential k X.F) = n := by
    exact_mod_cast hd.symm.trans hn
  rw [exteriorPower.finrank_eq, he, Nat.choose_self]

section
variable {n : ℕ}
local instance scalars (X : Variety k) : Algebra k X.F := X.scalars

/-- Possible orders of the determinants of regular differentials relative to a
rational frame, exactly as in the definition of the frozen canonical divisor. -/
def frameOrders (P : Prime X) (ω : ⋀[X.F]^n (KaehlerDifferential k X.F)) : Set ℤ :=
  {z | ∃ (t : Fin n → X.F) (f : X.F),
    (∀ i, t i ∈ Set.range (algebraMap (X.S.presheaf.stalk P.val) X.S.functionField)) ∧
    f ≠ 0 ∧ exteriorPower.ιMulti X.F n (fun i => KaehlerDifferential.D k X.F (t i)) =
      f • ω ∧ z = ord P f}

theorem frameOrders_smul (P : Prime X) (ω : ⋀[X.F]^n (KaehlerDifferential k X.F))
    (f : X.F) (hf : f ≠ 0) (z : ℤ) :
    z ∈ frameOrders P (f • ω) ↔ z + ord P f ∈ frameOrders P ω := by
  constructor
  · rintro ⟨t, g, ht, hg, he, rfl⟩
    exact ⟨t, g*f, ht, mul_ne_zero hg hf, by rw [he, smul_smul],
      (Scheme.ord_mul hg hf).symm⟩
  · rintro ⟨t, g, ht, hg, he, hz⟩
    refine ⟨t, g/f, ht, div_ne_zero hg hf, by rw [he, smul_smul, div_mul_cancel₀ _ hf], ?_⟩
    rw [ord, Scheme.ord_div _ hg hf]
    exact eq_sub_of_add_eq hz

theorem frameLeast_smul (P : Prime X) (ω : ⋀[X.F]^n (KaehlerDifferential k X.F))
    (f : X.F) (hf : f ≠ 0) {m : ℤ} (hm : IsLeast (frameOrders P ω) m) :
    IsLeast (frameOrders P (f • ω)) (m - ord P f) := by
  refine ⟨(frameOrders_smul P ω f hf _).mpr (by simpa using hm.1), ?_⟩
  exact fun z hz => sub_le_iff_le_add.mpr (hm.2 ((frameOrders_smul P ω f hf _).mp hz))

theorem IsCanonical.changeFrame {K D : Divisor X} (hk : IsCanonical K)
    {f : X.F} (h : Principal D f) : IsCanonical (K+D) := by
  obtain ⟨n, hn, ω, hω, hs⟩ := hk
  refine ⟨n, hn, f • ω, smul_ne_zero h.1 hω, fun P => ?_⟩
  obtain ⟨m, hm, he⟩ := hs P
  refine ⟨m + ord P f, by simp [hm, h.2], ?_⟩
  rw [neg_add, ← sub_eq_add_neg]
  exact frameLeast_smul P ω f h.1 he

theorem canonicalRatio [PerfectField k] (K L : Divisor X)
    (hk : IsCanonical K) (hl : IsCanonical L) : LinEq K L := by
  obtain ⟨n, hn, ω, hω, hs⟩ := hk
  obtain ⟨m, hm, ν, hν, ht⟩ := hl
  obtain rfl : n = m := by exact_mod_cast hn.symm.trans hm
  obtain ⟨f, rfl⟩ := exists_smul_eq_of_finrank_eq_one (X.topLine n hn) hν ω
  have hf : f ≠ 0 := fun e => hω (by simp [e])
  refine ⟨f, hf, fun P => ?_⟩
  obtain ⟨i, hi, hi'⟩ := hs P
  obtain ⟨j, hj, hj'⟩ := ht P
  have e : -i = -j - ord P f := IsLeast.unique hi' (frameLeast_smul P ν f hf hj')
  rw [Finsupp.sub_apply, hi, hj, ← Int.cast_sub]
  exact congrArg (Int.cast : ℤ → ℝ) (by omega)
end

end BCHM
end
