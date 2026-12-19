module
public import BCHM.Session2.AdjunctionGeneric
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.Localization.Integer
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring

/-! Common lower and upper bounds for a complementary module. -/
@[expose] public noncomputable section
open Module
open scoped Classical
universe u
namespace BCHM.Adjunction.Duality
variable {S H A L : Type u} [CommRing S] [IsDomain S] [Field H]
  [CommRing A] [IsDomain A] [Field L] [Algebra S H] [IsFractionRing S H]
  [Algebra S A] [Algebra A L] [Algebra H L]
  [Algebra S L] [IsScalarTower S A L] [IsScalarTower S H L]

include S A in
theorem fieldFinite [Module.Finite S A] [IsFractionRing A L] [FaithfulSMul S A] :
    Module.Finite H L := by
  let M := Algebra.algebraMapSubmonoid A (nonZeroDivisors S)
  have hm : M ≤ nonZeroDivisors A := by
    rintro a ⟨s,hs,rfl⟩
    exact mem_nonZeroDivisors_iff_ne_zero.mpr ((map_ne_zero_iff _
      (FaithfulSMul.algebraMap_injective S A)).mpr (mem_nonZeroDivisors_iff_ne_zero.mp hs))
  have hd (a : A) (ha : a ∈ nonZeroDivisors A) : ∃ t ∈ M, a ∣ t := by
    obtain ⟨s,hs,hs'⟩ := denominatorUnder S a (mem_nonZeroDivisors_iff_ne_zero.mp ha)
    exact ⟨_,⟨s,mem_nonZeroDivisors_iff_ne_zero.mpr hs,rfl⟩,hs'⟩
  have : IsLocalization M L :=
    (IsLocalization.iff_of_le_of_exists_dvd M (S := L) _ hm hd).mpr inferInstance
  exact Module.Finite.of_isLocalization S A (nonZeroDivisors S)

theorem complementaryNonzero [Module.Finite S A] (φ : L →ₗ[H] H) :
    ∃ z ∈ complementary S A φ, z ≠ 0 := by
  obtain ⟨m,g,hg⟩ := Module.Finite.exists_fin (R := S) (M := A)
  obtain ⟨s,hs⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors S) (fun i => φ (algebraMap A L (g i)))
  have hs0 : algebraMap S H s.val ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective S H)).mpr (mem_nonZeroDivisors_iff_ne_zero.mp s.property)
  refine ⟨algebraMap H L (algebraMap S H s.val),?_,(map_ne_zero _).mpr hs0⟩
  intro x
  rw [← Algebra.smul_def,map_smul,smul_eq_mul]
  have hx : x ∈ Submodule.span S (Set.range g) := by rw [hg];trivial
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨i,rfl⟩ := h
    obtain ⟨y,hy⟩ := hs i
    exact ⟨y,by simpa only [Algebra.smul_def] using hy⟩
  | zero => exact ⟨0,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    exact ⟨a+b,by rw [map_add,ha,hb,map_add,map_add,mul_add]⟩
  | smul r x _ hx =>
    obtain ⟨a,ha⟩ := hx
    refine ⟨r*a,?_⟩
    rw [map_mul,ha,Algebra.smul_def r,map_mul,← compatibility (H := H),
      ← Algebra.smul_def (algebraMap S H r),map_smul,smul_eq_mul,mul_left_comm]

theorem complementaryBounded [Module.Finite H L] [IsFractionRing A L]
    (φ : L →ₗ[H] H) (hφ : ∃ t, φ t ≠ 0) :
    ∃ d : A, d ≠ 0 ∧ ∀ z ∈ complementary S A φ,
      algebraMap A L d * z ∈ Set.range (algebraMap A L) := by
  let ι := Module.Free.ChooseBasisIndex H L
  let b : Basis ι H L := Module.Free.chooseBasis H L
  have : Fintype ι := Fintype.ofFinite _
  have hf (i : ι) : ∃ c : L, ∀ z : L, φ (c*z) = b.coord i z := by
    exact fieldDual (algebraMap H L) (RingHom.finite_algebraMap.mpr inferInstance)
      φ.toAddMonoidHom (b.coord i).toAddMonoidHom
      (fun x y => by change φ _ = _; rw [← Algebra.smul_def,map_smul,smul_eq_mul];rfl)
      (fun x y => by change b.coord i _ = _; rw [← Algebra.smul_def,map_smul,smul_eq_mul];rfl) hφ
  choose c hc using hf
  obtain ⟨s,hs⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors A) c
  obtain ⟨t,ht⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors A) (fun i => b i)
  choose u hu using hs
  choose v hv using ht
  refine ⟨t.val*s.val,mem_nonZeroDivisors_iff_ne_zero.mp (t*s).property,fun z hz => ?_⟩
  let d := algebraMap A L s.val * z
  have h (i) : b.coord i d ∈ Set.range (algebraMap S H) := by
    rw [← hc]
    have he : c i*d = z*algebraMap A L (u i) := by
      unfold d
      rw [hu,Algebra.smul_def]
      ring
    rw [he]
    exact hz _
  choose a ha using h
  refine ⟨∑ i, algebraMap S A (a i) * v i,?_⟩
  rw [map_sum,map_mul,mul_assoc,← show d = algebraMap A L s.val * z from rfl,← b.sum_repr d,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_mul,← compatibility (H := H),ha,hv,Algebra.smul_def,Algebra.smul_def]
  exact mul_left_comm _ _ _

end BCHM.Adjunction.Duality
end
