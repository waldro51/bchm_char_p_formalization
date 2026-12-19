module
public import BCHM.Session2.AdjunctionGeneric
import Mathlib.Tactic.Ring

/-! Lift a rational functional on the section image of a branch.
A dual-basis expansion modulo the prime produces a single field
multiplier. The indeterminacy of all lifts lies in the complementary
module. -/
@[expose] public noncomputable section
open Module
open scoped Classical
universe u
namespace BCHM.Adjunction.Duality
variable {S H A L F : Type u} [CommRing S] [IsDomain S] [Field H]
  [CommRing A] [IsDomain A] [Field L] [Field F] [Algebra S H] [IsFractionRing S H]
  [Algebra S A] [Algebra A L] [Algebra H L]
  [Algebra S L] [IsScalarTower S A L] [IsScalarTower S H L]

theorem liftFunctional [IsRegularRing S] [Module.Finite H L]
    (φ : L →ₗ[H] H) (hφ : ∃ t, φ t ≠ 0)
    (E : Submodule S L) [Module.Finite S E] [Module.IsReflexive S E]
    [IsLocalizedModule (nonZeroDivisors S) E.subtype]
    (hs : ∀ a : S, a ≠ 0 → IsSMulRegular E a)
    (Y : L) (ρ : A →+* F) (hY : ∀ a : A, ρ a = 0 → a • Y ∈ complementary S A φ)
    (I : Ideal A) [I.IsPrime] (hI : (I.under S).height ≤ 2)
    (v : E →+ F) (hm : ∀ x : E, ∀ a : A, ∃ z : E, z.val = a • x.val ∧ v z = ρ a * v x)
    (hl : ∀ x : E, ∃ b ∉ I, ∃ a : A, ρ a = ρ b * v x) :
    ∃ t ∉ I, ∃ η : L, ∀ x : E, ∃ r : A, ρ r = ρ t * v x ∧
      η*x.val - r • Y ∈ complementary S A φ := by
  obtain ⟨c,hc,ι,hι,e,w,he⟩ := decomposition E hs (I.under S) hI
  choose b hb a ha using fun i => hl (e i)
  let d := ∏ i, b i
  let t := d * algebraMap S A c
  have hd : d ∉ I := I.primeCompl.prod_mem (fun i _ => hb i)
  have ht : t ∉ I := I.primeCompl.mul_mem hd hc
  let l (i : ι) := (∏ j ∈ Finset.univ.erase i, b j) * a i
  have hl' (i) : ρ (l i) = ρ d * v (e i) := by
    unfold l d
    rw [map_mul,ha,← mul_assoc,← map_mul,
      Finset.prod_erase_mul _ _ (Finset.mem_univ _)]
  have hsmul (s : S) (x : E) : v (s • x) = ρ (algebraMap S A s) * v x := by
    obtain ⟨z,hz,hv⟩ := hm x (algebraMap S A s)
    rw [show s • x = z from Subtype.ext (by
      rw [hz,Submodule.coe_smul_of_tower,algebraMap_smul]),hv]
  let r (x : E) := ∑ i, (w i x) • l i
  have hr (x : E) : ρ (r x) = ρ t * v x := by
    have h' := congrArg v (he x)
    rw [hsmul,map_sum] at h'
    simp only [hsmul] at h'
    unfold r t
    rw [map_sum,map_mul,mul_assoc,h',Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def,map_mul,hl',mul_left_comm]
  choose a' ha' using fun i => fieldCoordinates E (w i) φ hφ
  let g (i : ι) := φ (l i • Y)
  let η := ∑ i, algebraMap H L (g i) * a' i
  have eq (x : E) : φ (η*x.val) = φ (r x • Y) := by
    unfold η r
    rw [Finset.sum_mul,map_sum,Finset.sum_smul,map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [mul_assoc,← Algebra.smul_def,map_smul,smul_eq_mul,ha',smul_assoc,← algebraMap_smul H,
      map_smul,smul_eq_mul,mul_comm]
  refine ⟨t,ht,η,fun x => ⟨r x,hr x,?_⟩⟩
  intro a
  obtain ⟨z,hz,hv⟩ := hm x a
  have heq : ρ (r z - a*r x) = 0 := by
    rw [map_sub,map_mul,hr,hr,hv,mul_left_comm,sub_self]
  have hmem := hY _ heq 1
  rw [map_one,mul_one,sub_smul,map_sub,← eq,hz,Algebra.smul_def a,
    Algebra.smul_def (a*r x),map_mul (algebraMap A L)] at hmem
  rw [sub_mul,map_sub,Algebra.smul_def (r x)]
  rw [mul_right_comm η,mul_assoc η,mul_right_comm (algebraMap A L (r x)),mul_comm _ (algebraMap A L a)]
  exact hmem

end BCHM.Adjunction.Duality
end
