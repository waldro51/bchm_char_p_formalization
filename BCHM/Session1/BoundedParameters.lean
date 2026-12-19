module

public import BCHM.Session1.BoundedPowers
public import BCHM.Session1.BoundedSemilinear
import Mathlib.RingTheory.Nakayama
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-! Nakayama's lemma for the graph of a finitely generated field extension. -/

@[expose] public section
noncomputable section
open scoped Classical TensorProduct
universe u
namespace BCHM.Bounded.Powers
variable {k F L A : Type u} [Field k] [Field F] [Field L] [CommRing A]
    [Algebra k F] [Algebra k L] {p b : ℕ}

theorem graph_local (ι : F ⊗[k] L →+* A) (ρ : A →+* F)
    (hinj : Function.Injective ι) (hu : ∀ s, ρ (ι s) ≠ 0 → IsUnit (ι s))
    (h : ∀ a : A, ∃ z s, ρ (ι s) ≠ 0 ∧ a * ι s = ι z)
    [Algebra.EssFiniteType k L] : IsLocalRing A ∧ IsNoetherianRing A := by
  let R := F ⊗[k] L
  let : Algebra R A := ι.toAlgebra
  let P := RingHom.ker (ρ.comp ι)
  have : P.IsPrime := RingHom.ker_isPrime _
  have : IsLocalization.AtPrime A P := by
    apply (isLocalization_iff P.primeCompl A).mpr
    refine ⟨fun s => hu _ s.property,fun a => ?_,fun {x y} he => ⟨1,by rw [hinj he]⟩⟩
    obtain ⟨z,s,hs,hz⟩ := h a
    exact ⟨⟨z,s,hs⟩,hz⟩
  exact ⟨IsLocalization.AtPrime.isLocalRing A P,IsLocalization.isNoetherianRing P.primeCompl A
    (Algebra.EssFiniteType.isNoetherianRing F (F ⊗[k] L))⟩

theorem graph_kernel [CharP k p] (hp : p.Prime)
    [IsLocalRing A] [IsNoetherianRing A]
    (l : F →+* A) (u : L →+* A) (ι : F ⊗[k] L →+* A) (ρ : A →+* F)
    (hι : ∀ x y, ι (x ⊗ₜ[k] y) = l x * u y) (hl : ∀ x, ρ (l x) = x)
    (hu : ∀ s, ρ (ι s) ≠ 0 → IsUnit (ι s))
    (h : ∀ a : A, ∃ z s, ρ (ι s) ≠ 0 ∧ a * ι s = ι z)
    (t : Fin b → L) (ht : Basis t p) :
    Ideal.span (Set.range fun i => u (t i) - l (ρ (u (t i)))) = RingHom.ker ρ := by
  let : Fact p.Prime := ⟨hp⟩
  have : CharP A p := CharP.of_ringHom_of_ne_zero (u.comp (algebraMap k L)) p hp.ne_zero
  let m := RingHom.ker ρ
  let I := Ideal.span (Set.range fun i => u (t i) - l (ρ (u (t i))))
  let J := I ⊔ m * m
  let π := Ideal.Quotient.mk J
  have he (i) : π (u (t i)) = π (l (ρ (u (t i)))) :=
    Ideal.Quotient.eq.mpr (Submodule.mem_sup_left (Ideal.subset_span (Set.mem_range_self i)))
  have hq (a : A) : π (a^p) = π ((l (ρ a))^p) := by
    apply Ideal.Quotient.eq.mpr
    rw [← sub_pow_char]
    apply Submodule.mem_sup_right
    rw [← sq]
    exact Ideal.pow_le_pow_right hp.two_le (Ideal.pow_mem_pow (show a - l (ρ a) ∈ m by
      rw [RingHom.mem_ker,map_sub,hl,sub_self]) _)
  have hy (y : L) : π (u y) = π (l (ρ (u y))) := by
    obtain ⟨c,hc⟩ := (ht y).exists
    rw [hc,expansion]
    simp only [monomial,map_sum,map_prod,map_mul,map_pow]
    have hq' (a : A) : π a ^ p = π (l (ρ a)) ^ p := by simpa only [map_pow] using hq a
    exact Finset.sum_congr rfl fun i _ => congrArg₂ (· * ·) (hq' _) (by simp only [he])
  have hz (z : F ⊗[k] L) : π (ι z) = π (l (ρ (ι z))) := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add,map_add]
    | tmul x y => rw [hι,map_mul π,map_mul ρ,hl,map_mul l,map_mul π,hy]
  have hm : m = IsLocalRing.maximalIdeal A :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective ρ (fun y => ⟨l y,hl y⟩))
  refine le_antisymm (Ideal.span_le.mpr ?_) ?_
  · rintro _ ⟨i,rfl⟩
    apply RingHom.mem_ker.mpr
    rw [map_sub,hl,sub_self]
  · apply Submodule.le_of_le_smul_of_le_jacobson (I := m) (IsNoetherian.noetherian _)
      (by rw [IsLocalRing.ringJacobson_eq_maximalIdeal,hm])
    intro a ha
    obtain ⟨z,s,hs,he⟩ := h a
    apply Ideal.Quotient.eq_zero_iff_mem (I := J) |>.mp
    apply ((hu _ hs).map π).mul_right_cancel
    rw [zero_mul,← map_mul,he,hz,← he,map_mul ρ,RingHom.mem_ker.mp ha,zero_mul,map_zero,map_zero]

end BCHM.Bounded.Powers
