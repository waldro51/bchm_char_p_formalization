module

public import BCHM.Session5.Avoid
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import StacksFrontier.RingTheory.Ideal.FinitePrimeAvoidance

/-! A prime through a closed point missing finitely many other generic
points. Work in a single affine neighbourhood of the finite set. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NR.Cut
variable {k : Type u} [Field k] {X : Variety k}

theorem avoid {x : X.S} (hc : IsClosed ({x} : Set X.S)) {ι : Type*} [Finite ι]
    [Nonempty ι] (z : ι → X.S) (hz : ∀ i, z i ≠ x)
    {V : X.S.Opens} (hV : IsAffineOpen V) (hx : x ∈ V) (hv : ∀ i, z i ∈ V) :
    ∃ y : X.S, Order.coheight y = 1 ∧ y ⤳ x ∧ ∀ i, ¬ y ⤳ z i := by
  have : Nonempty V := ⟨⟨x,hx⟩⟩
  have : IsDomain Γ(X.S,V) := IsIntegral.component_integral V
  have : IsNoetherianRing Γ(X.S,V) := IsLocallyNoetherian.component_noetherian ⟨V,hV⟩
  let m := hV.primeIdealOf ⟨x,hx⟩
  let p := fun i => hV.primeIdealOf ⟨z i,hv i⟩
  have hm : m.asIdeal.IsMaximal := hV.primeIdealOf_isMaximal_of_isClosed _ hc
  have he (i) : hV.fromSpec (p i) = z i := hV.fromSpec_primeIdealOf _
  have he' : hV.fromSpec m = x := hV.fromSpec_primeIdealOf _
  have hne (i) : ¬ m.asIdeal ≤ (p i).asIdeal := by
    intro h
    have h' : m = p i := PrimeSpectrum.ext (hm.eq_of_le (p i).isPrime.ne_top h)
    exact hz i ((he i).symm.trans ((congrArg hV.fromSpec h'.symm).trans he'))
  obtain ⟨a,ha,ha'⟩ := exists_mem_forall_notMem_of_forall_not_le
    (Set.finite_range fun i => (p i).asIdeal) (by rintro _ ⟨i,rfl⟩; exact (p i).isPrime)
    (I := m.asIdeal) (by rintro _ ⟨i,rfl⟩; exact hne i)
  obtain ⟨q,hq,hqm⟩ := Ideal.exists_minimalPrimes_le (m.asIdeal.span_singleton_le_iff_mem.mpr ha)
  have hqa : a ∈ q := hq.le (Ideal.subset_span (Set.mem_singleton _))
  have : q.IsPrime := hq.isPrime
  have hq0 : q ≠ ⊥ := by
    intro h
    let i := Classical.arbitrary ι
    exact ha' _ (Set.mem_range_self i) ((show q ≤ (p i).asIdeal by rw [h]; exact bot_le) hqa)
  let P : Spec Γ(X.S,V) := ⟨q,hq.isPrime⟩
  refine ⟨hV.fromSpec P,?_,?_,fun i hs => ?_⟩
  · refine (coheight_eq_of_isOpenImmersion hV.fromSpec (x := P)).trans
      ((idealHeight_eq_coheight Γ(X.S,V) P).symm.trans ?_)
    change q.height = 1
    exact le_antisymm (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hq)
      (Order.one_le_iff_ne_zero.mpr (Ideal.height_eq_zero_iff_eq_bot.not.mpr hq0))
  · exact he' ▸ ((PrimeSpectrum.le_iff_specializes P m).mp hqm).map hV.fromSpec.continuous
  have hle : q ≤ (p i).asIdeal := (PrimeSpectrum.le_iff_specializes P (p i)).mpr
    (hV.fromSpec.isOpenEmbedding.isInducing.specializes_iff.mp ((he i).symm ▸ hs))
  exact ha' _ (Set.mem_range_self i) (hle hqa)

end BCHM.NR.Cut
end
