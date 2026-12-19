module

public import BCHM.Types.Bounded
import Mathlib.AlgebraicGeometry.OrderOfVanishing.Basic
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
/-! A germ on an integral variety is a unit if it is a unit in codimension one.
For a regular function this requires no normality hypothesis. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Bounded.Index

private theorem unit_of_ordFrac {R F : Type u} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [Ring.KrullDimLE 1 R] [Field F] [Algebra R F] [IsFractionRing R F]
    {x : R} (hx : x ≠ 0) (h : Ring.ordFrac R (algebraMap R F x) = 1) : IsUnit x := by
  have hx' : x ∈ nonZeroDivisors R := by simpa
  obtain ⟨n,hn⟩ := ENat.ne_top_iff_exists.mp (Ring.ord_ne_top hx')
  rw [Ring.ordFrac_eq_ord,Ring.ordMonoidWithZeroHom_eq_coe _ hx' hn.symm] at h
  have hn' : n = 0 := by
    have hh : Multiplicative.ofAdd (n : ℤ) = 1 := WithZero.coe_injective h
    simpa using congrArg Multiplicative.toAdd hh
  rw [hn',Nat.cast_zero] at hn
  exact Ideal.span_singleton_eq_top.mp (Ideal.Quotient.subsingleton_iff.mp
    (Module.length_eq_zero_iff.mp hn.symm))

theorem unit_of_orders {k : Type u} [Field k] {X : Variety k} {x : X.S} {V : X.S.Opens}
    (hx : x ∈ V) {a : X.S.presheaf.stalk x} (ha : a ≠ 0)
    (hz : ∀ Q : Prime X, Q.val ∈ V → x ∈ Q.locus →
      ord Q (algebraMap (X.S.presheaf.stalk x) X.S.functionField a) = 0) : IsUnit a := by
  obtain ⟨U,hU,s,hs⟩ := X.S.presheaf.exists_germ_eq a
  obtain ⟨W,hW,hxW,hw⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ U ⊓ V from ⟨hU,hx⟩)
  let i : W ⟶ U := homOfLE (fun _ hy => (hw hy).1)
  let r : Γ(X.S,W) := X.S.presheaf.map i.op s
  have hr : X.S.presheaf.germ W x hxW r = a := by
    simpa only [r,TopCat.Presheaf.germ_res_apply] using hs
  have hr' : r ≠ 0 := fun h => ha (by rw [← hr,h,map_zero])
  by_contra hn
  let xp := hW.primeIdealOf ⟨x,hxW⟩
  have hxr : r ∈ xp.asIdeal := by
    by_contra h
    exact hn (hr ▸ (X.S.mem_basicOpen r x hxW).mp
      ((hW.mem_basicOpen_iff_notMem_primeIdealOf ⟨x,hxW⟩ r).mpr h))
  obtain ⟨q,hq,hqle⟩ := Ideal.exists_minimalPrimes_le
    (show Ideal.span {r} ≤ xp.asIdeal from Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxr))
  have hqr : r ∈ q := hq.le (Ideal.subset_span (Set.mem_singleton _))
  have : q.IsPrime := hq.isPrime
  let e : Spec Γ(X.S,W) ⟶ X.S := hW.fromSpec
  let Q : Spec Γ(X.S,W) := ⟨q,hq.isPrime⟩
  have : Nonempty W := ⟨⟨x,hxW⟩⟩
  have : IsDomain Γ(X.S,W) := IsIntegral.component_integral W
  have : IsNoetherianRing Γ(X.S,W) := IsLocallyNoetherian.component_noetherian ⟨W,hW⟩
  have hqheight : q.height = 1 := le_antisymm
    (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hq)
    (Order.one_le_iff_ne_zero.mpr (Ideal.height_eq_zero_iff_eq_bot.not.mpr
      (fun heq => hr' (by simpa [heq] using hqr))))
  have hco : Order.coheight (e Q) = 1 := by
    rw [coheight_eq_of_isOpenImmersion e,← idealHeight_eq_coheight]
    exact hqheight
  let P : Prime X := ⟨e Q,hco⟩
  have hxP : x ∈ P.locus := by
    rw [Prime.locus,← specializes_iff_mem_closure]
    have hsp := ((PrimeSpectrum.le_iff_specializes Q xp).mp hqle).map e.continuous
    rwa [hW.fromSpec_primeIdealOf ⟨x,hxW⟩] at hsp
  have hpW : P.val ∈ W := hW.opensRange_fromSpec ▸ (show P.val ∈ e.opensRange from ⟨Q,rfl⟩)
  have heq := hW.basicOpen_fromSpec_app r
  rw [← Scheme.preimage_basicOpen] at heq
  apply (PrimeSpectrum.mem_basicOpen r Q).mp _ hqr
  rw [← heq]
  change P.val ∈ X.S.basicOpen r
  apply (X.S.mem_basicOpen r P.val hpW).mpr
  have ho := hz P (hw hpW).2 hxP
  rw [← hr,Scheme.algebraMap_germ_eq_germToFunctionField,
    ← Scheme.algebraMap_germ_eq_germToFunctionField _ hpW] at ho
  have hg := show X.S.presheaf.germ W P.val hpW r ≠ 0 from
    fun h => hr' ((germ_injective_of_isIntegral X.S P.val hpW) (h.trans (map_zero _).symm))
  have : Ring.KrullDimLE 1 (X.S.presheaf.stalk P.val) := krullDimLE_of_coheight_le P.property.le
  exact unit_of_ordFrac hg ((Scheme.ord_eq_iff P.property
    (Scheme.algebraMap_functionField_ne_zero hg)).mp ho)
end BCHM.Bounded.Index
end
