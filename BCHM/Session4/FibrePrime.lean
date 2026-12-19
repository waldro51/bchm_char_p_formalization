module

public import BCHM.Session4.PointModel
public import BCHM.Session4.FibreHeight
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4
open BPF
variable {k : Type u} [Field k] {X W U : Variety k} {π : X.S ⟶ U.S} {L : Divisor X}

theorem fibrePrimeExceptional (hx : IsNormal X.S) (R : BPF.Quotient π L)
    (hy : 2 ≤ topologicalKrullDim R.Y.S)
    (a : Modification W X) (hw : IsNormal W.S) {Z : Divisor W}
    (hZ : IdealDivisor (R.I.comap a.f) Z)
    {E : Prime W} (he : 0 < Z E) :
    Exceptional a E ∧ a.f E.val ∈ R.I.support := by
  have hm : a.f E.val ∈ R.I.support := by
    have h : E.val ∈ support Z := Set.mem_iUnion₂.mpr
      ⟨E,Finsupp.mem_support_iff.mpr he.ne',subset_closure (Set.mem_singleton _)⟩
    rw [(idealSupport hw hZ).2,Scheme.IdealSheafData.support_comap] at h
    exact h
  refine ⟨fun hc => ?_,hm⟩
  let P : Prime X := ⟨_,hc⟩
  obtain ⟨Q,hQ⟩ := (R.a.primeOver hx P).exists
  have hQ' : Q.val ∈ (R.I.comap R.a.f).support := by
    rw [Scheme.IdealSheafData.support_comap]
    change R.a.f Q.val ∈ R.I.support
    rw [hQ]
    exact hm
  rw [R.fibre,Scheme.IdealSheafData.support_comap] at hQ'
  change R.b Q.val ∈ ((PointIdeal R).support : Set R.Y.S) at hQ'
  rw [PointIdeal,Scheme.IdealSheafData.coe_support_vanishingIdeal] at hQ'
  have heq : R.b Q.val = R.z := hQ'
  let q : (R.b ⁻¹ᵁ R.O).toScheme := ⟨Q.val,by change R.b Q.val ∈ R.O; rw [heq]; exact R.contains⟩
  have hq : Order.coheight q = 1 := (coheight_eq_of_isOpenImmersion
    (R.b ⁻¹ᵁ R.O).ι).symm.trans Q.property
  have := R.flat
  have hcodim : Order.coheight R.z ≤ 1 := by
    have ho : Order.coheight R.z = Order.coheight ((R.b ∣_ R.O) q) := by
      rw [← heq,← morphismRestrict_base_coe R.b R.O q]
      exact coheight_eq_of_isOpenImmersion R.O.ι
    rw [ho]
    simpa using flatCodimension (R.b ∣_ R.O) q 1 (by simpa using hq.le)
  have hzero : topologicalKrullDim (closure ({R.z} : Set R.Y.S)) = 0 := by
    rw [R.closed.closure_eq]
    exact topologicalKrullDim_eq_zero_of_subsingleton
  rw [dimensionAt R.Y R.z,hzero,zero_add] at hy
  have htwo : (2 : ℕ∞) ≤ Order.coheight R.z := WithBot.coe_le_coe.mp (by
    simpa using hy)
  exact (by decide : ¬ (2 : ℕ∞) ≤ 1) (htwo.trans hcodim)

end BCHM.Session4
end
end
