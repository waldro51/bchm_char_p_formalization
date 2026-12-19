module

public import BCHM.Session4.Nilpotent
import StacksFrontier.AlgebraicGeometry.Cohomology.Coherent.IdealPowerAnnihilation
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Stacks.Frobenius
open scoped Classical
universe u
namespace BCHM.BPF
variable {S T : Scheme.{u}} {p : ℕ} [Fact p.Prime]

private theorem subPower [Fact p.Prime] {R : Type u} [CommRing R]
    (hp : (p : R) = 0) (e : ℕ) (a b : R) :
    (a-b)^(p^e) = a^(p^e)-b^(p^e) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ,pow_mul,ih,pow_mul,pow_mul]
    simpa only [primePowerEndomorphism_apply] using
      map_sub (primePowerEndomorphism R p hp) (a^(p^e)) (b^(p^e))

/-- Equality after pullback by a surjective quasicompact map upgrades
to equality on the whole scheme after one exponent valid on every open. -/
theorem equalityPower [IsLocallyNoetherian S] [CompactSpace S]
    (hb : IsInCharacteristic S p) (i : T ⟶ S) [QuasiCompact i]
    (hs : Function.Surjective i) :
    ∃ e : ℕ, ∀ (V : S.Opens) (a b : Γ(S,V)), i.app V a = i.app V b →
      a^(p^e) = b^(p^e) := by
  have hle : i.ker ≤ (⊥ : S.IdealSheafData).radical := by
    rw [Scheme.IdealSheafData.radical_bot,← Scheme.IdealSheafData.vanishingIdeal_top,
      ← Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal]
    exact fun x _ => i.range_subset_ker_support (hs x)
  obtain ⟨e,he⟩ := Scheme.IdealSheafData.exists_pow_le_of_le_radical hle
  refine ⟨e,fun V a b h => ?_⟩
  rw [← sub_eq_zero,← subPower (cast_eq_zero_of_isInCharacteristic hb V)]
  apply TopCat.Presheaf.section_ext S.sheaf
  intro x hx
  obtain ⟨W,⟨U,hU,rfl⟩,hxU,hUV⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open hx V.isOpen
  let f := S.presheaf.map (homOfLE (show U ≤ V from hUV)).op
  have ht : f (a-b) ∈ i.ker.ideal ⟨U,hU⟩ := by
    rw [Scheme.Hom.ker_apply i]
    change i.app U (f (a-b)) = 0
    have hz : i.app V (a-b) = 0 := by rw [map_sub,h,sub_self]
    unfold f
    rw [← CommRingCat.comp_apply,i.naturality,CommRingCat.comp_apply,hz,map_zero]
  have hz : f (a-b)^e = 0 := he ⟨U,hU⟩ (Ideal.pow_mem_pow ht e)
  have hz' : f ((a-b)^(p^e)) = 0 := by
    rw [map_pow]
    exact pow_eq_zero_of_le (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le hz
  have hcomp := congrArg (S.presheaf.germ U x hxU) hz'
  rw [map_zero] at hcomp
  unfold f at hcomp
  rw [TopCat.Presheaf.germ_res_apply] at hcomp
  rwa [map_zero]

end BCHM.BPF
end
