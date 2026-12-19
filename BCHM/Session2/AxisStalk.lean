module
import BCHM.Session3.ParameterForms

public import BCHM.Session2.Residues
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic

/-! Two functions on two prime divisors can be joined after Frobenius
when they agree at the generic points of the reduced intersection. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Axis
variable {k : Type u} [Field k] {X : Variety k} {x y z : X.S}

abbrev atPrime (h : y ⤳ x) : PrimeSpectrum (X.S.presheaf.stalk x) :=
  Spec.map (X.S.presheaf.stalkSpecializes h) (IsLocalRing.closedPoint _)

theorem atPoint (h : y ⤳ x) : X.S.fromSpecStalk x (atPrime h) = y := by
  change (Spec.map (X.S.presheaf.stalkSpecializes h) ≫ X.S.fromSpecStalk x)
    (IsLocalRing.closedPoint _) = y
  rw [Scheme.SpecMap_stalkSpecializes_fromSpecStalk,Scheme.fromSpecStalk_closedPoint]

theorem order (h : y ⤳ x) (h' : z ⤳ x) :
    (atPrime h).asIdeal ≤ (atPrime h').asIdeal ↔ y ⤳ z := by
  rw [PrimeSpectrum.asIdeal_le_asIdeal,PrimeSpectrum.le_iff_specializes]
  have hc := (X.S.fromSpecStalk x).isEmbedding.isInducing.specializes_iff
    (x := atPrime h) (y := atPrime h')
  rwa [atPoint,atPoint,iff_comm] at hc

theorem congruence (h : y ⤳ x) (h' : z ⤳ x) (w : X.S.presheaf.stalk x)
    (hw : ∀ u : X.S, ∀ hu : u ⤳ x, y ⤳ u → z ⤳ u →
      (∀ v : X.S, v ⤳ u → y ⤳ v → z ⤳ v → v = u) → w ∈ (atPrime hu).asIdeal) :
    w ∈ ((atPrime h).asIdeal ⊔ (atPrime h').asIdeal).radical := by
  rw [Ideal.radical_eq_sInf,Ideal.mem_sInf]
  rintro I ⟨hi,hi'⟩
  obtain ⟨J,hJ,hji⟩ := Ideal.exists_minimalPrimes_le hi
  have hj : J.IsPrime := hJ.1.1
  let u := X.S.fromSpecStalk x ⟨J,hj⟩
  have hu : u ⤳ x := Scheme.range_fromSpecStalk.subset ⟨_,rfl⟩
  have he : (atPrime hu).asIdeal = J := by
    have hh : atPrime hu = ⟨J,hj⟩ := (X.S.fromSpecStalk x).isEmbedding.injective (atPoint hu)
    exact congrArg PrimeSpectrum.asIdeal hh
  have hub : (atPrime h).asIdeal ⊔ (atPrime h').asIdeal ≤ (atPrime hu).asIdeal :=
    he.symm ▸ hJ.1.2
  apply hji
  rw [← he]
  apply hw u hu ((order h hu).mp (le_sup_left.trans hub))
    ((order h' hu).mp (le_sup_right.trans hub))
  intro v hv hv₁ hv₂
  have hv' := hv.trans hu
  have hle : (atPrime hv').asIdeal ≤ J := he ▸ (order hv' hu).mpr hv
  have hge : J ≤ (atPrime hv').asIdeal :=
    hJ.2 ⟨(atPrime hv').isPrime, sup_le ((order h hv').mpr hv₁) ((order h' hv').mpr hv₂)⟩ hle
  exact (hv.antisymm ((order hu hv').mp (he.symm ▸ hge))).eq

theorem glue {p : ℕ} [CharP k p] (hp : p.Prime) (h : y ⤳ x) (h' : z ⤳ x)
    (a b : X.S.presheaf.stalk x)
    (hw : ∀ u : X.S, ∀ hu : u ⤳ x, y ⤳ u → z ⤳ u →
      (∀ v : X.S, v ⤳ u → y ⤳ v → z ⤳ v → v = u) → a-b ∈ (atPrime hu).asIdeal) :
    ∃ (e : ℕ) (t : X.S.presheaf.stalk x),
      t-a^(p^e) ∈ (atPrime h).asIdeal ∧ t-b^(p^e) ∈ (atPrime h').asIdeal := by
  have : Fact p.Prime := ⟨hp⟩
  let := X.stalkScalars x
  have : CharP (X.S.presheaf.stalk x) p := CharP.of_ringHom_of_ne_zero
    (algebraMap k (X.S.presheaf.stalk x)) p hp.ne_zero
  obtain ⟨m,hm⟩ := Ideal.mem_radical_iff.mp (congruence h h' (a-b) hw)
  have hpow := Ideal.pow_mem_of_pow_mem _ hm (Nat.lt_pow_self hp.one_lt (n := m)).le
  rw [sub_pow_char_pow] at hpow
  obtain ⟨s,hs,t,ht,he⟩ := Submodule.mem_sup.mp hpow
  refine ⟨m,a^(p^m)-s,by simpa using (atPrime h).asIdeal.neg_mem hs,?_⟩
  rw [show a^(p^m)-s-b^(p^m) = t by linear_combination -he]
  exact ht

theorem specializeVal (h : y ⤳ x) (r : X.S.presheaf.stalk x) :
    algebraMap (X.S.presheaf.stalk y) X.S.functionField (X.S.presheaf.stalkSpecializes h r) =
      algebraMap (X.S.presheaf.stalk x) X.S.functionField r := by
  exact X.S.presheaf.stalkSpecializes_comp_apply (genericPoint_specializes y) h r

end BCHM.Comparison.Axis
end
