module
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Ring.Fin
import Mathlib.Tactic.Ring

/-! Frobenius expansions in a local ring.  When the differentials of the
coordinates span, adjoining them to the q-th powers gives an unramified
extension with purely inseparable residue fields. Nakayama gives equality.
We keep the actual coefficients, including the top one after translation. -/

@[expose] public noncomputable section
open KaehlerDifferential IsLocalRing
open scoped Classical
universe u
namespace BCHM.Dilution

variable {k R : Type u} [Field k] [CommRing R] {n p q : ℕ}

private theorem inversePower (u : Rˣ) (hq : 0 < q) :
    (↑u : R) ^ (q-1) * (↑u⁻¹ : R) ^ q = (↑u⁻¹ : R) := by
  conv => lhs; rhs; rw [← Nat.sub_add_cancel hq, pow_succ]
  rw [← mul_assoc, ← mul_pow,Units.mul_inv,one_pow,one_mul]

private theorem finitePower [Algebra k R] [Algebra.EssFiniteType k R]
    (S : Subalgebra k R) (hq : 0 < q) (h : ∀ r : R, r ^ q ∈ S) :
    Module.Finite S R := by
  have : Algebra.EssFiniteType S R := .of_comp k S R
  apply Algebra.finite_iff_isIntegral_and_finiteType.mpr
  constructor
  · exact ⟨fun r => IsIntegral.of_pow hq
      (isIntegral_algebraMap (R := S) (A := R) (x := ⟨_, h r⟩))⟩
  obtain ⟨F,hF⟩ := (Algebra.essFiniteType_iff S R).mp this
  refine ⟨F,eq_top_iff.mpr ?_⟩
  intro r _
  obtain ⟨_,hu,⟨u,rfl⟩,hr⟩ := hF r
  let A := Algebra.adjoin S (F : Set R)
  have hi : (↑u⁻¹ : R) ∈ A := by
    rw [← inversePower u hq]
    exact A.mul_mem (A.pow_mem hu _) (A.algebraMap_mem ⟨_,h (↑u⁻¹ : R)⟩)
  simpa only [mul_assoc,Units.mul_inv,mul_one] using A.mul_mem hr hi

private theorem spanUnramified [Algebra k R] (S : Subalgebra k R)
    (x : Fin n → R) (hx : ∀ i, x i ∈ S)
    (hs : Submodule.span R (Set.range fun i => D k R (x i)) = ⊤) :
    Algebra.FormallyUnramified S R := by
  rw [Algebra.formallyUnramified_iff]
  let f := KaehlerDifferential.map k S R R
  have hf : ⊤ ≤ LinearMap.ker f := by
    rw [← hs, Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    change f (D k R (x i)) = 0
    unfold f
    rw [KaehlerDifferential.map_D, Algebra.algebraMap_self_apply]
    exact (D S R).map_algebraMap ⟨x i, hx i⟩
  apply subsingleton_of_forall_eq 0
  intro v
  obtain ⟨w,rfl⟩ := KaehlerDifferential.map_surjective k S R v
  exact hf (Submodule.mem_top : w ∈ (⊤ : Submodule R _))

private theorem unramifiedPower [Algebra k R] [IsLocalRing R] [Algebra.EssFiniteType k R]
    [CharP k p] [Fact p.Prime] (S : Subalgebra k R) (e : ℕ)
    (h : ∀ r : R, r^(p^e) ∈ S) [Algebra.FormallyUnramified S R] :
    S = ⊤ := by
  have hq := pow_pos (Fact.out : p.Prime).pos e
  have := finitePower S hq h
  have hi : IsLocalHom (algebraMap S R) := by
    constructor
    intro a ha
    obtain ⟨u,hu⟩ := ha
    change (↑u : R) = (a : R) at hu
    have hm : (↑u⁻¹ : R) ∈ S := by
      rw [← inversePower u hq]
      exact S.mul_mem (S.pow_mem (hu.symm ▸ a.property) _) (h _)
    refine isUnit_of_dvd_one ⟨⟨_,hm⟩,Subtype.ext ?_⟩
    change (1:R) = a.val * (↑u⁻¹ : R)
    rw [← hu,Units.mul_inv]
  have : IsLocalRing S := IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a =>
    (isUnit_or_isUnit_one_sub_self (a:R)).imp
      (isUnit_of_map_unit (algebraMap S R) _) (isUnit_of_map_unit (algebraMap S R) _)
  let f := (residue S).comp (algebraMap k S)
  have : CharP (ResidueField S) p := CharP.of_ringHom_of_ne_zero f p (Fact.out : p.Prime).ne_zero
  have hmap (a : S) : algebraMap (ResidueField S) (ResidueField R) (residue S a) =
      residue R (a:R) := by
    rfl
  have : IsPurelyInseparable (ResidueField S) (ResidueField R) := by
    rw [isPurelyInseparable_iff_pow_mem _ p]
    intro z
    obtain ⟨r,rfl⟩ := residue_surjective z
    exact ⟨e,residue S ⟨_, h r⟩, (hmap _).trans (map_pow _ _ _)⟩
  have hf : Function.Surjective (algebraMap S R) := by
    change Function.Surjective (Algebra.linearMap S R)
    rw [← LinearMap.range_eq_top, ← top_le_iff]
    apply Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top
      (ringJacobson_eq_maximalIdeal S).ge
    rw [Ideal.smul_top_eq_map, Algebra.FormallyUnramified.map_maximalIdeal]
    intro r _
    obtain ⟨a,ha⟩ := IsPurelyInseparable.surjective_algebraMap_of_isSeparable
      (ResidueField S) (ResidueField R) (residue R r)
    obtain ⟨b,rfl⟩ := residue_surjective a
    rw [hmap, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff] at ha
    rw [← sub_sub_self (b:R) r]
    exact sub_mem (Submodule.mem_sup_left ⟨b,rfl⟩) (Submodule.mem_sup_right ha)
  apply eq_top_iff.mpr
  intro r _
  obtain ⟨a,rfl⟩ := hf r
  exact a.property

def localValue (x : Fin n → R) (q : ℕ) (c : (Fin n → Fin q) → R) : R :=
  ∑ i, c i ^ q * ∏ j, x j ^ (i j).val

private def shift [NeZero q] (x : Fin n → R) (c : (Fin n → Fin q) → R)
    (γ : Fin n → Fin q) (i : Fin n → Fin q) : R :=
  c (i - γ) * ∏ l, x l ^ (((i l - γ l).val + (γ l).val) / q)

private theorem shiftValue [NeZero q] (x : Fin n → R) (c : (Fin n → Fin q) → R)
    (γ : Fin n → Fin q) :
    localValue x q (shift x c γ) = (∏ l, x l ^ (γ l).val) * localValue x q c := by
  unfold localValue
  rw [← Equiv.sum_comp (Equiv.addRight γ)
    (fun i => shift x c γ i ^ q * ∏ j, x j ^ (i j).val), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [shift, Equiv.coe_addRight, add_sub_cancel_right, Pi.add_apply, mul_pow]
  rw [mul_assoc,mul_left_comm _ (c i ^ q),← Finset.prod_pow,← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  apply congrArg (c i ^ q * ·)
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [← pow_mul, ← pow_add, ← pow_add, Fin.val_add, Nat.mul_comm, Nat.add_comm
    (q * _), Nat.mod_add_div, Nat.add_comm]

private theorem scaleValue (x : Fin n → R) (c : (Fin n → Fin q) → R) (b : R) :
    localValue x q (fun i => b * c i) = b ^ q * localValue x q c := by
  simp only [localValue, mul_pow, mul_assoc, Finset.mul_sum]

theorem localExpansion [Algebra k R] [IsLocalRing R] [Algebra.EssFiniteType k R]
    [IsAlgClosed k] [CharP k p] [CharP R p] [Fact p.Prime] (x : Fin n → R)
    (hs : Submodule.span R (Set.range fun i => D k R (x i)) = ⊤)
    (e : ℕ) : Function.Surjective (localValue x (p^e)) := by
  let q := p^e
  have hq : 0 < q := pow_pos (Fact.out : p.Prime).pos e
  have : NeZero q := ⟨hq.ne'⟩
  by_cases h1 : q = 1
  · change Function.Surjective (localValue x q)
    rw [h1]
    intro z
    exact ⟨fun _ => z, by simp [localValue,Fin.eq_zero]⟩
  let S := Algebra.adjoin k (Set.range (fun r : R => r^q) ∪ Set.range x)
  have hp (r:R) : r^q ∈ S := Algebra.subset_adjoin (.inl ⟨r,rfl⟩)
  have hx (i) : x i ∈ S := Algebra.subset_adjoin (.inr ⟨i,rfl⟩)
  have := spanUnramified S x hx hs
  have htop := unramifiedPower S e hp
  have hpow (a:R) (y:R) (hy : y ∈ Set.range (localValue x q)) :
      a ^ q * y ∈ Set.range (localValue x q) := by
    obtain ⟨c,rfl⟩ := hy
    exact ⟨_, scaleValue x c a⟩
  have hmul (z:R) (hz : z ∈ S) : ∀ y ∈ Set.range (localValue x q),
      z * y ∈ Set.range (localValue x q) := by
    induction hz using Algebra.adjoin_induction with
    | mem a ha =>
      rcases ha with (⟨b,rfl⟩|⟨l,rfl⟩)
      · exact hpow b
      rintro _ ⟨c,rfl⟩
      let γ : Fin n → Fin q := fun i => if i = l then ⟨1,by omega⟩ else 0
      have hγ : ∏ i, x i ^ (γ i).val = x l := by
        rw [Finset.prod_eq_single l]
        · simp [γ]
        · intro i _ hi
          simp [γ,hi]
        · simp
      exact ⟨_, (shiftValue x c γ).trans (by rw [hγ])⟩
    | algebraMap a =>
      obtain ⟨b,rfl⟩ := IsAlgClosed.exists_pow_nat_eq a hq
      rw [map_pow]
      exact hpow _
    | add a b _ _ ha hb =>
      intro y hy
      rw [add_mul]
      obtain ⟨c,hc⟩ := ha y hy
      obtain ⟨d,hd⟩ := hb y hy
      refine ⟨fun i => c i + d i,?_⟩
      rw [← hc, ← hd]
      simp only [localValue,q,add_pow_expChar_pow,add_mul,Finset.sum_add_distrib]
    | mul a b _ _ ha hb =>
      intro y hy
      rw [mul_assoc]
      exact ha _ (hb _ hy)
  have ho : (1:R) ∈ Set.range (localValue x q) := by
    refine ⟨fun i => if i = 0 then 1 else 0,?_⟩
    simp [localValue,ite_pow,zero_pow hq.ne',ite_mul]
  intro z
  simpa only [Set.mem_range,mul_one] using hmul z (by rw [htop];trivial) 1 ho

theorem topCoefficient [Algebra k R] [IsLocalRing R] [Algebra.EssFiniteType k R]
    [IsAlgClosed k] [CharP k p] [CharP R p] [Fact p.Prime] (x : Fin n → R)
    (hs : Submodule.span R (Set.range fun i => D k R (x i)) = ⊤)
    (e : ℕ) {d : ℕ} (u : Fin d → R) (hu : Ideal.span (Set.range u) = maximalIdeal R)
    (z : R) (hz : z ∉ Ideal.span (Set.range fun i => u i ^ (p^e))) :
    ∃ (w : R) (c : (Fin n → Fin (p^e)) → R) (j : Fin (p^e)),
      j.val + 1 = p^e ∧ w * z = localValue x (p^e) c ∧ c (fun _ => j) = 1 := by
  let q := p^e
  have hq : 0 < q := pow_pos (Fact.out : p.Prime).pos e
  have : NeZero q := ⟨hq.ne'⟩
  obtain ⟨a,ha⟩ := localExpansion x hs (p := p) e z
  have hex : ∃ α, IsUnit (a α) := by
    by_contra! hn
    apply hz
    rw [← ha,localValue]
    refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ ?_
    let I := Ideal.span (Set.range fun l => u l ^ (p^e))
    have hle : maximalIdeal R ≤ I.comap (iterateFrobenius R p e) := by
      rw [← hu,Ideal.span_le]
      rintro _ ⟨l,rfl⟩
      exact Ideal.subset_span (Set.mem_range_self l)
    exact hle (hn i)
  obtain ⟨α, U, hU⟩ := hex
  let γ : Fin n → Fin q := fun i => ⟨q-1-(α i).val,by omega⟩
  let j : Fin q := ⟨q-1,by omega⟩
  have hsum (l : Fin n) : (α l).val + (γ l).val = q-1 := by
    have hh : (α l).val < q := (α l).isLt
    unfold γ
    dsimp
    omega
  have hαγ : α + γ = (fun _ => j) := by
    funext l
    apply Fin.ext
    rw [Pi.add_apply, Fin.val_add,hsum,Nat.mod_eq_of_lt (by omega)]
  let b := shift x a γ
  have hb : b (fun _ => j) = a α := by
    unfold b shift
    rw [← hαγ,add_sub_cancel_right]
    have hzero (l : Fin n) : ((α l).val + (γ l).val)/(p^e) = 0 :=
      Nat.div_eq_of_lt (by rw [hsum]; change q-1 < q; omega)
    simp only [Pi.add_apply,add_sub_cancel_right,hzero,pow_zero,Finset.prod_const_one,mul_one]
  refine ⟨(↑U⁻¹ : R)^q * ∏ l, x l ^ (γ l).val,fun i => (↑U⁻¹ : R) * b i,
    j,Nat.sub_add_cancel hq, ?_, ?_⟩
  · rw [scaleValue]
    unfold b
    rw [shiftValue,ha,mul_assoc]
  · simp only [hb,← hU,Units.inv_mul]

end BCHM.Dilution
end
