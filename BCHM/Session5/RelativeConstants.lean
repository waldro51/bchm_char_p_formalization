module

public import BCHM.Session5.Extend
import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.Algebra.CharP.Frobenius

/-! Relations over the algebraic closure of a relatively closed subfield. -/

@[expose] public noncomputable section
open scoped Classical
universe u
namespace BCHM.NR

variable {k K E Ω : Type u} [Field k] [Field K] [Field E] [Field Ω]
  [Algebra k K] [Algebra k E] [Algebra k Ω] [IsAlgClosed Ω]

private theorem fixedRelation (p : K →ₐ[k] E)
    (hgeom : ∀ t : E, IsAlgebraic p.fieldRange t → t ∈ p.fieldRange)
    (a b : E →ₐ[k] Ω) (hab : a.comp p = b.comp p)
    {n : ℕ} (v : Fin n → E) (c : Fin n → Ω)
    (hc : ∀ i, IsAlgebraic (a.comp p).fieldRange (c i))
    (hf : ∀ (σ : Ω ≃ₐ[a.fieldRange] Ω) i, σ (c i) = c i)
    (he : ∑ i, c i * a (v i) = 0) : ∑ i, c i * b (v i) = 0 := by
  obtain ⟨q,hq⟩ := ExpChar.exists Ω
  have : ExpChar a.fieldRange q :=
    (algebraMap a.fieldRange Ω).expChar (algebraMap a.fieldRange Ω).injective q
  have hpow (i : Fin n) : ∃ m : ℕ, c i ^ q ^ m ∈ (a.comp p).fieldRange := by
    obtain ⟨m,u,hu⟩ := fixedPower a.fieldRange q (c i) (fun σ => hf σ i)
    obtain ⟨t,ht⟩ := AlgHom.mem_fieldRange.mp u.property
    have ht' : a t = c i ^ q ^ m := ht.trans hu
    have ha : IsAlgebraic p.fieldRange t := by
      let e := p.equivFieldRange.symm.trans (a.comp p).equivFieldRange
      have he' : (algebraMap (a.comp p).fieldRange Ω).comp e.toRingEquiv.toRingHom =
          a.toRingHom.comp (algebraMap p.fieldRange E) := by
        ext z
        exact congrArg (fun t : p.fieldRange => a t.val) (p.equivFieldRange.apply_symm_apply z)
      apply (isAlgebraic_ringHom_iff_of_comp_eq e.toRingEquiv a.toRingHom a.injective he').mp
      change IsAlgebraic (a.comp p).fieldRange (a t)
      rw [ht']
      exact (hc i).pow _
    obtain ⟨s,rfl⟩ := AlgHom.mem_fieldRange.mp (hgeom t ha)
    exact ⟨m,AlgHom.mem_fieldRange.mpr ⟨s,ht'⟩⟩
  choose l hl using hpow
  let N := Finset.univ.sup l
  have hex (i : Fin n) : ∃ t : K, c i ^ q ^ N = (a.comp p) t := by
    have hi : l i ≤ N := Finset.le_sup (Finset.mem_univ i)
    obtain ⟨r,hr⟩ := pow_dvd_pow q hi
    obtain ⟨t,ht⟩ := AlgHom.mem_fieldRange.mp ((a.comp p).fieldRange.pow_mem (hl i) r)
    exact ⟨t,by rw [hr,pow_mul,ht,zpow_natCast]⟩
  choose t ht using hex
  let φ := iterateFrobenius Ω q N
  have cast (f : E →ₐ[k] Ω) (h : a.comp p = f.comp p) :
      φ (∑ i, c i * f (v i)) = f (∑ i, p (t i) * v i ^ q ^ N) := by
    rw [map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul,map_mul,map_pow]
    change c i ^ q ^ N * f (v i) ^ q ^ N = _
    rw [ht,AlgHom.comp_apply,show a (p (t i)) = f (p (t i)) from DFunLike.congr_fun h _]
  have hzero := cast a rfl
  rw [he,map_zero,← map_zero a] at hzero
  apply φ.injective
  rw [cast b hab,← a.injective hzero,map_zero,map_zero]

/-- If the parameter field is relatively algebraically closed, two lifts
of a parameter point satisfy the same relations with algebraic coefficients.
This remains true for inseparably generated extensions. -/
theorem relationOverConstants (p : K →ₐ[k] E)
    (hgeom : ∀ t : E, IsAlgebraic p.fieldRange t → t ∈ p.fieldRange)
    (a b : E →ₐ[k] Ω) (hab : a.comp p = b.comp p)
    (n : ℕ) (v : Fin n → E) (c₀ : Fin n → Ω)
    (hc₀ : ∀ i, IsAlgebraic (a.comp p).fieldRange (c₀ i))
    (he₀ : ∑ i, c₀ i * a (v i) = 0) : ∑ i, c₀ i * b (v i) = 0 := by
  by_contra hb₀
  let support (c : Fin n → Ω) := Finset.univ.filter fun i => c i ≠ 0
  have mem (c : Fin n → Ω) (i) : i ∈ support c ↔ c i ≠ 0 := by simp [support]
  let bad (m : ℕ) := ∃ c : Fin n → Ω,
    (∀ i, IsAlgebraic (a.comp p).fieldRange (c i)) ∧
    (∑ i, c i * a (v i) = 0) ∧ (∑ i, c i * b (v i) ≠ 0) ∧
    (support c).card = m
  have hex : ∃ m, bad m := ⟨_,c₀,hc₀,he₀,hb₀,rfl⟩
  obtain ⟨c,hc,he,hb,hm⟩ := Nat.find_spec hex
  have small (d : Fin n → Ω) (hd : ∀ i, IsAlgebraic (a.comp p).fieldRange (d i))
      (ha : ∑ i, d i * a (v i) = 0) (hs : ∀ i, c i = 0 → d i = 0)
      (j : Fin n) (hj : c j ≠ 0) (hz : d j = 0) : ∑ i, d i * b (v i) = 0 := by
    by_contra hn
    have hl : (support d).card < (support c).card := by
      apply Finset.card_lt_card
      have sub : support d ⊆ support c := fun i hi =>
        (mem c i).mpr (fun h => (mem d i).mp hi (hs i h))
      exact (Finset.ssubset_iff_of_subset sub).mpr
        ⟨j,(mem c j).mpr hj,fun h => (mem d j).mp h hz⟩
    rw [hm] at hl
    exact (Nat.find_min' hex (m := (support d).card) ⟨d,hd,ha,hn,rfl⟩).not_gt hl
  obtain ⟨i,hi⟩ : ∃ i, c i ≠ 0 := by
    by_contra! h
    exact hb (by simp [h])
  have hf (σ : Ω ≃ₐ[a.fieldRange] Ω) (j : Fin n) :
      σ ((c i)⁻¹ * c j) = (c i)⁻¹ * c j := by
    -- Subtract a conjugate relation after eliminating its i-th coordinate.
    let τ : Ω →ₐ[(a.comp p).fieldRange] Ω :=
      { σ.toRingEquiv.toRingHom with
        commutes' := by
          intro r
          obtain ⟨t,ht⟩ := AlgHom.mem_fieldRange.mp r.property
          exact σ.commutes (⟨r.val,AlgHom.mem_fieldRange.mpr ⟨p t,ht⟩⟩ : a.fieldRange) }
    have hτ (l : Fin n) : IsAlgebraic (a.comp p).fieldRange (σ (c l)) :=
      (hc l).algHom τ
    have hσ : ∑ l, σ (c l) * a (v l) = 0 := by
      have hv (l : Fin n) : σ (a (v l)) = a (v l) :=
        σ.commutes ⟨_,AlgHom.mem_fieldRange.mpr ⟨v l,rfl⟩⟩
      simpa only [map_sum,map_mul,hv,map_zero] using congrArg σ he
    let d := fun l => σ (c i) * c l - c i * σ (c l)
    have hd (l : Fin n) : IsAlgebraic (a.comp p).fieldRange (d l) :=
      ((hτ i).mul (hc l)).sub ((hc i).mul (hτ l))
    have ha : ∑ l, d l * a (v l) = 0 := by
      simp only [d,sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum,he,hσ,
        mul_zero,sub_zero]
    have hs (l) (h : c l = 0) : d l = 0 := by simp [d,h]
    have hd' := small d hd ha hs i hi (by simp [d,mul_comm])
    have hj : d j = 0 := by
      by_contra h
      -- If d is nonzero we can eliminate one more coordinate from the
      -- original exceptional relation without changing its exceptional status.
      have h' := small (fun l => d j * c l - c j * d l)
        (fun l => ((hd j).mul (hc l)).sub ((hc j).mul (hd l))) (by
          simp only [sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum,he,ha,
            mul_zero,sub_zero])
        (fun l hl => by rw [hl,hs l hl,mul_zero,mul_zero,sub_zero])
        j (fun h' => h (hs j h')) (by rw [mul_comm,sub_self])
      simp only [sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum,hd',
        mul_zero,sub_zero] at h'
      exact mul_ne_zero h hb h'
    have hn := (map_ne_zero_iff σ σ.injective).mpr hi
    rw [mul_comm (c i)⁻¹,← div_eq_mul_inv,map_div₀,div_eq_div_iff hn hi,mul_comm,
      mul_comm (c j)]
    exact (sub_eq_zero.mp hj).symm
  have h := fixedRelation p hgeom a b hab v (fun j => (c i)⁻¹ * c j)
    (fun j => (IsAlgebraic.inv_iff.mpr (hc i)).mul (hc j)) hf
    (by simp only [mul_assoc,← Finset.mul_sum,he,mul_zero])
  simp only [mul_assoc,← Finset.mul_sum] at h
  exact mul_ne_zero (inv_ne_zero hi) hb h

end BCHM.NR
end
