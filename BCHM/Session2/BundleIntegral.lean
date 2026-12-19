module
public import Mathlib.RingTheory.Polynomial.IsIntegral
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.RingTheory.Localization.FractionRing

/-! Integral closure on the two affine-line charts. After adjoining a root
of the leading unit in the fraction field, rescale the indeterminate.
Integrality over the polynomial ring then detects each coefficient. -/
@[expose] public noncomputable section
open Polynomial
attribute [local instance] Polynomial.algebra
open scoped Classical
universe u
namespace BCHM.Comparison.BundleIntegral

private theorem liftRing {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* C) (g : B →+* C) (hg : Function.Injective g)
    (h : ∀ a, ∃ b, g b = f a) : ∃ t : A →+* B, ∀ a, g (t a) = f a := by
  choose t ht using h
  exact ⟨⟨⟨⟨t,hg (by rw [ht,map_one,map_one])⟩,fun a b => hg
    (by rw [ht,map_mul,map_mul,ht,ht])⟩,hg (by rw [ht,map_zero,map_zero]),
    fun a b => hg (by rw [ht,map_add,map_add,ht,ht])⟩,ht⟩

private theorem pull {B D : Type u} [CommRing B] [Field D]
    [IsIntegrallyClosed B] (P : Subring B) [Algebra B D] [IsFractionRing B D]
    {S : Subring D} (hs : S ≤ P.map (algebraMap B D))
    {x : D} (hx : IsIntegral S x) :
    ∃ p : B, algebraMap B D p = x ∧ IsIntegral P p := by
  let := ((algebraMap B D).comp P.subtype).toAlgebra
  have : IsScalarTower P B D := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨t,ht⟩ := liftRing S.subtype (algebraMap P D)
    ((IsFractionRing.injective B D).comp P.subtype_injective) (fun a => by
      obtain ⟨b,hb,he⟩ := hs a.property
      exact ⟨⟨b,hb⟩,he⟩)
  have h : IsIntegral P x := IsIntegral.map_of_comp_eq t (RingHom.id D) (RingHom.ext ht) hx
  obtain ⟨p,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp (show IsIntegral B x from h.tower_top)
  exact ⟨p,rfl,isIntegral_algebraMap_iff.mp h⟩

variable {K L : Type u} [Field K] [Field L]

private def scale (j : K →+* L) (a : L) : K[X] →+* L[X] :=
  eval₂RingHom (C.comp j) (C a * Polynomial.X)

private theorem scale_coeff (j : K →+* L) (a : L) (p : K[X]) (i : ℕ)
    (hi : i < p.natDegree + 1) :
    (scale j a p).coeff i = j (p.coeff i) * a ^ i := by
  rw [scale,coe_eval₂RingHom,eval₂_eq_sum_range,finsetSum_coeff]
  simp only [RingHom.comp_apply,mul_pow,← map_pow,← mul_assoc,← map_mul,coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
  · simp
  · intro b _ hn
    simp [Ne.symm hn]

private def chart (A : Subring K) (w : K) (d : ℕ) : Subring K[X] :=
  Subring.closure ((A.map C : Set K[X]) ∪ {C w * Polynomial.X ^ d})

private theorem scaledIntegral (A : Subring K) [Algebra K L] [Algebra A L] [IsScalarTower A K L]
    {w : K} (hw : w ≠ 0) {d : ℕ} {a : L} (ha : a ^ d = algebraMap K L (w⁻¹))
    {p : K[X]} (hp : IsIntegral (chart A w d) p) :
    IsIntegral A[X] (scale (algebraMap K L) a p) := by
  let j := algebraMap K L
  let r := scale j a
  let g := algebraMap A[X] L[X]
  have hj : Function.Injective (algebraMap A L) := by
    rw [IsScalarTower.algebraMap_eq A K L]
    exact j.injective.comp A.subtype_injective
  have hg : Function.Injective g := Polynomial.map_injective _ hj
  have h : chart A w d ≤ g.range.comap r := by
    apply Subring.closure_le.mpr
    rintro b (⟨c,hc,rfl⟩|h)
    · refine ⟨C (⟨c,hc⟩ : A),?_⟩
      change Polynomial.map (algebraMap A L) _ = (scale j a) (C c)
      rw [map_C,IsScalarTower.algebraMap_eq A K L]
      simp [scale,j]
      rfl
    · obtain rfl : b = C w * Polynomial.X ^ d := h
      refine ⟨Polynomial.X ^ d,?_⟩
      change Polynomial.map (algebraMap A L) _ = (scale j a) (C w * Polynomial.X ^ d)
      rw [Polynomial.map_pow,map_X,map_mul,map_pow]
      have he : scale j a Polynomial.X = C a * Polynomial.X := by simp [scale]
      have he' : scale j a (C w) = C (j w) := by simp [scale]
      rw [he,he',mul_pow,← map_pow,ha,← mul_assoc,← map_mul]
      simp [j,hw]
  obtain ⟨t,ht⟩ := liftRing (r.comp (chart A w d).subtype) g hg (fun b => h b.property)
  exact IsIntegral.map_of_comp_eq t r (RingHom.ext ht) hp

private theorem power_mem (A : Subring K) [IsIntegrallyClosed A] [IsFractionRing A K]
    {w : K} (hw : w ≠ 0) {d : ℕ} (hd : 0 < d) {p : K[X]}
    (hp : IsIntegral (chart A w d) p) (i : ℕ) (hi : i < p.natDegree+1) :
    p.coeff i ^ d * (w ^ i)⁻¹ ∈ A := by
  let L' := AlgebraicClosure K
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K L' (w⁻¹)) hd
  have h := ((scaledIntegral A hw ha hp).coeff i).pow d
  rw [scale_coeff _ _ _ _ hi,mul_pow,← pow_mul,mul_comm i, pow_mul,ha,
    ← map_pow (algebraMap K L'),← map_pow (algebraMap K L'),← map_mul,inv_pow] at h
  obtain ⟨c,hc⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (show IsIntegral A (p.coeff i ^ d * (w ^ i)⁻¹) from isIntegral_algebraMap_iff.mp h)
  exact hc ▸ (show algebraMap A K c ∈ A from c.property)

theorem criterion (A : Subring K) [IsIntegrallyClosed A] [IsFractionRing A K]
    (ι : K →+* L) (ζ : L) (hζ : ∀ f : K[X], f.eval₂ ι ζ = 0 → f = 0)
    (hrat : ∀ x : L, ∃ f g : K[X], g.eval₂ ι ζ ≠ 0 ∧ x = f.eval₂ ι ζ / g.eval₂ ι ζ)
    (w : K) (hw : w ≠ 0) (d : ℕ) (hd : 0 < d) (f : L) :
    IsIntegral (Subring.closure ((A.map ι : Set L) ∪ {ι w * ζ ^ d})) f ↔
    ∃ (m : ℕ) (c : Fin m → K), (∀ j, c j ^ d * (w ^ j.val)⁻¹ ∈ A) ∧
      f = ∑ j, ι (c j) * ζ ^ j.val := by
  let S := Subring.closure ((A.map ι : Set L) ∪ {ι w * ζ ^ d})
  constructor
  · intro hf
    let v := eval₂RingHom ι ζ
    let := v.toAlgebra
    have : FaithfulSMul K[X] L := (faithfulSMul_iff_algebraMap_injective _ _).mpr (by
      intro p q he
      apply sub_eq_zero.mp
      apply hζ
      change v (p-q) = 0
      change v p = v q at he
      rw [map_sub,he,sub_self])
    have : IsFractionRing K[X] L := IsFractionRing.of_field _ _ fun z => by
      obtain ⟨a,b,_,he⟩ := hrat z
      exact ⟨a,b,he⟩
    have hs : S ≤ (chart A w d).map v := by
      apply Subring.closure_le.mpr
      rintro x (⟨c,hc,rfl⟩|h)
      · exact ⟨C c,Subring.subset_closure (Or.inl ⟨_,hc,rfl⟩),by simp [v]⟩
      · obtain rfl : x = ι w * ζ ^ d := h
        exact ⟨C w * Polynomial.X^d,Subring.subset_closure (Or.inr rfl),by simp [v]⟩
    obtain ⟨p,he,hp⟩ := pull (chart A w d) (D := L) (S := S) hs hf
    refine ⟨p.natDegree+1,fun j => p.coeff j.val,fun j => power_mem A hw hd hp _ j.isLt,?_⟩
    rw [← he]
    change p.eval₂ ι ζ = _
    rw [eval₂_eq_sum_range,← Fin.sum_univ_eq_sum_range]
  · rintro ⟨m,c,hc,rfl⟩
    apply IsIntegral.sum
    intro j _
    apply IsIntegral.of_pow hd
    have hm : (ι (c j) * ζ ^ j.val) ^ d ∈ S := by
      have he : (ι (c j) * ζ ^ j.val) ^ d =
          ι (c j ^ d * (w ^ j.val)⁻¹) * (ι w * ζ ^ d) ^ j.val := by
        rw [map_mul,map_inv₀,map_pow,map_pow,mul_pow,mul_pow,
          ← pow_mul,← pow_mul,mul_comm j.val d,mul_assoc,inv_mul_cancel_left₀]
        exact pow_ne_zero _ ((map_ne_zero ι).mpr hw)
      rw [he]
      exact S.mul_mem (Subring.subset_closure (Or.inl ⟨_,hc j,rfl⟩))
        (S.pow_mem (Subring.subset_closure (Or.inr rfl)) _)
    exact isIntegral_algebraMap (R := S) (x := ⟨_,hm⟩)

end BCHM.Comparison.BundleIntegral
end
