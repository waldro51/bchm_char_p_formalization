module

public import BCHM.Session2.ResolutionFanLocal
import BCHM.Session2.Sections
import BCHM.Session3.Projective
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierWeilDivisor
import StacksFrontier.AlgebraicGeometry.Divisors.FittingIdeals.Basic
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! The ideal of a Cartier multiple of a prime can be recovered by
contraction from the discrete valuation ring at its generic point. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.Comparison.FanBlowup
open Scheme.IdealSheafData
variable {k : Type u} [Field k] {X : Variety k}

def Represents (I : X.S.IdealSheafData) (D : Divisor X) : Prop :=
  ∀ (x : X.S) (t : X.F), LocalEquation D x t →
    ∃ b : X.S.presheaf.stalk x, algebraMap _ X.S.functionField b = t ∧
      IdealSheafData.stalk I x = Ideal.span {b}

private theorem contracted (P : Prime X) (b : X.S.presheaf.stalk P.val) (hb : b ≠ 0) :
    ∃ I : X.S.IdealSheafData, (I.support : Set X.S) ⊆ P.locus ∧
      ∀ (U : X.S.affineOpens) (hu : P.val ∈ U.val),
        I.ideal U = (Ideal.span {b}).comap (X.S.presheaf.germ _ P.val hu).hom := by
  let S := X.S.presheaf.stalk P.val
  let K := (Ideal.span {b}).map (Scheme.ΓSpecIso S).inv.hom
  let J := ofIdealTop K
  let q := X.S.fromSpecStalk P.val
  have hs : K.comap (Scheme.ΓSpecIso S).inv.hom = Ideal.span {b} :=
    Ideal.comap_map_of_bijective _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso S).inv)
  refine ⟨J.map q,?_,fun U hu => ?_⟩
  · rw [support_map,Closeds.coe_closure,Prime.locus]
    apply closure_mono
    rintro _ ⟨p,hp,rfl⟩
    change p ∈ ((ofIdealTop K).support : Set (Spec S)) at hp
    rw [coe_support_ofIdealTop,Spec_zeroLocus,← Ideal.coe_comap,hs] at hp
    have hn : p.asIdeal ≠ ⊥ := by
      intro hz
      exact hb (show b ∈ (⊥ : Ideal S) from hz ▸ hp (Ideal.mem_span_singleton_self _))
    have : Ring.KrullDimLE 1 S := krullDimLE_of_coheight_le P.property.le
    have he : p = closedPoint S := PrimeSpectrum.ext (eq_maximalIdeal
      (Ring.krullDimLE_one_iff_of_isPrime_bot.mp inferInstance p.asIdeal hn p.isPrime))
    rw [he]
    exact Scheme.fromSpecStalk_closedPoint
  have he : q ⁻¹ᵁ U.val = ⊤ := Scheme.preimage_eq_top_of_closedPoint_mem q (by
    rw [show q = X.S.fromSpecStalk P.val from rfl,Scheme.fromSpecStalk_closedPoint];exact hu)
  have ha : IsAffineOpen (q ⁻¹ᵁ U.val) := by rw [he]; exact isAffineOpen_top _
  have hr : (J.ideal ⟨q ⁻¹ᵁ U.val, ha⟩).comap
      ((Spec S).presheaf.map (homOfLE le_top).op).hom = J.ideal ⟨⊤, isAffineOpen_top _⟩ := by
    generalize q ⁻¹ᵁ U.val = W at he ha ⊢
    subst W
    simp
  have ht : J.ideal ⟨⊤,isAffineOpen_top _⟩ = K := by simp [J]
  rw [ideal_map J q U ha]
  unfold q
  erw [Scheme.fromSpecStalk_app (x := P.val) hu]
  rw [← hs,← ht,← hr]
  rfl

theorem supported (hx : IsNormal X.S) (P : Prime X) (n : ℕ) :
    ∃ I : X.S.IdealSheafData, Represents I (n • P.divisor) := by
  have := primeDVR hx P
  obtain ⟨p,hp⟩ := IsDiscreteValuationRing.exists_irreducible (X.S.presheaf.stalk P.val)
  let b := p^n
  have hb : b ≠ 0 := pow_ne_zero _ hp.ne_zero
  let τ := algebraMap _ X.S.functionField b
  have hτ : τ ≠ 0 := Scheme.algebraMap_functionField_ne_zero hb
  have ho : ord P τ = n := by
    unfold τ b
    rw [ord,map_pow,Scheme.ord_pow,
      Scheme.ord_algebraMap_irreducible hp,mul_one]
  obtain ⟨I,hs,hI⟩ := contracted P _ hb
  refine ⟨I,fun x t ht => ?_⟩
  obtain ⟨V,hxV,ht,he⟩ := ht
  obtain ⟨U,hU,hxU,hUV⟩ := exists_isAffineOpen_mem_and_subset hxV
  have : Nonempty U := ⟨⟨x,hxU⟩⟩
  have ht' (Q : Prime X) (hq : Q.val ∈ U) : ord Q t = if P = Q then (n : ℤ) else 0 := by
    have h := he Q (hUV hq)
    by_cases hp : P = Q
    · simpa [Prime.divisor,hp] using (Int.cast_injective (α := ℝ)
        (show (ord Q t : ℝ) = ((n : ℤ) : ℝ) by simpa [Prime.divisor,hp] using h.symm))
    · simp [Prime.divisor,hp] at h
      rw [ite_eq_right hp]
      exact_mod_cast h.symm
  obtain ⟨t',ht''⟩ := exists_regular_section hx U t (fun Q hq => by rw [ht' Q hq];split <;> simp)
  let φ := X.S.presheaf.germ U x hxU
  refine ⟨φ t',(X.S.algebraMap_germ_eq_germToFunctionField hxU _).trans ht'',?_⟩
  by_cases hP : P.val ∈ U
  case neg =>
    have h₀ : x ∉ I.support := fun h =>
      hP ((specializes_iff_mem_closure.mpr (hs h)).mem_open U.isOpen hxU)
    rw [(IdealSheafData.stalk_eq_top_iff_notMem_support _ _).mpr h₀]
    apply Eq.symm
    apply Ideal.span_singleton_eq_top.mpr
    obtain ⟨u,hu,hu'⟩ := Session3.ChartDivisor.germ_unit_of_order_zero hx hxU t ht
      (fun Q hq => by rw [ht' Q hq,ite_eq_right (show P ≠ Q from fun he => hP (he.symm ▸ hq))])
    have he' : φ t' = u := IsFractionRing.injective _ X.S.functionField
      (((X.S.algebraMap_germ_eq_germToFunctionField hxU _).trans ht'').trans hu'.symm)
    exact he'.symm ▸ hu
  rw [IdealSheafData.stalk_eq_map_germ I x ⟨U,hU⟩ hxU,hI _ hP]
  let ψ := X.S.presheaf.germ U P.val hP
  have hEq : algebraMap _ X.S.functionField (ψ t') = t :=
    (X.S.algebraMap_germ_eq_germToFunctionField hP _).trans ht''
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr ?_)
    ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem _ ?_))
  · intro s hs
    obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp (show ψ s ∈ Ideal.span {b} from hs)
    let a := X.S.germToFunctionField U s
    by_cases ha : a = 0
    · have h0 : s = 0 := X.S.germToFunctionField_injective _ (ha.trans (map_zero _).symm)
      simp [h0]
    have ha' : a = τ * algebraMap _ X.S.functionField u := by
      unfold a τ
      rw [← map_mul,← hu]
      exact (X.S.algebraMap_germ_eq_germToFunctionField hP s).symm
    have hreg (Q : Prime X) (hq : Q.val ∈ U) : 0 ≤ ord Q (a/t) := by
      rw [ord,Scheme.ord_div _ ha ht]
      apply sub_nonneg.mpr
      change ord Q t ≤ ord Q a
      rw [ht' Q hq]
      split
      next e =>
        subst Q
        have hn : u ≠ 0 := fun h => ha (by rw [ha',h,map_zero,mul_zero])
        rw [ha',ord,Scheme.ord_mul hτ (Scheme.algebraMap_functionField_ne_zero hn)]
        exact ho ▸ le_add_of_nonneg_right (Scheme.ord_algebraMap_nonneg hn)
      have := primeDVR hx Q
      exact (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mp
        ⟨_,X.S.algebraMap_germ_eq_germToFunctionField hq s⟩
    obtain ⟨v,hv⟩ := Session3.ChartDivisor.germ_of_order_nonneg hx hxU _ hreg
    apply Ideal.mem_span_singleton.mpr
    refine ⟨v,IsFractionRing.injective _ X.S.functionField ?_⟩
    rw [map_mul,hv]
    unfold φ
    rw [X.S.algebraMap_germ_eq_germToFunctionField hxU,
      X.S.algebraMap_germ_eq_germToFunctionField hxU,ht'',mul_div_cancel₀ _ ht]
  · have ho' : 0 ≤ ord P (t/τ) := by
      rw [ord,Scheme.ord_div _ ht hτ]
      exact sub_nonneg.mpr (show ord P τ ≤ ord P t by rw [ho,ht' P hP,ite_eq_left rfl])
    obtain ⟨u,hu⟩ := (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mpr ho'
    refine Ideal.mem_span_singleton.mpr ⟨u,IsFractionRing.injective _ X.S.functionField ?_⟩
    rw [map_mul,hu,hEq,mul_div_cancel₀ _ hτ]

end BCHM.Comparison.FanBlowup
end
end
