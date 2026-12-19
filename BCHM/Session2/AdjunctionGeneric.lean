module
public import BCHM.Session2.AdjunctionFree
public import BCHM.Session2.AdjunctionLattice
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.Tactic.Ring

/-! Divisorial submodules of the function field are reflexive over
any Noether normalization. Their generic linear forms are represented
by the same field pairing. -/
@[expose] public noncomputable section
open Module
open scoped Classical
universe u
namespace BCHM.Adjunction.Duality
variable {S H A L : Type u} [CommRing S] [IsDomain S] [Field H]
  [CommRing A] [IsDomain A] [Field L] [Algebra S H] [IsFractionRing S H]
  [Algebra S A] [Algebra A L] [Algebra H L]
  [Algebra S L] [IsScalarTower S A L] [IsScalarTower S H L]

theorem denominatorUnder (S : Type u) [CommRing S] [IsDomain S] [Algebra S A]
    [Module.Finite S A] (b : A) (hb : b ≠ 0) :
    ∃ s : S, s ≠ 0 ∧ b ∣ algebraMap S A s := by
  have h : ¬ (Ideal.span {b}).under S ≤ ⊥ := by
    intro he
    obtain ⟨Q,hQ,hQ',hq⟩ := Ideal.exists_ideal_over_prime_of_isIntegral _ (Ideal.span {b}) he
    have ht : (⊥ : Ideal A) < Q := bot_lt_iff_ne_bot.mpr (fun he =>
      hb (show b ∈ (⊥ : Ideal A) from he ▸ hQ (Ideal.subset_span (Set.mem_singleton _))))
    have := Ideal.IsIntegral.under_lt_under (R := S) (I := (⊥ : Ideal A)) (J := Q) ht
    rw [hq] at this
    exact not_lt_bot this
  obtain ⟨s,hs,hs'⟩ := Set.not_subset.mp h
  exact ⟨s,hs',Ideal.mem_span_singleton.mp hs⟩

theorem denominatorField (S : Type u) [CommRing S] [IsDomain S] [Algebra S A]
    [Module.Finite S A] [Algebra S L] [IsScalarTower S A L] [IsFractionRing A L]
    (E : Submodule A L) (he : ∃ m ∈ E, m ≠ 0) (z : L) :
    ∃ s : S, s ≠ 0 ∧ s • z ∈ E := by
  obtain ⟨m,hm,hm'⟩ := he
  obtain ⟨x,y,hy,he⟩ := IsFractionRing.div_surjective A (z/m)
  obtain ⟨s,hs,u,hu⟩ := denominatorUnder S y (mem_nonZeroDivisors_iff_ne_zero.mp hy)
  have hy' : algebraMap A L y ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A L)).mpr
    (mem_nonZeroDivisors_iff_ne_zero.mp hy)
  have ht := (div_eq_div_iff hy' hm').mp he
  refine ⟨s,hs,?_⟩
  convert E.smul_mem (x*u) hm using 1
  rw [Algebra.smul_def,IsScalarTower.algebraMap_apply S A L,hu,map_mul,Algebra.smul_def,map_mul]
  rw [mul_right_comm (algebraMap A L y),mul_right_comm (algebraMap A L x),ht]
  ring

theorem genericLocalization (H : Type u) [Field H] [Algebra S H] [IsFractionRing S H]
    [Algebra H L] [IsScalarTower S H L] (E : Submodule S L)
    (hg : ∀ z : L, ∃ s : S, s ≠ 0 ∧ s • z ∈ E) :
    IsLocalizedModule (nonZeroDivisors S) E.subtype := by
  have h := isLocalizedModule_id (nonZeroDivisors S) L H
  refine ⟨h.map_units,fun z => ?_,?_⟩
  · obtain ⟨s,hs,hz⟩ := hg z
    exact ⟨(⟨s • z,hz⟩,⟨s,mem_nonZeroDivisors_iff_ne_zero.mpr hs⟩),rfl⟩
  intro x y h
  exact ⟨1,by rw [Submodule.subtype_injective E h]⟩

theorem reflexiveOfOrders [IsNoetherianRing S] [IsIntegrallyClosed S]
    (E : Submodule S L) [Module.Finite S E]
    [IsLocalizedModule (nonZeroDivisors S) E.subtype]
    [Module.IsTorsionFree S E]
    (h : ∀ z : L, (∀ (q : Ideal S), q.IsPrime → q.height = 1 → ∃ a ∉ q, a • z ∈ E) → z ∈ E) :
    Module.IsReflexive S E := by
  apply ((isReflexive_isTorsionFree_propertyS2_intersection_tfae (R := S) (M := E)).out 3 1).mp
  refine ⟨inferInstance,fun x => ⟨?_,?_⟩⟩
  · rintro ⟨m,rfl⟩ p hp _
    exact ⟨m,1,p.ne_top_iff_one.mp hp.ne_top,one_smul _ _⟩
  intro hx
  let e := IsLocalizedModule.iso (nonZeroDivisors S) E.subtype
  have he (m : E) : e (LocalizedModule.mkLinearMap (nonZeroDivisors S) E m) = m.val := by
    change e (LocalizedModule.mk m 1) = E.subtype m
    rw [← IsLocalizedModule.iso_symm_apply (nonZeroDivisors S) E.subtype m]
    exact e.apply_symm_apply _
  have hm : e x ∈ E := by
    apply h
    intro q hq hq'
    obtain ⟨y,a,ha,hy⟩ := hx q hq hq'
    refine ⟨a,ha,?_⟩
    rw [← map_smul,hy,he]
    exact y.property
  exact ⟨⟨e x,hm⟩,e.injective (he _)⟩

theorem fieldCoordinates (E : Submodule S L)
    [IsLocalizedModule (nonZeroDivisors S) E.subtype] (w : Dual S E)
    [Module.Finite H L] (φ : L →ₗ[H] H) (hφ : ∃ t, φ t ≠ 0) :
    ∃ a : L, ∀ x : E, φ (a*x.val) = algebraMap S H (w x) := by
  let v := IsLocalizedModule.mapExtendScalars (nonZeroDivisors S) E.subtype
    (Algebra.linearMap S H) H w
  obtain ⟨a,ha⟩ := fieldDual (algebraMap H L) (RingHom.finite_algebraMap.mpr inferInstance)
    φ.toAddMonoidHom v.toAddMonoidHom
    (fun x y => by change φ _ = _;rw [← Algebra.smul_def,map_smul,smul_eq_mul]; rfl)
    (fun x y => by change v _ = _;rw [← Algebra.smul_def,map_smul,smul_eq_mul]; rfl) hφ
  refine ⟨a,fun x => ?_⟩
  change φ.toAddMonoidHom (a*E.subtype x) = _
  rw [ha]
  change v (E.subtype x) = _
  unfold v
  rw [IsLocalizedModule.mapExtendScalars_apply_apply,IsLocalizedModule.map_apply]
  rfl

end BCHM.Adjunction.Duality
end
