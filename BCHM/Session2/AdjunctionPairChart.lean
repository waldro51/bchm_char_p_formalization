module
public import BCHM.Session2.AdjunctionPairLift
public import BCHM.Session2.AdjunctionFibre
public import BCHM.Session2.AdjunctionMinimum
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith

/-! Restrict sections over a chart to a normalized branch and lift
their ratios after multiplication by a common unit. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Adjunction.Duality
open Comparison Comparison.Frobenius

theorem heightUnder (S : Type u) [CommRing S] [IsDomain S] [IsIntegrallyClosed S]
    [IsNoetherianRing S] {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A] [Algebra S A] [Module.Finite S A] [FaithfulSMul S A]
    (J : Ideal A) [J.IsPrime] : (J.under S).height = J.height := by
  apply le_antisymm
  · rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (J.under S) J]
    exact le_add_of_nonneg_right bot_le
  let H := PrimeSpectrum.comap (algebraMap S A)
  have hm : StrictMono H := by
    intro A' B' h
    exact Ideal.IsIntegral.under_lt_under (R := S) (I := A'.asIdeal) (J := B'.asIdeal) h
  let P : PrimeSpectrum A := ⟨J,inferInstance⟩
  change P.asIdeal.height ≤ (H P).asIdeal.height
  rw [PrimeSpectrum.height_eq_orderHeight,PrimeSpectrum.height_eq_orderHeight]
  exact Order.height_le_height_apply_of_strictMono H hm P

variable {k : Type u} [Field k] {X Y : Variety k} {P : Prime X}
  {ν : Normalization P Y} {Q : Prime Y} {U : X.S.Opens} [Nonempty U]
  {D : Divisor X} {i : ℤ}

theorem chartReflexive (S : Type u) [CommRing S] [IsDomain S] [IsIntegrallyClosed S]
    [IsNoetherianRing S] [Algebra S Γ(X.S,U)] [Module.Finite S Γ(X.S,U)] [FaithfulSMul S Γ(X.S,U)]
    [Algebra S X.F] [IsScalarTower S Γ(X.S,U) X.F] (hx : IsNormal X.S) (hu : IsAffineOpen U)
    (D : Divisor X) [Module.Finite S ((chart hx U D).restrictScalars S)]
    [Module.IsTorsionFree S ((chart hx U D).restrictScalars S)]
    [IsLocalizedModule (nonZeroDivisors S) ((chart hx U D).restrictScalars S).subtype] :
    Module.IsReflexive S ((chart hx U D).restrictScalars S) := by
  have : IsNoetherianRing Γ(X.S,U) := IsLocallyNoetherian.component_noetherian ⟨U,hu⟩
  apply reflexiveOfOrders
  intro z hz
  by_cases hz0 : z = 0
  · rw [hz0];exact Submodule.zero_mem _
  apply onOfOrd
  intro R hr
  let J := (hu.primeIdealOf ⟨R.val,hr⟩).asIdeal
  have hJ : (J.under S).height = 1 :=
    (heightUnder S J).trans ((affineHeight hu R.val hr).trans R.property)
  obtain ⟨a,ha,h⟩ := hz (J.under S) inferInstance hJ
  let t := algebraMap S Γ(X.S,U) a
  have ht : R.val ∈ X.S.basicOpen t := (hu.mem_basicOpen_iff_notMem_primeIdealOf
    ⟨R.val,hr⟩ t).mpr ha
  obtain ⟨ht₀,ho⟩ := sectionOrder R ht
  have h' : algebraMap _ X.F t * z ∈ chart hx U D := by
    unfold t
    rw [← Algebra.smul_def,algebraMap_smul]
    exact h
  have hval := (h' R.val hr).resolve_left (mul_ne_zero ht₀ hz0) R (specializes_refl _)
  unfold ord at *
  rwa [Scheme.ord_mul ht₀ hz0,ho,zero_add] at hval

variable [Nonempty (ν.ι ⁻¹ᵁ U)]

def branchMap (ν : Normalization P Y) (U : X.S.Opens) [Nonempty (ν.ι ⁻¹ᵁ U)] :
    Γ(X.S,U) →+* Y.F :=
  (Y.S.germToFunctionField _).hom.comp (ν.ι.app U).hom

theorem branchUnit (ν : Normalization P Y) (Q : Prime Y) {a : Γ(X.S,U)}
    [Nonempty (ν.ι ⁻¹ᵁ U)] (ha : ν.ι Q.val ∈ X.S.basicOpen a) :
    branchMap ν U a ≠ 0 ∧ ord Q (branchMap ν U a) = 0 := by
  have h : Q.val ∈ ν.ι ⁻¹ᵁ X.S.basicOpen a := ha
  rw [ν.ι.preimage_basicOpen] at h
  exact sectionOrder Q h

theorem Value.optimal (hx : IsNormal X.S) (hu : IsAffineOpen U) (hq : ν.ι Q.val ∈ U)
    (h : Value ν Q D i) :
    ∃ t ∈ chart hx U D, ∃ z : Y.F, RestrictsFunction ν.ι t z ∧ z ≠ 0 ∧ ord Q z = -i := by
  obtain ⟨z,⟨f,hf,hz⟩,hz',ho⟩ := h.1
  obtain ⟨a,ha,ha'⟩ := clearAt hx hu hq f hf
  obtain ⟨ha₀,ho'⟩ := branchUnit ν Q ha
  refine ⟨_,ha',branchMap ν U a * z,restrictMul (restrictChart ν U a) hz,mul_ne_zero ha₀ hz',?_⟩
  unfold ord at *
  rw [Scheme.ord_mul ha₀ hz',ho',zero_add,ho]

theorem chartRestrict (hx : IsNormal X.S) (ν : Normalization P Y) (hp : P.val ∈ U)
    (hd : D P = 0) {z : X.F} (hz : z ∈ chart hx U D) :
    ∃ w : Y.F, RestrictsFunction ν.ι z w := by
  apply restrictOfReg
  by_cases h : z = 0
  · exact ⟨0,(map_zero _).trans h.symm⟩
  have := primeStalkDVR hx P
  apply (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mpr
  have h₀ := (hz _ hp).resolve_left h P (specializes_refl _)
  rw [hd,add_zero] at h₀
  exact_mod_cast h₀

theorem chartKernel (hx : IsNormal X.S) (ν : Normalization P Y) (hp : P.val ∈ U)
    (hd : D P = 0) {z : X.F} (hz : z ∈ chart hx U D) :
    RestrictsFunction ν.ι z 0 ↔ z ∈ chart hx U (D - P.divisor) := by
  by_cases h : z = 0
  · subst z
    exact iff_of_true ⟨0,map_zero _,map_zero (ν.ι.stalkMap _).hom⟩ (Submodule.zero_mem _)
  rw [restrictZeroIff hx ν h]
  constructor
  · intro ht
    apply onOfOrd
    intro T hT
    by_cases he : P = T
    · subst T
      simp only [Finsupp.sub_apply,Prime.divisor,Finsupp.single_eq_same,hd,zero_sub,← sub_eq_add_neg,sub_nonneg]
      exact_mod_cast ht
    simpa [Prime.divisor,he] using (hz _ hT).resolve_left h T (specializes_refl _)
  intro ht
  have h₀ := (ht _ hp).resolve_left h P (specializes_refl _)
  simp only [Finsupp.sub_apply,Prime.divisor,Finsupp.single_eq_same,hd,zero_sub,← sub_eq_add_neg,sub_nonneg] at h₀
  exact_mod_cast h₀

theorem liftRatio (hx : IsNormal X.S) (hu : IsAffineOpen U) (hq : ν.ι Q.val ∈ U)
    (hr : ∀ z : Y.F, 0 ≤ ord Q z → z ∈ LocalImage ν 0 (ν.ι Q.val))
    (v : Value ν Q D i) {w : Y.F} (hw : w ≠ 0) (ho : ord Q w = -i)
    {z : Y.F} (hz : z ∈ LocalImage ν D (ν.ι Q.val)) :
    ∃ b ∉ (hu.primeIdealOf ⟨_,hq⟩).asIdeal, ∃ a : Γ(X.S,U),
      branchMap ν U a = branchMap ν U b * (z/w) := by
  have h₁ : 0 ≤ ord Q (z/w) := by
    by_cases h : z = 0
    · simp [h,ord]
    unfold ord
    rw [Scheme.ord_div _ h hw,sub_nonneg,← show ord Q w = Scheme.ord w Q.val from rfl,ho]
    exact v.2 _ hz h
  obtain ⟨u,hu₀,hz'⟩ := hr _ h₁
  obtain ⟨b,a,hb,ha⟩ := clearRegular hx hu hq hu₀
  have he := restrictMul (restrictChart ν U b) hz'
  change RestrictsFunction ν.ι (algebraMap _ X.F b*u) _ at he
  rw [ha] at he
  exact ⟨b,(hu.mem_basicOpen_iff_notMem_primeIdealOf ⟨_,hq⟩ b).mp hb,
    a,restrictUnique (restrictChart ν U a) he⟩

end BCHM.Adjunction.Duality
end
