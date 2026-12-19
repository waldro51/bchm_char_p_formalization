module
public import BCHM.Session2.AdjunctionPower
public import BCHM.Session2.AdjunctionConductor
public import BCHM.Session2.LocalOrders
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import BCHM.Divisors
import Mathlib.Algebra.CharP.Algebra
import StacksFrontier.AlgebraicGeometry.NormalExtension.Basic
import Mathlib.Tactic.NormNum
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! Apply the power descent criterion on affine charts where the reduced
branch is set-theoretically principal. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Adjunction
open Comparison
variable {k : Type u} [Field k] {X Y : Variety k} {P : Prime X} {p : ℕ}

theorem affineHeight {U : X.S.Opens} (hu : IsAffineOpen U) (x : X.S) (hx : x ∈ U) :
    (hu.primeIdealOf ⟨x,hx⟩).asIdeal.height = Order.coheight x := by
  let := X.S.presheaf.algebra_section_stalk (⟨x,hx⟩ : U)
  have := hu.isLocalization_stalk ⟨x,hx⟩
  apply WithBot.coe_injective
  rw [← IsLocalization.AtPrime.ringKrullDim_eq_height _ (X.S.presheaf.stalk x)]
  exact ringKrullDim_stalk_eq_coheight _

theorem affineKer (ν : Normalization P Y) {U : X.S.Opens} (hu : IsAffineOpen U)
    (hp : P.val ∈ U) :
    RingHom.ker (ν.ι.app U).hom = (hu.primeIdealOf ⟨P.val,hp⟩).asIdeal := by
  have hv : genericPoint Y.S ∈ ν.ι ⁻¹ᵁ U := by
    change ν.ι (genericPoint Y.S) ∈ U
    rwa [ν.generic]
  have : Nonempty (ν.ι ⁻¹ᵁ U) := ⟨⟨_,hv⟩⟩
  ext x
  apply not_iff_not.mp
  rw [RingHom.mem_ker,← hu.mem_basicOpen_iff_notMem_primeIdealOf]
  change ν.ι.app U x ≠ 0 ↔ P.val ∈ X.S.basicOpen x
  rw [← ν.generic,← show genericPoint Y.S ∈ ν.ι ⁻¹ᵁ X.S.basicOpen x ↔
      ν.ι (genericPoint Y.S) ∈ X.S.basicOpen x from Iff.rfl,
    ν.ι.preimage_basicOpen,Y.S.mem_basicOpen _ _ hv]
  change ν.ι.app U x ≠ 0 ↔ IsUnit (Y.S.germToFunctionField _ (ν.ι.app U x))
  rw [isUnit_iff_ne_zero,map_ne_zero_iff _ (Y.S.germToFunctionField_injective _)]

theorem affineSupport (hx : IsNormal X.S) (D : Divisor X) (hd : 0 ≤ D) {U : X.S.Opens}
    (hu : IsAffineOpen U) [Nonempty U] (m : ℕ) (hm : 0 < m)
    (t : X.F) (ht : t ≠ 0) (ho : ∀ Q : Prime X, Q.val ∈ U → (m • D) Q = (ord Q t : ℝ)) :
    ∃ f : Γ(X.S,U), f ≠ 0 ∧
      (∀ P : Prime X, ∀ hp : P.val ∈ U, D P ≠ 0 → f ∈ (hu.primeIdealOf ⟨P.val,hp⟩).asIdeal) ∧
      ∀ b, (∀ P : Prime X, ∀ hp : P.val ∈ U, D P ≠ 0 → b ∈ (hu.primeIdealOf ⟨P.val,hp⟩).asIdeal) →
        b ∈ (Ideal.span {f}).radical := by
  obtain ⟨f,hf,_⟩ := regularInCodimensionOne hx U t (fun Q hQ => by
    have h : (0:ℝ) ≤ ord Q t := by
      rw [← ho Q hQ]
      exact (show 0 ≤ m • D from nsmul_nonneg hd m) Q
    exact_mod_cast h)
  have hf0 : f ≠ 0 := fun hz => ht (hf.symm.trans (by rw [hz,map_zero]))
  refine ⟨f,hf0,?_,?_⟩
  · intro P hp hP
    by_contra hn
    have hmem := (hu.mem_basicOpen_iff_notMem_primeIdealOf ⟨P.val,hp⟩ f).mpr hn
    have hh := Scheme.ord_algebraMap_eq_zero_of_isUnit ((X.S.mem_basicOpen _ _ hp).mp hmem)
    rw [X.S.algebraMap_germ_eq_germToFunctionField hp,hf] at hh
    have he := ho P hp
    exact hP (by simpa [ord,hh,nsmul_eq_mul,hm.ne'] using he)
  intro b hb
  rw [Ideal.radical_eq_sInf,Ideal.mem_sInf]
  rintro J ⟨hle,hJ⟩
  obtain ⟨x,he⟩ := hu.isoSpec.hom.surjective (⟨J,hJ⟩ : PrimeSpectrum Γ(X.S,U))
  have hj : (hu.primeIdealOf ⟨x.val,x.property⟩).asIdeal = J := congrArg PrimeSpectrum.asIdeal he
  by_contra hn
  rw [← hj] at hn hle
  have hv := (hu.mem_basicOpen_iff_notMem_primeIdealOf _ b).mpr hn
  obtain ⟨u,hu',hu''⟩ := Session1.germ_unit_of_order_zero hx
    (show x.val ∈ X.S.basicOpen b from hv) t ht (fun Q hQ => by
      have hu' := X.S.basicOpen_le b hQ
      have hz : D Q = 0 := by
        by_contra hn'
        exact (hu.mem_basicOpen_iff_notMem_primeIdealOf ⟨Q.val,hu'⟩ b).mp hQ (hb Q hu' hn')
      simpa [hz] using (ho Q hu').symm)
  have heq : X.S.presheaf.germ U x.val x.property f = u := by
    apply IsFractionRing.injective (X.S.presheaf.stalk x.val) X.S.functionField
    rw [X.S.algebraMap_germ_eq_germToFunctionField x.property,hf,hu'']
  exact (hu.mem_basicOpen_iff_notMem_primeIdealOf _ f).mp
    ((X.S.mem_basicOpen f _ x.property).mpr (heq.symm ▸ hu')) (hle (Ideal.mem_span_singleton_self _))

private theorem affineZero (hx : IsNormal X.S) (P : Prime X) {U : X.S.Opens}
    (hu : IsAffineOpen U) (hp : P.val ∈ U) [Nonempty U] (m : ℕ) (hm : 0 < m)
    (t : X.F) (ht : t ≠ 0) (ho : ∀ Q : Prime X, Q.val ∈ U →
      (m • P.divisor) Q = (ord Q t : ℝ)) :
    ∃ f : Γ(X.S,U), f ≠ 0 ∧ f ∈ (hu.primeIdealOf ⟨P.val,hp⟩).asIdeal ∧
      (hu.primeIdealOf ⟨P.val,hp⟩).asIdeal ≤ (Ideal.span {f}).radical := by
  obtain ⟨f,hf,hf',hf''⟩ := affineSupport hx P.divisor (primeEffective P) hu m hm t ht ho
  refine ⟨f,hf,hf' P hp (by simp [Prime.divisor]),fun b hb => hf'' b ?_⟩
  intro Q hQ hn
  by_cases h : P = Q
  · subst Q; exact hb
  exact (hn (by simp [Prime.divisor,h])).elim

def LiftInTwo (ν : Normalization P Y) : Prop :=
  ∀ (x : X.S), P.val ⤳ x → Order.coheight x = 2 → ∀ (b : Y.F),
    (∀ Q : Prime Y, ν.ι Q.val = x → 0 ≤ ord Q b) → b ∈ LocalImage ν 0 x

private theorem denominatorOn (ν : Normalization P Y) (hx : IsNormal X.S)
    (h : LiftInTwo ν) {U : X.S.Opens} (hu : IsAffineOpen U) (hp : P.val ∈ U)
    [Nonempty U] [Nonempty (ν.ι ⁻¹ᵁ U)] (t : Γ(Y.S,ν.ι ⁻¹ᵁ U))
    (J : Ideal Γ(X.S,U)) (hJ : J.IsPrime) (hj : J.height < 3) :
    ∃ a ∉ J, ∃ b : Γ(X.S,U), ν.ι.app U b = ν.ι.app U a * t := by
  by_cases hl : RingHom.ker (ν.ι.app U).hom ≤ J
  case neg =>
    obtain ⟨a,ha,ha'⟩ := Set.not_subset.mp hl
    exact ⟨a,ha',0,by rw [map_zero,show ν.ι.app U a = 0 from ha,zero_mul]⟩
  obtain ⟨x,he⟩ := hu.isoSpec.hom.surjective (⟨J,hJ⟩ : PrimeSpectrum Γ(X.S,U))
  have hj' : (hu.primeIdealOf ⟨x.val,x.property⟩).asIdeal = J := congrArg PrimeSpectrum.asIdeal he
  rw [affineKer ν hu hp,← hj'] at hl
  have hs : P.val ⤳ x.val := by
    have h₀ : hu.primeIdealOf ⟨P.val,hp⟩ ⤳ hu.primeIdealOf ⟨x.val,x.property⟩ :=
      (PrimeSpectrum.le_iff_specializes _ _).mp hl
    have hs := h₀.map hu.fromSpec.continuous
    rwa [hu.fromSpec_primeIdealOf,hu.fromSpec_primeIdealOf] at hs
  let z := Y.S.germToFunctionField _ t
  have hz : z ∈ LocalImage ν 0 x.val := by
    by_cases hp' : P.val = x.val
    · obtain ⟨a,r,hr,hs⟩ := ν.birational z
      refine ⟨a,?_,r,hr,hs⟩
      rw [← hp',← ν.generic,← hr]
      refine .inr fun Q hQ => ?_
      rw [Finsupp.zero_apply,add_zero]
      exact (Modification.identity X).pull_germ_nonneg Q hQ r
    have hlt := Order.coheight_add_one_le (show x.val < P.val from
      lt_iff_le_not_ge.mpr ⟨Scheme.le_iff_specializes.mpr hs,fun h' =>
        hp' (hs.antisymm (Scheme.le_iff_specializes.mp h')).eq⟩)
    rw [P.property] at hlt
    rw [← hj',affineHeight hu] at hj
    have he' : Order.coheight x.val = 2 := le_antisymm
      (by
        have : Order.coheight x.val < 2+1 := by norm_num; exact hj
        exact (ENat.lt_add_one_iff (by simp)).mp this)
      (by norm_num at hlt; exact hlt)
    apply h _ hs he' z
    intro Q hQ
    have hQ' : Q.val ∈ ν.ι ⁻¹ᵁ U := show ν.ι Q.val ∈ U from hQ.symm ▸ x.property
    unfold z
    rw [← Y.S.algebraMap_germ_eq_germToFunctionField hQ']
    have := primeDVR ν.normal Q
    exact (Scheme.exists_algebraMap_eq_iff_ord_nonneg (x := Q.val) _).mp ⟨_,rfl⟩
  obtain ⟨s,hreg,hr⟩ := hz
  obtain ⟨w,hw⟩ := regOfLocal hx hreg
  let := X.S.presheaf.algebra_section_stalk x
  have := hu.isLocalization_stalk x
  obtain ⟨⟨b,c⟩,hc⟩ := IsLocalization.surj (hu.primeIdealOf x).asIdeal.primeCompl w
  have hne : c.val ∉ J := hj' ▸ c.property
  have hm : s * X.S.germToFunctionField U c.val = X.S.germToFunctionField U b := by
    rw [← hw,← X.S.algebraMap_germ_eq_germToFunctionField x.property,
      ← X.S.algebraMap_germ_eq_germToFunctionField x.property,← map_mul]
    exact congrArg (algebraMap (X.S.presheaf.stalk x.val) X.S.functionField) hc
  refine ⟨c.val,hne,b,Y.S.germToFunctionField_injective _ ?_⟩
  have hrest := restrictMul (restrictChart ν U c.val) hr
  rw [mul_comm _ s,hm] at hrest
  rw [map_mul]
  exact restrictUnique (restrictChart ν U b) hrest


theorem chartPowers [CharP k p] (hp : p.Prime) (hx : IsNormal X.S)
    (ν : Normalization P Y) (h : LiftInTwo ν) {U : X.S.Opens} (hu : IsAffineOpen U)
    (hP : P.val ∈ U) [Nonempty U] [Nonempty (ν.ι ⁻¹ᵁ U)]
    (m : ℕ) (hm : 0 < m) (t : X.F) (ht : t ≠ 0) (ho : ∀ Q : Prime X,
      Q.val ∈ U → (m • P.divisor) Q = (ord Q t : ℝ)) (z : Γ(Y.S,ν.ι ⁻¹ᵁ U)) :
    ∃ e : ℕ, ∃ u : Γ(X.S,U), ν.ι.app U u = z^(p^e) := by
  have : Fact p.Prime := ⟨hp⟩
  have := X.locallyFiniteType
  let e := (Scheme.ΓSpecIso (CommRingCat.of k)).inv
  let a := X.toSpec.appLE ⊤ U (by simp)
  let : Algebra k Γ(X.S,U) := (a.hom.comp e.hom).toAlgebra
  have he : e.hom.FiniteType := .of_surjective _ (ConcreteCategory.bijective_of_isIso e).2
  have : Algebra.FiniteType k Γ(X.S,U) :=
    (X.toSpec.finiteType_appLE (isAffineOpen_top _) hu _).comp he
  have : IsNoetherianRing Γ(X.S,U) := Algebra.FiniteType.isNoetherianRing k _
  have : IsIntegrallyClosed Γ(X.S,U) :=
    (isNormal_iff_forall_affineOpen_normal _).mp hx ⟨U,hu⟩ (inferInstance : Nonempty U)
  have : CharP Γ(X.S,U) p := CharP.of_ringHom_of_ne_zero (algebraMap k Γ(X.S,U)) p hp.ne_zero
  obtain ⟨f,hf,hf',hf''⟩ := affineZero hx P hu hP m hm t ht ho
  refine Patch.affineDescent k p (ν.ι.app U).hom f hf ?_ ?_ ?_ z
    (denominatorOn ν hx h hu hP z)
  · rw [← RingHom.mem_ker,affineKer ν hu hP]; exact hf'
  · rwa [affineKer ν hu hP]
  · rw [affineKer ν hu hP,affineHeight hu,P.property]

theorem universalOfLift [CharP k p] (hp : p.Prime) (hx : IsNormal X.S)
    (ν : Normalization P Y) (hq : QCartier P.divisor) (h : LiftInTwo ν) :
    UniversallyInjective ν.ι := by
  have : Fact p.Prime := ⟨hp⟩
  have := ν.finite
  apply ((tfae_universallyInjective ν.ι).out 2 1).mp
  intro K hK g₁ g₂ eq
  change g₁ ≫ ν.ι = g₂ ≫ ν.ι at eq
  let x : Spec (.of K) := IsLocalRing.closedPoint K
  obtain ⟨m,hm,hc⟩ := hq
  obtain ⟨V,t,hxV,ht,ho⟩ := hc (ν.ι (g₁ x))
  obtain ⟨U,hu,hxU,huv⟩ := exists_isAffineOpen_mem_and_subset hxV
  have hP : P.val ∈ U := by
    rw [← ν.generic]
    exact (genericPoint_specializes (g₁ x)).mem_open (ν.ι ⁻¹ᵁ U).isOpen hxU
  have : Nonempty U := ⟨⟨_,hP⟩⟩
  have : Nonempty (ν.ι ⁻¹ᵁ U) := ⟨⟨g₁ x,hxU⟩⟩
  let W := ν.ι ⁻¹ᵁ U
  have hw := hu.preimage ν.ι
  have hr (g : Spec (.of K) ⟶ Y.S) (hg : g ≫ ν.ι = g₁ ≫ ν.ι) :
      ∃ a : Γ(Y.S,W) →+* K, Spec.map (CommRingCat.ofHom a) ≫ hw.fromSpec = g := by
    have hr' : Set.range g ⊆ Set.range hw.fromSpec := by
      rw [hw.range_fromSpec]
      rintro _ ⟨w,rfl⟩
      change (g ≫ ν.ι) w ∈ U
      rw [hg,show w = x from Subsingleton.elim (α := PrimeSpectrum K) _ _]
      exact hxU
    obtain ⟨a,ha⟩ := Scheme.Spec.map_surjective (IsOpenImmersion.lift hw.fromSpec g hr')
    exact ⟨a.unop.hom,by change Scheme.Spec.map a ≫ hw.fromSpec = _; rw [ha,IsOpenImmersion.lift_fac]⟩
  obtain ⟨a,ha⟩ := hr g₁ rfl
  obtain ⟨b,hb⟩ := hr g₂ eq.symm
  let ρ := (ν.ι.app U).hom
  have he : Spec.map (ν.ι.app U) ≫ hu.fromSpec = hw.fromSpec ≫ ν.ι := by
    rw [Scheme.Hom.app_eq_appLE]
    exact IsAffineOpen.SpecMap_appLE_fromSpec ν.ι hu hw le_rfl
  have hc (d : Γ(Y.S,W) →+* K) :
      (Spec.map (CommRingCat.ofHom d) ≫ hw.fromSpec) ≫ ν.ι =
      Spec.map (CommRingCat.ofHom (d.comp ρ)) ≫ hu.fromSpec := by
    rw [Category.assoc,← he,← Category.assoc,← Spec.map_comp]
    rfl
  rw [← ha,← hb,hc,hc,cancel_mono] at eq
  have hab : a.comp ρ = b.comp ρ := congrArg (fun d => d.unop.hom) (Scheme.Spec.map_injective eq)
  have : CharP K p := CharP.of_ringHom_of_ne_zero
    ((a.comp ρ).comp ((X.toSpec.appLE ⊤ U le_top).hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom)) p hp.ne_zero
  have heq : a = b := by
    ext z
    obtain ⟨d,v,hv⟩ := chartPowers hp hx ν h hu hP m hm t ht (fun Q hQ => ho Q (huv hQ)) z
    apply sub_eq_zero.mp
    apply eq_zero_of_pow_eq_zero (n := p^d)
    rw [sub_pow_char_pow,← map_pow,← map_pow,← hv,sub_eq_zero]
    exact DFunLike.congr_fun hab v
  rw [← ha,← hb,heq]

end BCHM.Adjunction
end
