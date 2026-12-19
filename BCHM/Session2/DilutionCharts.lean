module

public import BCHM.Session2.DilutionJets
public import BCHM.Divisors
import BCHM.Session1.Restriction
public import StacksFrontier.AlgebraicGeometry.Variety.Smooth.RegularStalk
public import StacksFrontier.RingTheory.RegularLocalRing.UniqueFactorization
public import Mathlib.RingTheory.Jacobson.Ring

/-!
# Uniform order of sections over a finite affine cover
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Dilution
variable {k : Type u} [Field k] [IsAlgClosed k] {X : Variety k}
attribute [local instance] Variety.scalars

private theorem rationalPoint {A : Type u} [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (I : Ideal A) [I.IsMaximal] :
    ∃ x : A →ₐ[k] k, RingHom.ker x = I := by
  let : Field (A ⧸ I) := Ideal.Quotient.field I
  have := finite_of_finite_type_of_isJacobsonRing k (A ⧸ I)
  let φ : (A ⧸ I) →ₐ[k] k := IsAlgClosed.lift
  refine ⟨φ.comp (Ideal.Quotient.mkₐ k I), ?_⟩
  ext a
  have hinj : Function.Injective φ := φ.injective
  rw [RingHom.mem_ker, AlgHom.comp_apply, ← map_zero φ, hinj.eq_iff]
  exact Ideal.Quotient.eq_zero_iff_mem

omit [IsAlgClosed k] in
private theorem normalSmooth (hx : Smooth X.toSpec) : IsNormal X.S := by
  refine ⟨fun _ => inferInstance, fun x => ?_⟩
  have := isRegularLocalRing_stalk_of_smooth_over_field X.toSpec x
  have := IsRegularLocalRing.uniqueFactorizationMonoid (X.S.presheaf.stalk x)
  infer_instance

private abbrev chartMap (X : Variety k) (U : X.S.Opens) : k →+* Γ(X.S, U) :=
  (X.toSpec.appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom

omit [IsAlgClosed k] in
private theorem smoothChart (hx : Smooth X.toSpec) (U : X.S.Opens)
    (hu : IsAffineOpen U) : (chartMap X U).Smooth :=
  RingHom.Smooth.comp (RingHom.Smooth.of_bijective
    ((Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv.bijective))
    (X.toSpec.smooth_appLE (isAffineOpen_top _) hu le_top)

private def chartInclusion (X : Variety k) (U : X.S.Opens) [Nonempty U] :
    letI := (chartMap X U).toAlgebra
    Γ(X.S, U) →ₐ[k] X.F := by
  letI := (chartMap X U).toAlgebra
  refine { (X.S.germToFunctionField U).hom with commutes' := ?_ }
  intro r
  have h : (X.toSpec.appLE ⊤ U le_top ≫ X.S.germToFunctionField U) =
      X.toSpec.appTop ≫ X.S.germToFunctionField ⊤ := by
    unfold Scheme.Hom.appLE Scheme.germToFunctionField
    rw [Category.assoc, X.S.presheaf.germ_res]
    rfl
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h)
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv r)

private theorem chartBound (hx : Smooth X.toSpec) (U : X.S.Opens)
    (hu : IsAffineOpen U) [Nonempty U] {ι : Type*} [Fintype ι] (g : ι → Γ(X.S, U)) :
    letI := (chartMap X U).toAlgebra
    ∃ b : ℕ, ∀ c : ι → k, (∑ i, c i • g i) ≠ 0 →
      ∀ x : X.S, ∀ h : x ∈ U, IsClosed ({x} : Set X.S) →
      X.S.presheaf.germ U x h (∑ i, c i • g i) ∉ IsLocalRing.maximalIdeal _ ^ b := by
  let := (chartMap X U).toAlgebra
  have : Algebra.Smooth k Γ(X.S, U) := (smoothChart hx U hu).toAlgebra
  have : IsNoetherianRing Γ(X.S, U) := Algebra.FiniteType.isNoetherianRing k _
  have : IsDomain Γ(X.S, U) := IsIntegral.component_integral U
  obtain ⟨b, hb⟩ := affineOrderBound (k := k) g
  refine ⟨b, ?_⟩
  intro c hs x h hcl
  let P := (hu.primeIdealOf ⟨x, h⟩).asIdeal
  have hmax : P.IsMaximal := hu.primeIdealOf_isMaximal_of_isClosed ⟨x, h⟩ hcl
  obtain ⟨y, hy⟩ := rationalPoint (k := k) P
  let : Algebra Γ(X.S, U) (X.S.presheaf.stalk x) := X.S.presheaf.algebra_section_stalk ⟨x, h⟩
  have : IsLocalization.AtPrime (X.S.presheaf.stalk x) P := hu.isLocalization_stalk ⟨x, h⟩
  have he := hb c hs y
  rw [hy, ← IsLocalization.AtPrime.under_maximalIdeal_pow P (X.S.presheaf.stalk x)] at he
  exact he

omit [IsAlgClosed k] in
private theorem regularSection (hx : IsNormal X.S) {U : X.S.Opens} [Nonempty U]
    (D : Divisor X) (f : X.F) (hf : EquationOn D U f) (s : X.F) (hs : IsSection D ⊤ 1 s) :
    ∃ t : Γ(X.S, U), X.S.germToFunctionField U t = f*s := by
  by_cases h : s = 0
  · exact ⟨0, by simp [h]⟩
  apply (regularInCodimensionOne hx U (f*s) _).exists
  intro P hp
  have hle := (unroundedSectionTest D ⊤ 1 s h).mp hs P trivial
  rw [Nat.cast_one, one_mul, hf.2 P hp, add_comm] at hle
  unfold ord at hle ⊢
  rw [Scheme.ord_mul hf.1 h]
  exact_mod_cast hle

omit [IsAlgClosed k] in
private theorem boundChangeEquation (hx : IsNormal X.S) {U : X.S.Opens} [Nonempty U]
    (D : Divisor X) (f : X.F) (hf : EquationOn D U f) (s : X.F) (hs : IsSection D ⊤ 1 s)
    (x : X.S) (hxU : x ∈ U) (t : X.F) (ht : LocalEquation D x t)
    (g : Γ(X.S, U)) (hg : X.S.germToFunctionField U g = f*s) (b : ℕ)
    (hb : X.S.presheaf.germ U x hxU g ∉ IsLocalRing.maximalIdeal _ ^ b) :
    ∃ z : X.S.presheaf.stalk x,
      algebraMap (X.S.presheaf.stalk x) X.S.functionField z = t*s ∧
      z ∉ IsLocalRing.maximalIdeal _ ^ b := by
  obtain ⟨V, hxV, ht⟩ := ht
  have : Nonempty V := ⟨⟨x, hxV⟩⟩
  have : Nonempty (U ⊓ V : X.S.Opens) := ⟨⟨x, hxU, hxV⟩⟩
  obtain ⟨u, hu⟩ := regularSection hx D t ht s hs
  obtain ⟨v, hv, _⟩ := regularInCodimensionOne hx (U ⊓ V) (f/t) (by
    intro P hp
    have he : ord P f = ord P t := Int.cast_injective (α := ℝ)
      ((hf.2 P hp.1).symm.trans (ht.2 P hp.2))
    unfold ord at he ⊢
    rw [Scheme.ord_div _ hf.1 ht.1, he, sub_self])
  refine ⟨X.S.presheaf.germ V x hxV u, by rw [X.S.algebraMap_germ_eq_germToFunctionField, hu], ?_⟩
  have hxUV : x ∈ U ⊓ V := ⟨hxU, hxV⟩
  have he : X.S.presheaf.germ U x hxU g =
      X.S.presheaf.germ (U ⊓ V) x hxUV v * X.S.presheaf.germ V x hxV u := by
    apply IsFractionRing.injective (X.S.presheaf.stalk x) X.S.functionField
    rw [map_mul, X.S.algebraMap_germ_eq_germToFunctionField,
      X.S.algebraMap_germ_eq_germToFunctionField, X.S.algebraMap_germ_eq_germToFunctionField,
      hg, hu, hv, ← mul_assoc, div_mul_cancel₀ _ ht.1]
  rw [he] at hb
  exact fun h => hb (Ideal.mul_mem_left _ _ h)

private def BoundedOn (D : Divisor X) (V : Submodule k X.F) (U : X.S.Opens) (b : ℕ) : Prop :=
  ∀ s ∈ V, s ≠ 0 → ∀ x ∈ U, IsClosed ({x} : Set X.S) →
    ∀ t : X.F, LocalEquation D x t → ∃ z : X.S.presheaf.stalk x,
      algebraMap (X.S.presheaf.stalk x) X.S.functionField z = t*s ∧
      z ∉ IsLocalRing.maximalIdeal _ ^ b

private theorem localBound (hx : Smooth X.toSpec) (hn : IsNormal X.S) (D : Divisor X)
    (V : Submodule k X.F) [Module.Finite k V] (hsec : ∀ s ∈ V, IsSection D ⊤ 1 s)
    (U : X.S.Opens) (hu : IsAffineOpen U) [Nonempty U]
    (f : X.F) (hf : EquationOn D U f) :
    ∃ b : ℕ, BoundedOn D V U b := by
  let e := Module.finBasis k V
  choose g hg using fun i => regularSection hn D f hf (e i).val (hsec _ (e i).property)
  let := (chartMap X U).toAlgebra
  obtain ⟨b, hb⟩ := chartBound hx U hu g
  refine ⟨b, ?_⟩
  intro s hs hs' x hxU hcl t ht
  let c := fun i => e.repr ⟨s, hs⟩ i
  have hsum : ∑ i, c i • (e i).val = s := by
    simpa only [map_sum, map_smul, Submodule.subtype_apply, c] using
      congrArg V.subtype (e.sum_repr ⟨s, hs⟩)
  have he : X.S.germToFunctionField U (∑ i, c i • g i) = f*s := by
    change chartInclusion X U (∑ i, c i • g i) = _
    have heach (i) : chartInclusion X U (g i) = f*(e i).val := hg i
    simp only [map_sum, map_smul, heach, ← mul_smul_comm, ← Finset.mul_sum, hsum]
  have hne : (∑ i, c i • g i) ≠ 0 :=
    fun heq => mul_ne_zero hf.1 hs' (by rw [← he, heq]; simp)
  exact boundChangeEquation hn D f hf s (hsec _ hs) x hxU t ht _ he b (hb c hne x hxU hcl)

/-- Uniform bound independent of the local trivialisation, obtained by taking the
maximum over a finite affine cover. -/
theorem sectionOrderBound (hx : Smooth X.toSpec) (D : Divisor X) (hcart : Cartier D)
    (V : Submodule k X.F) [Module.Finite k V] (hsec : ∀ s ∈ V, IsSection D ⊤ 1 s) :
    ∃ b : ℕ, ∀ s ∈ V, s ≠ 0 → ∀ x : X.S, IsClosed ({x} : Set X.S) →
      ∀ t : X.F, LocalEquation D x t → ∃ z : X.S.presheaf.stalk x,
        algebraMap (X.S.presheaf.stalk x) X.S.functionField z = t*s ∧
        z ∉ IsLocalRing.maximalIdeal _ ^ b := by
  have := X.compact
  have hn := normalSmooth hx
  have hloc : ∀ y : X.S, ∃ U : X.S.Opens, y ∈ U ∧ ∃ b, BoundedOn D V U b := by
    intro y
    obtain ⟨W, f, hyW, hf, he⟩ := hcart y
    obtain ⟨U, hu, hyU, hUW⟩ := exists_isAffineOpen_mem_and_subset hyW
    have : Nonempty U := ⟨⟨y, hyU⟩⟩
    exact ⟨U, hyU, localBound hx hn D V hsec U hu f ⟨hf, fun P hp => he P (hUW hp)⟩⟩
  choose U hU he using hloc
  choose b hb using he
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun y => (U y : Set X.S))
    (fun y => (U y).isOpen) (fun y _ => Set.mem_iUnion.mpr ⟨y, hU y⟩)
  refine ⟨F.sup b, ?_⟩
  intro s hs hs' x hcl t ht
  obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (hF (Set.mem_univ x))
  obtain ⟨hy', hxy⟩ := Set.mem_iUnion.mp hy
  obtain ⟨z, hz, hz'⟩ := hb y s hs hs' x hxy hcl t ht
  exact ⟨z, hz, fun h => hz' (Ideal.pow_le_pow_right (Finset.le_sup (f := b) hy') h)⟩

/-! The same bound on a smooth closed subscheme. The restriction need
only be nonzero in each local ring. -/

variable {Y : Scheme.{u}}

private theorem localJetBound (f : Y ⟶ X.S) [IsClosedImmersion f]
    (hy : Smooth (f ≫ X.toSpec)) (U : X.S.Opens) (hu : IsAffineOpen U)
    {ι : Type*} [Fintype ι] (g : ι → Γ(X.S,U)) :
    letI := (chartMap X U).toAlgebra
    ∃ b : ℕ, ∀ c : ι → k, ∀ y : Y, ∀ h : f y ∈ U, IsClosed ({f y} : Set X.S) →
      let z := f.stalkMap y (X.S.presheaf.germ U (f y) h (∑ i, c i • g i))
      z ≠ 0 → z ∉ IsLocalRing.maximalIdeal _ ^ b := by
  let := (chartMap X U).toAlgebra
  let V := f ⁻¹ᵁ U
  have hv : IsAffineOpen V := hu.preimage f
  let φ := (f.app U).hom
  let α := φ.comp (chartMap X U)
  let := α.toAlgebra
  have hα : α.Smooth := by
    have hcomp : X.toSpec.appLE ⊤ U le_top ≫ f.app U =
        (f ≫ X.toSpec).appLE ⊤ V le_top := by
      rw [f.app_eq_appLE]
      exact Scheme.Hom.appLE_comp_appLE f X.toSpec ⊤ U (f ⁻¹ᵁ U) le_top le_rfl
    have heq : α = ((f ≫ X.toSpec).appLE ⊤ V le_top).hom.comp
        (Scheme.ΓSpecIso (.of k)).inv.hom := by rw [← hcomp]; rfl
    rw [heq]
    exact RingHom.Smooth.comp (RingHom.Smooth.of_bijective
      ((Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv.bijective))
      ((f ≫ X.toSpec).smooth_appLE (isAffineOpen_top _) hv le_top)
  have : Algebra.Smooth k Γ(Y,V) := hα.toAlgebra
  have : IsNoetherianRing Γ(Y,V) := Algebra.FiniteType.isNoetherianRing k _
  let ψ : Γ(X.S,U) →ₐ[k] Γ(Y,V) := { φ with commutes' := fun _ => rfl }
  obtain ⟨b,hb⟩ := uniformJets (k := k) (fun i => ψ (g i))
  refine ⟨b,fun c y h hcl => ?_⟩
  have hcl' : IsClosed ({y} : Set Y) := by
    have he : f ⁻¹' ({f y} : Set X.S) = {y} := by
      ext z
      exact f.isClosedEmbedding.injective.eq_iff
    exact he ▸ hcl.preimage f.continuous
  have hV : y ∈ V := h
  let P := (hv.primeIdealOf ⟨y,hV⟩).asIdeal
  have hmax : P.IsMaximal := hv.primeIdealOf_isMaximal_of_isClosed ⟨y,hV⟩ hcl'
  obtain ⟨w,hw⟩ := rationalPoint (k := k) P
  let : Algebra Γ(Y,V) (Y.presheaf.stalk y) := Y.presheaf.algebra_section_stalk ⟨y,hV⟩
  have : IsLocalization.AtPrime (Y.presheaf.stalk y) P := hv.isLocalization_stalk ⟨y,hV⟩
  have : IsRegularLocalRing (Y.presheaf.stalk y) :=
    isRegularLocalRing_stalk_of_smooth_over_field (f ≫ X.toSpec) y
  have := IsRegularLocalRing.isDomain (Y.presheaf.stalk y)
  have hmem (m : ℕ) : (∑ i, c i • ψ (g i)) ∈ RingHom.ker w ^ m ↔
      f.stalkMap y (X.S.presheaf.germ U (f y) h (∑ i, c i • g i)) ∈
        IsLocalRing.maximalIdeal _ ^ m := by
    rw [hw,← IsLocalization.AtPrime.under_maximalIdeal_pow P (Y.presheaf.stalk y),
      f.germ_stalkMap_apply]
    have he : ∑ i, c i • ψ (g i) = ψ (∑ i, c i • g i) := by simp
    rw [he]
    rfl
  intro z hn hbad
  apply hb c w _ ((hmem _).mpr hbad)
  by_contra! hm
  apply hn
  rw [← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isDomain _
    (IsLocalRing.maximalIdeal.isMaximal _).ne_top]
  exact Ideal.mem_iInf.mpr (fun m => (hmem m).mp (hm m))

private theorem avoidGerm (hn : IsNormal X.S) (f : Y ⟶ X.S)
    (A : Divisor X) (U : X.S.Opens) [Nonempty U] (t : Γ(X.S,U))
    (ht : EquationOn A U (X.S.germToFunctionField U t))
    (y z : Y) (h : f y ∈ U) (hy : z ⤳ y) (hz : f z ∉ support A) :
    f.stalkMap y (X.S.presheaf.germ U (f y) h t) ≠ 0 := by
  have hzU := (hy.map f.continuous).mem_open U.isOpen h
  let V : X.S.Opens := ⟨_,(Session3.supportClosed A).isOpen_compl⟩
  obtain ⟨a,ha,ha'⟩ := Session1.germ_unit_of_order_zero hn (V := U ⊓ V)
    (x := f z) ⟨hzU,hz⟩ _ ht.1 (fun P hP => by
      have hp : P ∉ A.support := fun hs =>
        hP.2 (Set.mem_iUnion₂.mpr ⟨P,hs,subset_closure rfl⟩)
      exact_mod_cast ((ht.2 P hP.1).symm.trans (Finsupp.notMem_support_iff.mp hp)))
  have hu : X.S.presheaf.germ U (f z) hzU t = a := by
    apply IsFractionRing.injective _ X.S.functionField
    rw [X.S.algebraMap_germ_eq_germToFunctionField,ha']
  have he := TopCat.Presheaf.germ_stalkSpecializes Y.presheaf
    (show y ∈ f ⁻¹ᵁ U from h) hy
  intro hh
  rw [f.germ_stalkMap_apply] at hh
  have hh' : f.stalkMap z (X.S.presheaf.germ U (f z) hzU t) = 0 := by
    rw [f.germ_stalkMap_apply]
    have hcomp := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) (f.app U t)
    exact hcomp.symm.trans (by
      change Y.presheaf.stalkSpecializes hy (Y.presheaf.germ _ _ _ _) = _
      rw [hh]; exact map_zero (Y.presheaf.stalkSpecializes hy).hom)
  rw [hu] at hh'
  exact (ha.map (f.stalkMap z).hom).ne_zero hh'

private def RestrictedBound (f : Y ⟶ X.S) (D : Divisor X) (V : Submodule k X.F)
    (U : X.S.Opens) (b : ℕ) : Prop :=
  ∀ A : Divisor X, ∀ s ∈ V, Principal (A-D) s → ∀ y : Y, f y ∈ U →
    IsClosed ({f y} : Set X.S) → (∃ z : Y, z ⤳ y ∧ f z ∉ support A) →
      ∃ t : X.S.presheaf.stalk (f y), LocalEquation A (f y) (Graphs.germ X (f y) t) ∧
        f.stalkMap y t ∉ IsLocalRing.maximalIdeal _ ^ b

private theorem affineRestrictedBound (hn : IsNormal X.S) (f : Y ⟶ X.S)
    [IsClosedImmersion f] (hy : Smooth (f ≫ X.toSpec)) (D : Divisor X)
    (V : Submodule k X.F) [Module.Finite k V] (hsec : ∀ s ∈ V, IsSection D ⊤ 1 s)
    (U : X.S.Opens) (hu : IsAffineOpen U) [Nonempty U]
    (t : X.F) (ht : EquationOn D U t) : ∃ b, RestrictedBound f D V U b := by
  let e := Module.finBasis k V
  choose g hg using fun i => regularSection hn D t ht (e i).val (hsec _ (e i).property)
  let := (chartMap X U).toAlgebra
  obtain ⟨b, hb⟩ := localJetBound f hy U hu g
  refine ⟨b, ?_⟩
  rintro A s hs hp y hyU hcl ⟨z,hz,hz'⟩
  let c := fun i => e.repr ⟨s,hs⟩ i
  have hsum : ∑ i, c i • (e i).val = s := by
    simpa only [map_sum, map_smul, Submodule.subtype_apply, c] using
      congrArg V.subtype (e.sum_repr ⟨s, hs⟩)
  let r := ∑ i, c i • g i
  have he : X.S.germToFunctionField U r = t*s := by
    change chartInclusion X U (∑ i, c i • g i) = _
    have heach (i) : chartInclusion X U (g i) = t*(e i).val := hg i
    simp only [map_sum,map_smul,heach,← mul_smul_comm,← Finset.mul_sum,hsum]
  have hA : EquationOn A U (X.S.germToFunctionField U r) := by
    rw [he]
    refine ⟨mul_ne_zero ht.1 hp.1,fun P hP => ?_⟩
    have heq := hp.2 P
    rw [Finsupp.sub_apply,ht.2 P hP] at heq
    rw [ord,Scheme.ord_mul ht.1 hp.1,Int.cast_add,add_comm]
    exact sub_eq_iff_eq_add.mp heq
  exact ⟨X.S.presheaf.germ U _ hyU r,⟨U,hyU,by
    rw [Graphs.germ,X.S.algebraMap_germ_eq_germToFunctionField];exact hA⟩,
    hb c y hyU hcl (avoidGerm hn f A U r hA y z hyU hz hz')⟩

theorem restrictedSectionBound (hn : IsNormal X.S) (f : Y ⟶ X.S)
    [IsClosedImmersion f] (hy : Smooth (f ≫ X.toSpec)) (D : Divisor X) (hd : Cartier D)
    (V : Submodule k X.F) [Module.Finite k V] (hsec : ∀ s ∈ V, IsSection D ⊤ 1 s) :
    ∃ b : ℕ, ∀ A : Divisor X, ∀ s ∈ V, Principal (A-D) s → ∀ y : Y,
      IsClosed ({f y} : Set X.S) → (∃ z : Y, z ⤳ y ∧ f z ∉ support A) →
        ∃ t : X.S.presheaf.stalk (f y), LocalEquation A (f y) (Graphs.germ X (f y) t) ∧
          f.stalkMap y t ∉ IsLocalRing.maximalIdeal _ ^ b := by
  have := X.compact
  have hloc : ∀ w : X.S, ∃ U : X.S.Opens, w ∈ U ∧ ∃ b, RestrictedBound f D V U b := by
    intro w
    obtain ⟨W,t,hw,ht,he⟩ := hd w
    obtain ⟨U,hu,hwU,hUW⟩ := exists_isAffineOpen_mem_and_subset hw
    have : Nonempty U := ⟨⟨w,hwU⟩⟩
    exact ⟨U,hwU,affineRestrictedBound hn f hy D V hsec U hu t ⟨ht,fun P hP => he P (hUW hP)⟩⟩
  choose U hU he using hloc
  choose b hb using he
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover (fun y => (U y : Set X.S))
    (fun y => (U y).isOpen) (fun y _ => Set.mem_iUnion.mpr ⟨y,hU y⟩)
  refine ⟨F.sup b,fun A s hs hp y hcl hz => ?_⟩
  obtain ⟨w,hw⟩ := Set.mem_iUnion.mp (hF (Set.mem_univ (f y)))
  obtain ⟨hw',hyU⟩ := Set.mem_iUnion.mp hw
  obtain ⟨t,ht,ht'⟩ := hb w A s hs hp y hyU hcl hz
  exact ⟨t,ht,fun h => ht' (Ideal.pow_le_pow_right (Finset.le_sup (f := b) hw') h)⟩

end BCHM.Dilution
end
end
