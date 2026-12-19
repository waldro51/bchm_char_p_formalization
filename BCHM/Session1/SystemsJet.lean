module

public import BCHM.Dilution
import BCHM.Session2.DilutionJets
import BCHM.Session1.SystemsOrders
import BCHM.Session3.ValRegular
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.RingTheory.Smooth.Locus
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.SmoothLocus
import StacksFrontier.RingTheory.Smooth.RegularLocalRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Uniform bounds on the orders of general members at all boundary strata. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Bounded
variable {k : Type u} [Field k] {X : Variety k} {ι : Type} [Fintype ι]

section Affine
variable {A : Type u} [CommRing A] [Algebra k A]

private theorem detectLinear {V : Type u} [AddCommGroup V] [Module k V]
    (g : ι → V) (hg : ∃ i, g i ≠ 0) :
    ∃ F : MvPolynomial ι k, F ≠ 0 ∧
      ∀ c : ι → k, MvPolynomial.eval c F ≠ 0 → (∑ i, c i • g i) ≠ 0 := by
  obtain ⟨j,hj⟩ := hg
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one k hj
  let F := ∑ i, MvPolynomial.X i * MvPolynomial.C (φ (g i))
  have he (c : ι → k) : MvPolynomial.eval c F = φ (∑ i, c i • g i) := by
    simp [F]
  refine ⟨F,fun h => ?_,fun c hc hz => hc (by rw [he,hz,map_zero])⟩
  have hval := he (Pi.single j 1)
  rw [h,map_zero] at hval
  simp [Pi.single_apply,hφ] at hval

private theorem smoothBound [PerfectField k] [IsDomain A] [Algebra.FiniteType k A]
    (g : ι → A) (hg : ∃ i, g i = 1) :
    ∃ (a : A) (b : ℕ) (F : MvPolynomial ι k), a ≠ 0 ∧ F ≠ 0 ∧
      ∀ c : ι → k, MvPolynomial.eval c F ≠ 0 →
        ∀ y : A →ₐ[k] k, y a ≠ 0 → (∑ i, c i • g i) ∉ RingHom.ker y ^ b := by
  have : Algebra.IsTranscendentalSeparable k (⊥ : Ideal A).ResidueField :=
    ⟨fun L _ => by
      obtain ⟨s,hs,hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k L
      exact ⟨(s : Set L),hs,hsep⟩⟩
  have : IsLocalization.AtPrime (FractionRing A) (⊥ : Ideal A) := by
    unfold IsLocalization.AtPrime
    rw [Ideal.primeCompl_bot]
    infer_instance
  have : Algebra.IsSmoothAt k (⊥ : Ideal A) :=
    (Algebra.isSmoothAt_iff_isRegularLocalRing (k := k) _ (FractionRing A)).mpr inferInstance
  have : Algebra.FinitePresentation k A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  obtain ⟨a,ha,hs⟩ := Algebra.IsSmoothAt.exists_notMem_smooth k (⊥ : Ideal A)
  have ha' : a ≠ 0 := ha
  let B := Localization.Away a
  have : IsDomain B := IsLocalization.isDomain_of_le_nonZeroDivisors _
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero ha'))
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k _
  let ρ := IsScalarTower.toAlgHom k A B
  let f := fun i => ρ (g i)
  obtain ⟨j,hj⟩ := hg
  obtain ⟨F,hF,hF'⟩ := detectLinear (k := k) f ⟨j,by simp [f,hj]⟩
  obtain ⟨b,hb⟩ := Dilution.affineOrderBound (k := k) f
  refine ⟨a,b,F,ha',hF,fun c hc y hy h => ?_⟩
  let z : B →ₐ[k] k := IsLocalization.Away.liftAlgHom a (f := y) (isUnit_iff_ne_zero.mpr hy)
  have hle : (RingHom.ker y).map ρ ≤ RingHom.ker z := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    change z (ρ x) = 0
    simpa [z,ρ] using RingHom.mem_ker.mp hx
  apply hb c (hF' c hc) z
  have hm := Ideal.mem_map_of_mem ρ h
  rw [map_sum,Ideal.map_pow] at hm
  simp only [map_smul] at hm
  exact Ideal.pow_right_mono hle b hm

private theorem supMem {I J K L : Ideal A} (h : I ≤ J) (h' : K ≤ L) {x : A}
    (hx : x ∈ I ⊔ K) : x ∈ J ⊔ L := (show I ⊔ K ≤ J ⊔ L from sup_le_sup h h') hx

/-- A common bound for all closed points on an arbitrary closed subscheme.
Pass to a smooth open of each reduced component and use Noetherian induction. -/
private theorem affineJet [PerfectField k] [Algebra.FiniteType k A]
    (g : ι → A) (hg : ∃ i, g i = 1) (I : Ideal A) :
    ∃ (b : ℕ) (F : MvPolynomial ι k), F ≠ 0 ∧
      ∀ c : ι → k, MvPolynomial.eval c F ≠ 0 →
        ∀ y : A →ₐ[k] k, I ≤ RingHom.ker y →
          (∑ i, c i • g i) ∉ I ⊔ RingHom.ker y ^ b := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k _
  induction I using WellFoundedGT.induction with
  | ind I ih =>
    by_cases htop : I = ⊤
    · exact ⟨0,1,one_ne_zero,fun _ _ y hy => False.elim
        (RingHom.ker_ne_top y (top_unique (htop ▸ hy)))⟩
    have hlt (a : A) (ha : a ∉ I) : I < I ⊔ Ideal.span {a} :=
      lt_of_le_not_ge le_sup_left (fun h => ha ((sup_le_iff.mp h).2
        (Ideal.subset_span (Set.mem_singleton _))))
    by_cases hi : I.IsPrime
    · let ρ := Ideal.Quotient.mkₐ k I
      obtain ⟨j,hj⟩ := hg
      obtain ⟨q,b,F,hq,hF,h⟩ :=
        smoothBound (k := k) (fun i => ρ (g i)) ⟨j,by simp [hj]⟩
      obtain ⟨a,rfl⟩ := Ideal.Quotient.mkₐ_surjective k I q
      have ha : a ∉ I := fun h => hq (Ideal.Quotient.eq_zero_iff_mem.mpr h)
      obtain ⟨d,G,hG,h'⟩ := ih _ (hlt a ha)
      refine ⟨max b d,F*G,mul_ne_zero hF hG,fun c hc y hy ht => ?_⟩
      rw [map_mul] at hc
      by_cases hya : y a = 0
      · exact h' c (right_ne_zero_of_mul hc) y (sup_le hy
          ((Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr hya)))
          ((supMem le_sup_left (Ideal.pow_le_pow_right (le_max_right _ _))) ht)
      let z := Ideal.Quotient.liftₐ I y (fun _ hx => RingHom.mem_ker.mp (hy hx))
      apply h c (left_ne_zero_of_mul hc) z hya
      have hm := Ideal.mem_map_of_mem ρ ht
      have hz : (RingHom.ker y).map ρ ≤ RingHom.ker z :=
        Ideal.map_le_iff_le_comap.mpr (fun _ h => h)
      rw [map_sum,Ideal.map_sup,Ideal.map_pow] at hm
      simp only [map_smul] at hm
      have hi' : I.map ρ = ⊥ := by
        rw [eq_bot_iff,Ideal.map_le_iff_le_comap]
        exact fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr h
      rw [hi',bot_sup_eq] at hm
      exact Ideal.pow_right_mono hz b (Ideal.pow_le_pow_right (le_max_left _ _) hm)
    obtain ⟨a,u,hau,ha,hu⟩ : ∃ a u, a*u ∈ I ∧ a ∉ I ∧ u ∉ I := by
      by_contra! h
      exact hi ⟨htop,fun {a u} he => or_iff_not_imp_left.mpr (h a u he)⟩
    obtain ⟨b,F,hF,h⟩ := ih _ (hlt a ha)
    obtain ⟨d,G,hG,h'⟩ := ih _ (hlt u hu)
    refine ⟨max b d,F*G,mul_ne_zero hF hG,fun c hc y hy ht => ?_⟩
    rw [map_mul] at hc
    rcases (RingHom.ker_isPrime y).mem_or_mem (hy hau) with hya|hyu
    · exact h c (left_ne_zero_of_mul hc) y (sup_le hy ((Ideal.span_singleton_le_iff_mem _).mpr hya))
        ((supMem le_sup_left (Ideal.pow_le_pow_right (le_max_left _ _))) ht)
    · exact h' c (right_ne_zero_of_mul hc) y (sup_le hy ((Ideal.span_singleton_le_iff_mem _).mpr hyu))
        ((supMem le_sup_left (Ideal.pow_le_pow_right (le_max_right _ _))) ht)
end Affine

private theorem germJet {A R : Type u} [CommRing A] [CommRing R]
    (I p : Ideal A) [p.IsMaximal] (hp : I ≤ p) [Algebra A R] [IsLocalization.AtPrime R p]
    [IsLocalRing R] {s : A} {n : ℕ} (hn : s ∉ I ⊔ p ^ n) :
    algebraMap A R s ∉ I.map (algebraMap A R) ⊔ IsLocalRing.maximalIdeal R ^ n := by
  have hn' : n ≠ 0 := by rintro rfl; simp at hn
  let J := I ⊔ p ^ n
  have hle : J ≤ p := sup_le hp (Ideal.pow_le_self hn')
  have he : J.radical = p := by
    refine le_antisymm ((Ideal.radical_mono hle).trans (Ideal.IsPrime.radical inferInstance).le)
      (fun x hx => ⟨n, (show p^n ≤ J from le_sup_right) (Ideal.pow_mem_pow hx n)⟩)
  have hj : J.IsPrimary := Ideal.isPrimary_of_isMaximal_radical (he.symm ▸ inferInstanceAs p.IsMaximal)
  have hm : (J.map (algebraMap A R)).under A = J :=
    IsLocalization.under_map_of_isPrimary_disjoint p.primeCompl R hj
      (Set.disjoint_left.mpr fun _ h h' => h (hle h'))
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p R, ← Ideal.map_pow, ← Ideal.map_sup]
  intro h
  apply hn
  change s ∈ J
  rw [← hm]
  exact h

private def branchIdeal (U : X.S.affineOpens) (P : Prime X) : Ideal Γ(X.S,U.1) :=
  if hp : P.val ∈ U.1 then (U.2.primeIdealOf ⟨P.val,hp⟩).asIdeal else ⊥

private theorem branchStalk (U : X.S.affineOpens) {x : X.S} (hx : x ∈ U.1)
    (P : Prime X) (hp : x ∈ P.locus) :
    branchIdeal U P ≤ (U.2.primeIdealOf ⟨x,hx⟩).asIdeal ∧
    ∀ s : X.S.presheaf.stalk x,
      LocalEquation P.divisor x (algebraMap (X.S.presheaf.stalk x) X.S.functionField s) →
        s ∈ (branchIdeal U P).map (X.S.presheaf.germ _ x hx).hom := by
  have h := specializes_iff_mem_closure.mpr hp
  have hy : P.val ∈ U.1 := h.mem_open U.1.isOpen hx
  let S := X.S.presheaf.stalk x
  let T := X.S.presheaf.stalk P.val
  let p := (U.2.primeIdealOf ⟨x,hx⟩).asIdeal
  let q := (U.2.primeIdealOf ⟨P.val,hy⟩).asIdeal
  let : Algebra Γ(X.S,U.1) S := X.S.presheaf.algebra_section_stalk ⟨x,hx⟩
  let : Algebra Γ(X.S,U.1) T := X.S.presheaf.algebra_section_stalk ⟨P.val,hy⟩
  let : Algebra S T := (X.S.presheaf.stalkSpecializes h).hom.toAlgebra
  have : IsLocalization.AtPrime S p := U.2.isLocalization_stalk ⟨x,hx⟩
  have : IsLocalization.AtPrime T q := U.2.isLocalization_stalk ⟨P.val,hy⟩
  have hqp : q ≤ p := (PrimeSpectrum.le_iff_specializes _ _).mpr (by
    change (Scheme.homeoOfIso U.2.isoSpec) ⟨P.val,hy⟩ ⤳ (Scheme.homeoOfIso U.2.isoSpec) ⟨x,hx⟩
    exact ((subtype_specializes_iff (⟨P.val,hy⟩ : U.1) ⟨x,hx⟩).mpr h).map
      (Scheme.homeoOfIso U.2.isoSpec).continuous)
  have : IsScalarTower Γ(X.S,U.1) S T := IsScalarTower.of_algebraMap_eq' (by
    exact congrArg CommRingCat.Hom.hom (TopCat.Presheaf.germ_stalkSpecializes X.S.presheaf hx h).symm)
  have he : ((IsLocalRing.maximalIdeal T).under S).under Γ(X.S,U.1) = q := by
    rw [Ideal.under_under]
    exact IsLocalization.AtPrime.under_maximalIdeal T q
  rw [branchIdeal,dite_eq_left hy]
  refine ⟨hqp, fun s hs => ?_⟩
  change s ∈ q.map (algebraMap Γ(X.S,U.1) S)
  rw [← he,IsLocalization.map_under p.primeCompl S]
  change X.S.presheaf.stalkSpecializes h s ∈ IsLocalRing.maximalIdeal T
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  obtain ⟨V,hv,_,hord⟩ := hs
  have ht := hord P (h.mem_open V.isOpen hv)
  have hg : algebraMap _ X.S.functionField (X.S.presheaf.stalkSpecializes h s) =
      algebraMap (X.S.presheaf.stalk x) X.S.functionField s :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (X.S.presheaf.stalkSpecializes_comp (genericPoint_specializes P.val) h)) s
  have ho := Scheme.ord_algebraMap_eq_zero_of_isUnit (x := P.val) hu
  simp only [ord,← hg,ho,Int.cast_zero,Prime.divisor,Finsupp.single_eq_same] at ht
  exact one_ne_zero ht

private theorem rationalKernel {A : Type u} [CommRing A] [Algebra k A] [IsAlgClosed k]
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

private def boundaryIdeal (D : Divisor X) (x : X.S) : Ideal (X.S.presheaf.stalk x) :=
  Ideal.span {s | ∃ P : Prime X, D P = 1 ∧ x ∈ P.locus ∧
    LocalEquation P.divisor x (algebraMap (X.S.presheaf.stalk x) X.S.functionField s)}

private theorem chartJet [IsAlgClosed k] (U : X.S.affineOpens) (D : Divisor X)
    [Algebra k Γ(X.S,U.1)] [Algebra.FiniteType k Γ(X.S,U.1)] (g : ι → Γ(X.S,U.1))
    (hg : ∃ i, g i = 1) :
    ∃ (b : ℕ) (F : MvPolynomial ι k), F ≠ 0 ∧
      ∀ c : ι → k, MvPolynomial.eval c F ≠ 0 →
        ∀ x : X.S, ∀ hx : x ∈ U.1, IsClosed ({x} : Set X.S) →
          X.S.presheaf.germ _ x hx (∑ i, c i • g i) ∉
            boundaryIdeal D x ⊔ IsLocalRing.maximalIdeal _ ^ b := by
  let J := D.support.powerset
  let I (s : J) := s.val.sup (branchIdeal U)
  choose b F hF hg' using fun s : J => affineJet (k := k) g hg (I s)
  refine ⟨Finset.univ.sup b,∏ s, F s,Finset.prod_ne_zero_iff.mpr (fun i _ => hF i),
    fun c hc x hx hcl => ?_⟩
  let s : J := ⟨D.support.filter (fun P => x ∈ P.locus),
    Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
  let p := (U.2.primeIdealOf ⟨x,hx⟩).asIdeal
  let : Algebra Γ(X.S,U.1) (X.S.presheaf.stalk x) := X.S.presheaf.algebra_section_stalk ⟨x,hx⟩
  have : p.IsMaximal := U.2.primeIdealOf_isMaximal_of_isClosed ⟨x,hx⟩ hcl
  have : IsLocalization.AtPrime (X.S.presheaf.stalk x) p := U.2.isLocalization_stalk ⟨x,hx⟩
  have hp : I s ≤ p := Finset.sup_le fun P hP => (branchStalk U hx P (Finset.mem_filter.mp hP).2).1
  obtain ⟨y,hy⟩ := rationalKernel (k := k) p
  rw [map_prod] at hc
  have hn := hg' s c (Finset.prod_ne_zero_iff.mp hc s (Finset.mem_univ _)) y (hy.symm ▸ hp)
  rw [hy] at hn
  apply mt _ (germJet (R := X.S.presheaf.stalk x) _ _ hp hn)
  refine supMem (Ideal.span_le.mpr ?_) (Ideal.pow_le_pow_right (Finset.le_sup (Finset.mem_univ _)))
  rintro z ⟨P,hP,hxP,hz⟩
  have hmem : P ∈ s.val := Finset.mem_filter.mpr
    ⟨Finsupp.mem_support_iff.mpr (by rw [hP]; exact one_ne_zero),hxP⟩
  exact Ideal.map_mono (Finset.le_sup (f := branchIdeal U) hmem) ((branchStalk U hx P hxP).2 z hz)

attribute [local instance] Variety.scalars

private def pointJet (x : X.S) (D H : Divisor X) (b : ℕ) (nz : Prop) : Prop :=
  ∃ h : X.S.presheaf.stalk x,
    LocalEquation H x (algebraMap _ X.S.functionField h) ∧
    h ∉ boundaryIdeal D x ⊔ IsLocalRing.maximalIdeal _ ^ b ∧
    (nz → ∃ U : X.S.Opens, x ∈ U ∧ ∀ P : Prime X, P.val ∈ U → H P = 0)

private def validOn (U : X.S.Opens) (D G : Divisor X) (s : ι → X.F)
    (b : ℕ) (F : MvPolynomial ι k) : Prop :=
  ∀ x : X.S, x ∈ U → IsClosed ({x} : Set X.S) → ∃ w : ι → k, w ≠ 0 ∧
    ∀ c : ι → k, MvPolynomial.eval c F ≠ 0 →
      ∀ H : Divisor X, Principal H (∑ i, c i • s i) →
        pointJet x D (G+H) b ((∑ i, c i * w i) ≠ 0)

private theorem jetLocal [IsAlgClosed k] (hn : IsNormal X.S) (D G : Divisor X)
    (s : ι → X.F) (hs : ∀ i, IsSection G ⊤ 1 (s i)) (U : X.S.affineOpens) [Nonempty U.1]
    (f : X.F) (hf : EquationOn G U.1 f) (j : ι) (hj : f * s j = 1) :
    ∃ (b : ℕ) (F : MvPolynomial ι k), F ≠ 0 ∧ validOn U.1 D G s b F := by
  have := X.locallyFiniteType
  let e := (Scheme.ΓSpecIso (CommRingCat.of k)).inv
  let a := X.toSpec.appLE ⊤ U.1 le_top
  let : Algebra k Γ(X.S,U.1) := (a.hom.comp e.hom).toAlgebra
  have he : e.hom.FiniteType := .of_surjective _ (ConcreteCategory.bijective_of_isIso e).2
  have : Algebra.FiniteType k Γ(X.S,U.1) :=
    (X.toSpec.finiteType_appLE (isAffineOpen_top _) U.2 _).comp he
  have hc (z : k) : (X.S.germToFunctionField U.1).hom (algebraMap k Γ(X.S,U.1) z) =
      algebraMap k X.F z := TopCat.Presheaf.germ_res_apply _ _ _ _ _
  let ρ : Γ(X.S,U.1) →ₐ[k] X.F :=
    { (X.S.germToFunctionField U.1).hom with
      commutes' := hc }
  have hg (i : ι) : ∃ z : Γ(X.S,U.1), ρ z = f*s i := by
    by_cases hi : s i = 0
    · exact ⟨0,by simp [hi]⟩
    apply (regularInCodimensionOne hn U.1 (f*s i) ?_).exists
    intro P hP
    have h := (unroundedSectionTest G ⊤ _ _ hi).mp (hs i) P trivial
    rw [Nat.cast_one,one_mul,hf.2 P hP,add_comm] at h
    unfold ord at h ⊢
    rw [Scheme.ord_mul hf.1 hi]
    exact_mod_cast h
  choose g hg using hg
  have hgj : g j = 1 := (Scheme.germToFunctionField_injective X.S U.1)
    ((hg j).trans (hj.trans (map_one ρ).symm))
  obtain ⟨b,F,hF,hb⟩ := chartJet (k := k) U D g ⟨j,hgj⟩
  refine ⟨b,F,hF,fun x hx hcl => ?_⟩
  let p := (U.2.primeIdealOf ⟨x,hx⟩).asIdeal
  have : p.IsMaximal := U.2.primeIdealOf_isMaximal_of_isClosed ⟨x,hx⟩ hcl
  obtain ⟨y,hy⟩ := rationalKernel (k := k) p
  refine ⟨fun i => y (g i), fun e => ?_,fun c hc H hH => ?_⟩
  · have h := congrFun e j
    simp [hgj] at h
  let z := ∑ i, c i • g i
  let t := ∑ i, c i • s i
  have hz : X.S.germToFunctionField U.1 z = f*t := by
    change ρ z = _
    simp only [z,t,map_sum,map_smul,hg,← mul_smul_comm,← Finset.mul_sum]
  have heq : EquationOn (G+H) U.1 (X.S.germToFunctionField U.1 z) := by
    rw [hz]
    refine ⟨mul_ne_zero hf.1 hH.1,fun P hP => ?_⟩
    rw [Finsupp.add_apply,hf.2 P hP,hH.2]
    unfold ord
    rw [Scheme.ord_mul hf.1 hH.1,Int.cast_add]
  refine ⟨X.S.presheaf.germ U.1 x hx z,⟨U.1,hx,?_⟩,hb c hc x hx hcl,fun h => ?_⟩
  · rw [X.S.algebraMap_germ_eq_germToFunctionField]
    exact heq
  have hzy : z ∉ p := by
    rw [← hy,RingHom.mem_ker]
    simpa [z] using h
  refine ⟨X.S.basicOpen z,(U.2.mem_basicOpen_iff_notMem_primeIdealOf ⟨x,hx⟩ z).mpr hzy,
    fun P hP => ?_⟩
  have hw := X.S.basicOpen_le z hP
  rw [heq.2 P hw,ord]
  exact_mod_cast Scheme.ord_eq_zero_of_mem_basicOpen (⟨P.val,hw⟩ : U.1) hP

private theorem jetGlobal [IsAlgClosed k] (hn : IsNormal X.S) (D G : Divisor X)
    (s : ι → X.F) (hs : ∀ i, IsSection G ⊤ 1 (s i))
    (hgen : ∀ x : X.S, ∃ i, GeneratesAt G 1 (s i) x) :
    ∃ (b : ℕ) (F : MvPolynomial ι k), 0 < b ∧ F ≠ 0 ∧
      (∀ c : ι → k, MvPolynomial.eval c F ≠ 0 → (∑ i, c i • s i) ≠ 0) ∧
      validOn ⊤ D G s b F := by
  have := X.compact
  have hloc (y : X.S) : ∃ U : X.S.Opens, y ∈ U ∧
      ∃ (b : ℕ) (F : MvPolynomial ι k), F ≠ 0 ∧ validOn U D G s b F := by
    obtain ⟨j,hj,V,hv,hj'⟩ := hgen y
    obtain ⟨U,hu,hy,hU⟩ := exists_isAffineOpen_mem_and_subset hv
    have : Nonempty U := ⟨⟨y,hy⟩⟩
    refine ⟨U,hy,jetLocal hn D G s hs ⟨U,hu⟩ (s j)⁻¹
      ⟨inv_ne_zero hj,fun P hP => ?_⟩ j (inv_mul_cancel₀ hj)⟩
    have h := hj' P (hU hP)
    rw [Nat.cast_one,one_mul] at h
    rw [ord,Scheme.ord_inv,Int.cast_neg]
    exact eq_neg_of_add_eq_zero_right h
  choose U hU b F hF h using hloc
  obtain ⟨A,hA⟩ := isCompact_univ.elim_finite_subcover (fun y => (U y : Set X.S))
    (fun y => (U y).isOpen) (fun y _ => Set.mem_iUnion.mpr ⟨y,hU y⟩)
  obtain ⟨i,hi⟩ := hgen (genericPoint X.S)
  obtain ⟨L,hL,hne⟩ := detectLinear (k := k) s ⟨i,hi.1⟩
  refine ⟨A.sup b + 1,L*∏ y ∈ A, F y,Nat.succ_pos _,
    mul_ne_zero hL (Finset.prod_ne_zero_iff.mpr (fun i _ => hF i)),
    fun c hc => hne c (left_ne_zero_of_mul (by rwa [← map_mul])),
    fun x _ hx => ?_⟩
  obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hA (Set.mem_univ x))
  obtain ⟨w,hw,he⟩ := h y x hxy hx
  refine ⟨w,hw,fun c hc H hH => ?_⟩
  rw [map_mul,map_prod] at hc
  obtain ⟨z,hz,hz',hz''⟩ := he c
    (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hc) y hy) H hH
  exact ⟨z,hz,fun ht => hz' ((supMem le_rfl
    (Ideal.pow_le_pow_right ((Finset.le_sup (f := b) hy).trans (Nat.le_succ _)))) ht),hz''⟩

open MvPolynomial in
private theorem tuples {r : ℕ} {F : MvPolynomial (Fin r) k} (hF : F ≠ 0) (n : ℕ) :
    ∃ L : MvPolynomial (Fin n × Fin r) k, L ≠ 0 ∧
      ∀ c : Fin n × Fin r → k, eval c L ≠ 0 →
      (∀ j, eval (fun i => c (j,i)) F ≠ 0) ∧
      ∀ w : Fin r → k, w ≠ 0 →
        (Finset.univ.filter (fun j => ∑ i, c (j,i) * w i = 0)).card ≤ r := by
  let M : Matrix (Fin r) (Fin r) (MvPolynomial (Fin r × Fin r) k) :=
    Matrix.of fun i j => MvPolynomial.X (i,j)
  have heval (t : Fin r × Fin r → k) :
      eval t M.det = (Matrix.of fun i j => t (i,j)).det := by
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [M]
  have hdet : M.det ≠ 0 := by
    have h := heval (fun z => (1 : Matrix (Fin r) (Fin r) k) z.1 z.2)
    change eval _ M.det = (1 : Matrix (Fin r) (Fin r) k).det at h
    intro h0
    rw [h0,map_zero,Matrix.det_one] at h
    exact zero_ne_one h
  let ρ (e : Fin r ↪ Fin n) := fun z : Fin r × Fin r => (e z.1,z.2)
  let L := (∏ j : Fin n, rename (Prod.mk j) F) * ∏ e : Fin r ↪ Fin n, rename (ρ e) M.det
  refine ⟨L,mul_ne_zero ?_ ?_,fun c hc => ?_⟩
  · apply Finset.prod_ne_zero_iff.mpr
    intro j _
    exact mt (rename_eq_zero_iff_of_injective F (f := Prod.mk j) (fun _ _ h =>
      congrArg Prod.snd h)).mp hF
  · apply Finset.prod_ne_zero_iff.mpr
    intro e _
    exact mt (rename_eq_zero_iff_of_injective M.det (f := ρ e) (fun _ _ h =>
      Prod.ext (e.injective (congrArg Prod.fst h)) (congrArg (@Prod.snd (Fin n) (Fin r)) h))).mp hdet
  unfold L at hc
  rw [map_mul,map_prod,map_prod] at hc
  refine ⟨fun j => ?_,fun w hw => ?_⟩
  · have h := Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul hc) j (Finset.mem_univ _)
    rwa [eval_rename_prod_mk] at h
  let S := Finset.univ.filter (fun j => ∑ i, c (j,i) * w i = 0)
  by_contra! h
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin r) ≤ Fintype.card S by rw [Fintype.card_fin,Fintype.card_coe]; exact h.le)
  let e : Fin r ↪ Fin n := f.trans (Function.Embedding.subtype _)
  have he := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hc) e (Finset.mem_univ _)
  rw [eval_rename,heval] at he
  let A := Matrix.of (fun i j => c (e i,j))
  have hinj : Function.Injective A.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr (A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr he))
  apply hw
  apply hinj
  rw [Matrix.mulVec_zero]
  exact funext fun i => (Finset.mem_filter.mp (f i).property).2

private theorem closedSpecialization (x : X.S) :
    ∃ y : X.S, x ⤳ y ∧ IsClosed ({y} : Set X.S) := by
  have := X.compact
  obtain ⟨y,hy,hcl⟩ := isClosed_closure.exists_closed_singleton
    (show (closure {x}).Nonempty from ⟨x,subset_closure (Set.mem_singleton _)⟩)
  exact ⟨y,specializes_iff_mem_closure.mpr hy,hcl⟩

private theorem jetMember {D G : Divisor X} {s : ι → X.F}
    {b : ℕ} {F : MvPolynomial ι k} (h : validOn ⊤ D G s b F)
    {c : ι → k} (hc : MvPolynomial.eval c F ≠ 0)
    {H : Divisor X} (hH : Principal H (∑ i, c i • s i)) :
    Cartier (G+H) ∧ 0 ≤ G+H ∧ Dilution.PointOrderBound D (G+H) b := by
  have he (x : X.S) (hx : IsClosed ({x} : Set X.S)) :
      ∃ z : X.S.presheaf.stalk x,
        LocalEquation (G+H) x (algebraMap _ X.S.functionField z) ∧
        z ∉ boundaryIdeal D x ⊔ IsLocalRing.maximalIdeal _ ^ b := by
    obtain ⟨_,_,hv⟩ := h x trivial hx
    obtain ⟨z,hz,hz',_⟩ := hv c hc H hH
    exact ⟨z,hz,hz'⟩
  refine ⟨fun x => ?_,fun P => ?_,fun x hx => ?_⟩
  · obtain ⟨y,hy,hcl⟩ := closedSpecialization x
    obtain ⟨z,⟨V,hv,hz⟩,_⟩ := he y hcl
    exact ⟨V,_,hy.mem_open V.isOpen hv,hz⟩
  · obtain ⟨y,hy,hcl⟩ := closedSpecialization P.val
    obtain ⟨z,⟨V,hv,hn,hz⟩,_⟩ := he y hcl
    have hg : algebraMap _ X.S.functionField (X.S.presheaf.stalkSpecializes hy z) =
        algebraMap (X.S.presheaf.stalk y) X.S.functionField z :=
      DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
        (X.S.presheaf.stalkSpecializes_comp (genericPoint_specializes P.val) hy)) z
    have hn' : X.S.presheaf.stalkSpecializes hy z ≠ 0 :=
      fun h0 => hn (by rw [← hg,h0,map_zero])
    change 0 ≤ (G+H) P
    rw [hz P (hy.mem_open V.isOpen hv),← hg,ord]
    exact_mod_cast Scheme.ord_algebraMap_nonneg hn'
  · obtain ⟨z,hz,hz'⟩ := he x hx
    exact ⟨z,hz,fun hm => hz' ((supMem le_rfl (Ideal.pow_le_pow_right (Nat.le_succ _))) hm)⟩

private theorem jetOrder [IsAlgClosed k] {W : Variety k} {p b : ℕ} [CharP k p]
    (hp : p.Prime) (hb : 0 < b) (hx : Smooth X.toSpec)
    (K D G : Divisor X) (hk : IsCanonical K) (hD : Dilution.ReducedSNC D)
    {s : ι → X.F} {F : MvPolynomial ι k} (h : validOn ⊤ D G s b F)
    {c : ι → k} (hc : MvPolynomial.eval c F ≠ 0) {H : Divisor X}
    (hH : Principal H (∑ i, c i • s i)) (hw : IsNormal W.S)
    (a : Modification W X) (E : Prime W) {d v : ℝ}
    (ha : LogDiscrepancy a K D E d) (hv : PullbackCoeff a (G+H) E v) :
    0 ≤ v ∧ v ≤ ((p^b-1 : ℕ) : ℝ) * d := by
  obtain ⟨hcart,he,ho⟩ := jetMember h hc hH
  have hn : Graphs.Regular X := fun x => (hD.2 x).1
  have hv' := hv.nonneg hn.normal he
  have hq : b ≤ p^b-1 :=
    Nat.le_sub_one_of_lt ((Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hp.two_le _))
  have hle : 1 ≤ (p^b-1)/b := (Nat.le_div_iff_mul_le hb).mpr (by rwa [one_mul])
  refine ⟨hv',le_trans (le_mul_of_one_le_left hv' (Nat.one_le_cast.mpr hle)) ?_⟩
  exact Dilution.divisorialTraceBound hp hx K D _ hk hD hcart he b hb ho hw a E d v ha hv b

set_option maxHeartbeats 900000 in
theorem uniformGeneral [IsAlgClosed k] {p r : ℕ} [CharP k p] (hp : p.Prime)
    (hx : Smooth X.toSpec) (K D G : Divisor X) (hk : IsCanonical K) (hs : ∀ x, SNCAt D x)
    (hD : ∀ P, D P = 0 ∨ D P = 1) (_hg : Cartier G)
    (s : Fin r → X.F) (hsec : ∀ i, IsSection G ⊤ 1 (s i))
    (hgen : ∀ x, ∃ i, GeneratesAt G 1 (s i) x) :
    ∃ b : ℕ, 0 < b ∧ ∀ n : ℕ, ∃ F : MvPolynomial (Fin n × Fin r) k,
      F ≠ 0 ∧ ∀ t : Fin n × Fin r → k, MvPolynomial.eval t F ≠ 0 →
      let f := fun j : Fin n => ∑ i, t (j,i) • s i
      (∀ j, f j ≠ 0) ∧ ∀ T : Variety k, IsNormal T.S → ∀ (a : Modification T X)
        (E : Prime T) (d v : ℝ), LogDiscrepancy a K D E d → PullbackCoeff a G E v →
          ∑ j, (v + (ord E (a.pull (f j)) : ℝ)) ≤ (b : ℝ) * d := by
  have hn : Graphs.Regular X := fun x => (hs x).1
  obtain ⟨b,F,hb,hF,hne,h⟩ := jetGlobal hn.normal D G s hsec hgen
  let m := p^b-1
  refine ⟨r*m + 1,Nat.succ_pos _,fun n => ?_⟩
  obtain ⟨L,hL,hc⟩ := tuples hF n
  refine ⟨L,hL,fun t ht => ?_⟩
  obtain ⟨hc',hr⟩ := hc t ht
  let f := fun j : Fin n => ∑ i, t (j,i) • s i
  have hf (j) : f j ≠ 0 := hne _ (hc' j)
  choose H hH using fun j => (principalExists (f j) (hf j)).exists
  refine ⟨hf,fun T ht a E d v ha hv => ?_⟩
  have hpair : SubPair K D := ⟨hn.normal,hk,hn.realCartier _⟩
  obtain ⟨u,hu,hu'⟩ := ((sncSubLC K D hpair hs).mpr
    (fun P => (hD P).elim (fun e => e.le.trans zero_le_one) Eq.le)).2 T ht a E
  have hd : 0 ≤ d := (discUnique hpair ht hu ha) ▸ hu'
  obtain ⟨x,hx',hcl⟩ := closedSpecialization (a.f E.val)
  obtain ⟨w,hw,hxw⟩ := h x trivial hcl
  let S := Finset.univ.filter (fun j => ∑ i, t (j,i) * w i = 0)
  let z (j : Fin n) := v + (ord E (a.pull (f j)) : ℝ)
  have hz (j : Fin n) : PullbackCoeff a (G+H j) E (z j) :=
    coeffAdd hv (coeffPrincipal (hH j))
  have h0 (j : Fin n) (hj : j ∉ S) : z j = 0 := by
    have he : ∑ i, t (j,i) * w i ≠ 0 := fun e => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩)
    obtain ⟨_,_,_,hnz⟩ := hxw _ (hc' j) _ (hH j)
    obtain ⟨U,hU,hzc⟩ := hnz he
    refine (hz j).unique ⟨U,0,0,0,hx'.mem_open U.isOpen hU,fun i => Fin.elim0 i,
      fun P hP => ?_,by simp⟩ hn.normal
    simp [hzc P hP]
  have hle (j : Fin n) : z j ≤ (m : ℝ)*d :=
    (jetOrder hp hb hx K D G hk ⟨hD,hs⟩ h (hc' j) (hH j) ht a E ha (hz j)).2
  calc
    ∑ j, z j = ∑ j ∈ S, z j := (Finset.sum_subset (Finset.subset_univ _)
      (fun j _ h => h0 j h)).symm
    _ ≤ ∑ _j ∈ S, (m : ℝ)*d := Finset.sum_le_sum (fun j _ => hle j)
    _ = ((S.card*m : ℕ) : ℝ)*d := by rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_mul,mul_assoc]
    _ ≤ ((r*m+1 : ℕ) : ℝ)*d :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
        ((Nat.mul_le_mul_right m (hr w hw)).trans (Nat.le_succ _))) hd

end BCHM.Bounded
end
