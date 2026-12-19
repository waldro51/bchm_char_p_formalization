module

public import BCHM.Session4.DirContact
public import BCHM.Session4.DirGeneric
import BCHM.Session4.StageRestrict
import BCHM.Session2.ResolutionStalk
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import BCHM.Session2.ResolutionPlace
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.UFDExtension
import BCHM.Session3.GStepsPolarization
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import BCHM.Session4.FibreDimensions

/-! Local equations of Cartier multiples of a system of floor components. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.Directed.Contact
open Session1 Session4
variable {k : Type u} [Field k] {X Y : Variety k}
    {K B : Divisor X} {n d : ℕ}
attribute [local instance] Variety.scalars

theorem specialize_germ {x y : X.S} (h : y ⤳ x) (f : X.S.presheaf.stalk x) :
    incl X y (X.S.presheaf.stalkSpecializes h f) = incl X x f := by
  obtain ⟨U,hx,g,hg⟩ := X.S.presheaf.exists_germ_eq f
  have hy := h.mem_open U.isOpen hx
  have : Nonempty U := ⟨⟨x,hx⟩⟩
  rw [← hg]
  have he : X.S.presheaf.stalkSpecializes h (X.S.presheaf.germ U x hx g) =
      X.S.presheaf.germ U y hy g :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (TopCat.Presheaf.germ_stalkSpecializes X.S.presheaf hx h)) g
  rw [he]
  exact (X.S.algebraMap_germ_eq_germToFunctionField hy g).trans
    (X.S.algebraMap_germ_eq_germToFunctionField hx g).symm

theorem height_equations {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {ι : Type*} [Fintype ι] (v : ι → R)
    (hm : ∀ i, v i ∈ maximalIdeal R)
    (hcut : ∀ q : PrimeSpectrum R, (∀ i, v i ∈ q.asIdeal) → q = closedPoint R) :
    ringKrullDim R ≤ Fintype.card ι := by
  have hmin : maximalIdeal R ∈ (Ideal.span (Set.range v)).minimalPrimes := by
    refine ⟨⟨inferInstance,Ideal.span_le.mpr (Set.range_subset_iff.mpr hm)⟩,?_⟩
    intro Q hQ _
    have he := hcut ⟨Q,hQ.1⟩ (fun i => hQ.2 (Ideal.subset_span (Set.mem_range_self i)))
    exact (show Q = maximalIdeal R from congrArg PrimeSpectrum.asIdeal he).symm.le
  rw [← maximalIdeal_height_eq_ringKrullDim]
  have hh := Ideal.height_le_ncard_of_mem_minimalPrimes_span (Set.finite_range v) hmin
  have hn : (Set.range v).ncard ≤ Fintype.card ι := by
    simpa using (Set.ncard_image_le (f := v) Set.finite_univ)
  exact_mod_cast hh.trans (Nat.cast_le.mpr hn)

theorem unit_equation (hx : IsNormal X.S) (hf : QFactorial X) (x : X.S) (P : Prime X) :
    ∃ u : X.S.presheaf.stalk x, u ≠ 0 ∧
      ∀ y : X.S, ∀ h : y ⤳ x, X.S.presheaf.stalkSpecializes h u ∈ maximalIdeal _ ↔ y ∈ P.locus := by
  have hq : QCartier P.divisor := by
    apply hf
    intro Q
    by_cases e : P = Q
    · exact ⟨1, by simp [Prime.divisor,e]⟩
    exact ⟨0, by simp [Prime.divisor,e]⟩
  obtain ⟨m,hm,hM⟩ := hq
  have hn : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hsup : support (m • P.divisor) = P.locus := by
    ext z
    constructor
    · intro h
      obtain ⟨E,hE,hz⟩ := Set.mem_iUnion₂.mp h
      by_cases e : P = E
      · rw [e]
        exact hz
      exact (Finsupp.mem_support_iff.mp hE (by simp [Prime.divisor,e])).elim
    exact fun h => Set.mem_iUnion₂.mpr
      ⟨P,Finsupp.mem_support_iff.mpr (by simp [Prime.divisor,hn]),h⟩
  have hpos : 0 ≤ P.divisor := by
    intro Q
    simp [Prime.divisor,Finsupp.single_apply]
    split <;> simp
  obtain ⟨V,f,hv,hf'⟩ := hM x
  obtain ⟨u,hu⟩ := germ_of_order_nonneg hx hv f (fun Q hQ => by
    have hpos' : 0 ≤ (m • P.divisor) Q := nsmul_nonneg hpos m Q
    rw [hf'.2 Q hQ] at hpos'
    exact_mod_cast hpos')
  refine ⟨u,fun e => hf'.1 (by rw [← hu,e,map_zero]),fun y h => ?_⟩
  have hg : algebraMap _ X.S.functionField (X.S.presheaf.stalkSpecializes h u) = f :=
    (specialize_germ h u).trans hu
  rw [IsLocalRing.mem_maximalIdeal,mem_nonunits_iff, BPF.unitOfFrame hx hg
    (show LocalEquation (m • P.divisor) y f from ⟨V,h.mem_open V.isOpen hv,hf'⟩),hsup,not_not]

theorem component_cut (hx : IsNormal X.S) (hf : QFactorial X) (x : X.S)
    (I : Finset (Prime X)) (hm : ∀ P ∈ I, B P = 1 ∧ x ∈ P.locus)
    (hmax : ∀ y : X.S, y ⤳ x → (∀ P ∈ I, y ∈ P.locus) → y = x) :
    ∃ v : I → X.S.presheaf.stalk x,
      (∀ i, v i ≠ 0 ∧ v i ∈ maximalIdeal _) ∧
      (∀ q : PrimeSpectrum (X.S.presheaf.stalk x), (∀ i, v i ∈ q.asIdeal) → q = closedPoint _) ∧
      ∀ P : Prime X, ∀ hP : x ∈ P.locus, B P ≠ 1 → ∀ i,
        IsUnit (X.S.presheaf.stalkSpecializes (show P.val ⤳ x from
          specializes_iff_mem_closure.mpr hP) (v i)) := by
  choose v hv using fun i : I => unit_equation hx hf x i.val
  refine ⟨v,fun i => ⟨(hv i).1,?_⟩,?_,?_⟩
  · have h := ((hv i).2 x (specializes_refl _)).mpr (hm _ i.property).2
    simpa using h
  · intro q hq
    let y := X.S.fromSpecStalk x q
    have hy : y ⤳ x := ((specializes_closedPoint q).map (X.S.fromSpecStalk x).continuous).trans
      (specializes_of_eq Scheme.fromSpecStalk_closedPoint)
    have he : q = germPrime hy := (X.S.fromSpecStalk x).isEmbedding.injective
      (image_germPrime hy).symm
    refine (X.S.fromSpecStalk x).isEmbedding.injective ?_
    rw [Scheme.fromSpecStalk_closedPoint]
    refine hmax y hy (fun P hP => ((hv ⟨P,hP⟩).2 _ hy).mp ?_)
    have hq' := hq ⟨P,hP⟩
    rw [he] at hq'
    exact hq'
  intro P hP hn i
  by_contra he
  have hm' := ((hv i).2 P.val (specializes_iff_mem_closure.mpr hP)).mp he
  have le : P.val ≤ i.val.val := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr hm')
  have heq : P = i.val := by
    apply Subtype.ext
    by_contra h'
    have hh : P.val < i.val.val := lt_of_le_not_ge le (fun hh =>
      h' ((Scheme.le_iff_specializes.mp hh).antisymm (Scheme.le_iff_specializes.mp le)).eq)
    have hlt := Order.coheight_add_one_le hh
    rw [P.property,i.val.property] at hlt
    norm_num at hlt
  exact hn (heq.symm ▸ (hm i.val i.property).1)

end BCHM.Directed.Contact
end

/-! Interpolation over the ground field on a finite union of divisors.
One component must have algebraically independent residues. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing MvPolynomial
open scoped Classical
universe u
namespace BCHM.Directed.Contact
variable {k : Type u} [Field k] {X Y : Variety k} {ι τ : Type}
attribute [local instance] Variety.scalars

theorem interpolate [Infinite k] {F : Type u} [Field F] [Algebra k F]
    (v : τ → F) (hv : AlgebraicIndependent k v) (P : MvPolynomial (ι ⊕ τ) k) (hp : P ≠ 0) :
    ∃ c : ι → k, aeval (Sum.elim (algebraMap k F ∘ c) v) P ≠ 0 := by
  by_contra! h
  apply hp
  apply MvPolynomial.funext
  intro y
  let c := y ∘ Sum.inl
  let z := Sum.elim (C ∘ c) (MvPolynomial.X : τ → MvPolynomial τ k)
  let Q := aeval z P
  have hq : Q = 0 := by
    apply hv.eq_zero_of_aeval_eq_zero
    unfold Q
    rw [comp_aeval_apply]
    have he : (fun i => aeval v (z i)) = Sum.elim (algebraMap k F ∘ c) v := by
      funext i
      cases i <;> simp [z]
    rw [he]
    exact h c
  have he : (fun i => aeval (y ∘ Sum.inr) (z i)) = y := by
    funext i
    cases i <;> simp [z,c]
  have hz := congrArg (aeval (R := k) (y ∘ Sum.inr)) hq
  unfold Q at hz
  rw [comp_aeval_apply,he,map_zero] at hz
  rw [map_zero]
  exact hz

theorem independent_component [Infinite k] {F : Type u} [Field F] [Algebra k F]
    (v : τ → F) (hv : AlgebraicIndependent k v)
    (S : Finset (Prime Y)) (t : ι ⊕ τ → Y.F)
    (hs : ∀ c : ι → k, ∃ E ∈ S, letI := scalar Y E.val
        letI := Y.stalkScalars E.val
        ∃ u : ι ⊕ τ → Y.S.presheaf.stalk E.val, incl Y E.val ∘ u = t ∧
        ∀ P : MvPolynomial (ι ⊕ τ) k, aeval (Sum.elim (algebraMap k F ∘ c) v) P ≠ 0 →
          aeval (residue Y E.val ∘ u) P ≠ 0) :
    ∃ E ∈ S, letI := scalar Y E.val
      letI := Y.stalkScalars E.val
      ∃ u : ι ⊕ τ → Y.S.presheaf.stalk E.val, incl Y E.val ∘ u = t ∧
        AlgebraicIndependent k (residue Y E.val ∘ u) := by
  by_contra hn
  have hrel (E : S) : letI := scalar Y E.val.val
      letI := Y.stalkScalars E.val.val
      ∃ P : MvPolynomial (ι ⊕ τ) k, P ≠ 0 ∧
      ∀ u : ι ⊕ τ → Y.S.presheaf.stalk E.val.val, incl Y E.val.val ∘ u = t →
        aeval (residue Y E.val.val ∘ u) P = 0 := by
    letI := scalar Y E.val.val
    letI := Y.stalkScalars E.val.val
    by_cases h : ∃ u : ι ⊕ τ → Y.S.presheaf.stalk E.val.val, incl Y E.val.val ∘ u = t
    · obtain ⟨u,hu⟩ := h
      have hni : ¬ AlgebraicIndependent k (residue Y E.val.val ∘ u) :=
        fun hi => hn ⟨E,E.property,u,hu,hi⟩
      rw [algebraicIndependent_iff] at hni
      push Not at hni
      obtain ⟨P,hP,hne⟩ := hni
      refine ⟨P,hne,fun z hz => ?_⟩
      have he : z = u := funext fun i =>
        IsFractionRing.injective (Y.S.presheaf.stalk E.val.val) Y.S.functionField
          (congrFun (hz.trans hu.symm) i)
      rwa [he]
    exact ⟨1,one_ne_zero,fun u hu => (h ⟨u,hu⟩).elim⟩
  choose P hP using hrel
  obtain ⟨c,hc⟩ := interpolate v hv (∏ E, P E) (Finset.prod_ne_zero_iff.mpr (fun E _ => (hP E).1))
  obtain ⟨E,hE,u,hu,h⟩ := hs c
  apply h _ hc
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨E,hE⟩ : S)) ((hP ⟨E,hE⟩).2 u hu)

end BCHM.Directed.Contact
end

/-! Globalizing a primary ideal of a stalk and principalizing its inverse image. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open Scheme.IdealSheafData
open scoped Classical
universe u
namespace BCHM.Directed.Contact
open Session1 Session4
variable {k : Type u} [Field k] {X Y : Variety k}
    {ι : Type}
attribute [local instance] Variety.scalars

private theorem ideal_germ (x : X.S) (J : (Spec (X.S.presheaf.stalk x)).IdealSheafData)
    (U : X.S.affineOpens) (hu : x ∈ U.val) :
    ((J.map (X.S.fromSpecStalk x)).ideal U).map
      (X.S.presheaf.germ _ x hu).hom =
      (J.ideal ⟨⊤, isAffineOpen_top _⟩).comap
        (Scheme.ΓSpecIso (X.S.presheaf.stalk x)).inv.hom := by
  let R := X.S.presheaf.stalk x
  let q := X.S.fromSpecStalk x
  have he : q ⁻¹ᵁ U.val = ⊤ := Scheme.preimage_eq_top_of_closedPoint_mem q (by
    unfold q
    erw [Scheme.fromSpecStalk_closedPoint]
    exact hu)
  have ha : IsAffineOpen (q ⁻¹ᵁ U.val) := by rw [he]; exact isAffineOpen_top _
  let _ : Algebra Γ(X.S, U.val) R := X.S.presheaf.algebra_section_stalk ⟨_, hu⟩
  let p := U.property.primeIdealOf ⟨x, hu⟩
  have : IsLocalization.AtPrime R p.asIdeal := U.property.isLocalization_stalk ⟨_, hu⟩
  have hr : (J.ideal ⟨q ⁻¹ᵁ U.val, ha⟩).comap
      ((Spec R).presheaf.map (homOfLE le_top).op).hom = J.ideal ⟨⊤, isAffineOpen_top _⟩ := by
    generalize q ⁻¹ᵁ U.val = W at he ha ⊢
    subst W
    simp
  have hc : (J.map q).ideal U =
      (((J.ideal ⟨q ⁻¹ᵁ U.val, ha⟩).comap
        ((Spec R).presheaf.map (homOfLE le_top).op).hom).comap (Scheme.ΓSpecIso R).inv.hom).comap
          (X.S.presheaf.germ _ x hu).hom := by
    rw [ideal_map J q U ha]
    unfold q
    erw [Scheme.fromSpecStalk_app (x := x) hu]
    rfl
  rw [hc, hr]
  exact IsLocalization.map_under p.asIdeal.primeCompl R _

theorem global_ideal (x : X.S)
    (v : ι → X.S.presheaf.stalk x) (hm : ∀ i, v i ∈ maximalIdeal _)
    (hcut : ∀ q : PrimeSpectrum (X.S.presheaf.stalk x), (∀ i, v i ∈ q.asIdeal) → q = closedPoint _) :
    ∃ I : X.S.IdealSheafData, (I.support : Set X.S) = closure {x} ∧
      IdealSheafData.stalk I x = Ideal.span (Set.range v) := by
  let R := X.S.presheaf.stalk x
  let J := Ideal.span (Set.range v)
  let K := J.map (Scheme.ΓSpecIso R).inv.hom
  let H := ofIdealTop K
  let I := H.map (X.S.fromSpecStalk x)
  have he : K.comap (Scheme.ΓSpecIso R).inv.hom = J :=
    Ideal.comap_map_of_bijective _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).inv)
  have hs : (H.support : Set (Spec R)) = {closedPoint R} := by
    rw [show H = ofIdealTop K from rfl,coe_support_ofIdealTop, Spec_zeroLocus,
      ← Ideal.coe_comap,he]
    ext q
    constructor
    · intro h
      exact hcut q (fun i => h (Ideal.subset_span (Set.mem_range_self i)))
    rintro (rfl : q = _)
    exact (Ideal.span_le.mpr (Set.range_subset_iff.mpr hm) : J ≤ maximalIdeal R)
  refine ⟨I,?_,?_⟩
  · unfold I
    rw [support_map,Closeds.coe_closure,hs]
    erw [Set.image_singleton,Scheme.fromSpecStalk_closedPoint]
  obtain ⟨U,hu,hx,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  rw [IdealSheafData.stalk_eq_map_germ _ _ ⟨U,hu⟩ hx,ideal_germ]
  exact (congrArg (Ideal.comap (Scheme.ΓSpecIso R).inv.hom)
    (show H.ideal ⟨⊤,isAffineOpen_top _⟩ = K by simp [H])).trans he

variable {W : Variety k}

theorem prime_above {W : Variety k} (a : Modification W X)
    (hw : IsNormal W.S) (x : X.S) (I : X.S.IdealSheafData)
    (hI : (I.support : Set X.S) = closure {x}) (hinv : ∀ y, InvertibleAt (I.comap a.f) y) :
    ∀ y : W.S, a.f y = x → ∃ E : Prime W, E.val ⤳ y ∧ a.f E.val = x := by
  intro y hy
  obtain ⟨A,hyA,t,ht,he⟩ := hinv y
  have : Nonempty A.val := ⟨⟨y,hyA⟩⟩
  have : IsDomain Γ(W.S,A.val) := IsIntegral.component_integral _
  let f := W.S.germToFunctionField A.val t
  have hf : f ≠ 0 := (map_ne_zero_iff _ (W.S.germToFunctionField_injective _)).mpr
    (mem_nonZeroDivisors_iff_ne_zero.mp ht)
  obtain ⟨D,hD,_⟩ := principalExists f hf
  have hm (z : W.S) (hz : z ∈ A.val) : z ∉ support D ↔ a.f z ∉ closure {x} := by
    have hg : algebraMap _ W.S.functionField (W.S.presheaf.germ A.val z hz t) = f :=
      W.S.algebraMap_germ_eq_germToFunctionField hz _
    have hg' : LocalEquation D z f := ⟨⊤,trivial,hD.1,fun P _ => hD.2 P⟩
    rw [← BPF.unitOfFrame hw hg hg',← Ideal.span_singleton_eq_top]
    have heq := IdealSheafData.stalk_eq_top_iff_not_mem_support (I.comap a.f) z
    rw [IdealSheafData.stalk_eq_map_germ _ _ A hz,he,Ideal.map_span,Set.image_singleton,
      Scheme.IdealSheafData.support_comap] at heq
    rw [← hI]
    exact heq
  have hyD : y ∈ support D := by
    by_contra hn
    exact (hm y hyA).mp hn (by rw [hy]; exact subset_closure rfl)
  obtain ⟨E,hE,hyE⟩ := Set.mem_iUnion₂.mp hyD
  have hs := specializes_iff_mem_closure.mpr hyE
  have hxE : a.f E.val ∈ closure {x} := by
    by_contra hn
    exact (hm _ (hs.mem_open A.val.isOpen hyA)).mpr hn
      (Set.mem_iUnion₂.mpr ⟨E,hE,subset_closure rfl⟩)
  exact ⟨E,hs,(((hs.map a.f.continuous).trans (specializes_of_eq hy)).antisymm
    (specializes_iff_mem_closure.mpr hxE)).eq⟩


end BCHM.Directed.Contact
end

/-! Specialize the ratios of a system of parameters to arbitrary
constants on a model principalizing its ideal. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.Directed.Contact
variable {k : Type u} [Field k] {X Y : Variety k} {d : ℕ}
attribute [local instance] Variety.scalars

private theorem ratios_local {R : Type u} [CommRing R] [IsLocalRing R] [IsDomain R]
    (q : PrimeSpectrum R) (v : Fin (d+1) → R) (hv : v 0 ∉ q.asIdeal)
    (c : Fin d → R) (h : ∀ i, v i.succ - c i * v 0 ∈ q.asIdeal)
    (b : R) (hb : Ideal.span (Set.range v) = Ideal.span {b}) :
    ∃ u : Fin d → R, ∀ i, v i.succ = v 0 * u i ∧ u i - c i ∈ maximalIdeal R := by
  have hne : b ≠ 0 := by
    intro he
    have hm : v 0 ∈ Ideal.span (Set.range v) := Ideal.mem_span_range_self
    rw [hb,he,Ideal.span_singleton_eq_bot.mpr rfl] at hm
    exact hv ((show (⊥ : Ideal R) ≤ q.asIdeal from bot_le) hm)
  obtain ⟨j,hj,hv'⟩ := Graphs.graph_local_member v hne hb
  choose z hz using hv'
  have hn : v j ∉ q.asIdeal := by
    intro hm
    apply hv
    rw [hz 0]
    exact Ideal.mul_mem_right _ _ hm
  have hm (i) : z i.succ - c i * z 0 ∈ maximalIdeal R := by
    have he : v j * (z i.succ - c i * z 0) = v i.succ - c i * v 0 := by
      rw [mul_sub,← hz i.succ, hz 0,mul_left_comm (v j)]
    exact (le_maximalIdeal_of_isPrime q.asIdeal)
      ((q.isPrime.mem_or_mem ((congrArg (· ∈ q.asIdeal) he).mpr (h i))).resolve_left hn)
  have hu : IsUnit (z 0) := by
    apply notMem_maximalIdeal.mp
    intro he
    have hmax (i) : z i ∈ maximalIdeal R := by
      cases i using Fin.cases with
      | zero => exact he
      | succ i => exact ((maximalIdeal R).sub_mem_iff_left (Ideal.mul_mem_left _ (c i) he)).mp (hm i)
    have he' := (mul_left_cancel₀ hj ((hz j).symm.trans (mul_one (v j)).symm))
    exact (show (1 : R) ∈ maximalIdeal R from he' ▸ hmax j) isUnit_one
  obtain ⟨e,he⟩ := isUnit_iff_exists_inv.mp hu
  refine ⟨fun i => e * z i.succ,fun i => ⟨?_,?_⟩⟩
  · rw [hz 0, mul_assoc,← mul_assoc (z 0),he,one_mul,← hz]
  have heq : e * z i.succ - c i = e * (z i.succ - c i * z 0) := by
    rw [mul_sub,mul_left_comm e (c i),mul_comm e (z 0),he,mul_one]
  rw [heq]
  exact Ideal.mul_mem_left _ _ (hm i)

private theorem ratio_prime {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (hd : ringKrullDim R = (d+1 : ℕ))
    (v : Fin (d+1) → R) (hm : ∀ i, v i ∈ maximalIdeal R)
    (hcut : ∀ q : PrimeSpectrum R, (∀ i, v i ∈ q.asIdeal) → q = closedPoint _)
    (c : Fin d → R) : ∃ q : PrimeSpectrum R, v 0 ∉ q.asIdeal ∧
      ∀ i, v i.succ - c i * v 0 ∈ q.asIdeal := by
  by_contra hn
  let w (i) := v i.succ - c i * v 0
  have hh := height_equations w (fun i =>
    (maximalIdeal R).sub_mem (hm _) (Ideal.mul_mem_left _ _ (hm _))) (by
    intro q h
    have h0 : v 0 ∈ q.asIdeal := by_contra fun h0 => hn ⟨q,h0,h⟩
    apply hcut q
    intro i
    cases i using Fin.cases with
    | zero => exact h0
    | succ i => exact (q.asIdeal.sub_mem_iff_left (Ideal.mul_mem_left _ (c i) h0)).mp (h i))
  rw [hd,Fintype.card_fin] at hh
  exact (Nat.not_succ_le_self d) (by exact_mod_cast hh)

set_option maxHeartbeats 1200000 in
theorem ratios (x : X.S) (hd : Order.coheight x = (d+1 : ℕ))
    (v : Fin (d+1) → X.S.presheaf.stalk x) (hm : ∀ i, v i ∈ maximalIdeal _)
    (hcut : ∀ q : PrimeSpectrum (X.S.presheaf.stalk x), (∀ i, v i ∈ q.asIdeal) → q = closedPoint _)
    (I : X.S.IdealSheafData) (hi : IdealSheafData.stalk I x = Ideal.span (Set.range v))
    (a : Modification Y X) (ha : ∀ y, InvertibleAt (I.comap a.f) y) (c : Fin d → k) :
    ∃ y : Y.S, a.f y = x ∧
      letI := Y.stalkScalars y
      ∃ u : Fin d → Y.S.presheaf.stalk y, ∀ i,
        incl Y y (u i) = a.pull (incl X x (v i.succ) / incl X x (v 0)) ∧
        u i - algebraMap k _ (c i) ∈ maximalIdeal _ := by
  letI := X.stalkScalars x
  obtain ⟨p,hp,he⟩ := ratio_prime (by
    rw [ringKrullDim_stalk_eq_coheight,hd,WithBot.coe_natCast]) v hm hcut (algebraMap k _ ∘ c)
  obtain ⟨z,hz⟩ := Resolution.surjective a (X.S.fromSpecStalk x p)
  have : IsProper a.f := isProper_of_isProjectiveMorphism a.f a.projective.1
  obtain ⟨y,hzy,hy⟩ := lift_specialization a.f a.f.isClosedMap z (show a.f z ⤳ x from by
    rw [hz]
    exact ((specializes_closedPoint p).map (X.S.fromSpecStalk x).continuous).trans
      (specializes_of_eq Scheme.fromSpecStalk_closedPoint))
  refine ⟨y,hy,?_⟩
  subst x
  letI := Y.stalkScalars y
  let q := germPrime hzy
  have heq : p = Spec.map (a.f.stalkMap y) q := by
    apply (X.S.fromSpecStalk (a.f y)).isEmbedding.injective
    have hq : Y.S.fromSpecStalk y q = z := image_germPrime hzy
    erw [← Scheme.Hom.comp_apply,Scheme.SpecMap_stalkMap_fromSpecStalk,Scheme.Hom.comp_apply]
    exact hz.symm.trans (congrArg a.f hq.symm)
  rw [heq] at hp he
  let w := (a.f.stalkMap y).hom ∘ v
  obtain ⟨U,hU,t,_,ht⟩ := ha y
  have hb : Ideal.span (Set.range w) = Ideal.span {Y.S.presheaf.germ U.val y hU t} := by
    have h := stalk_comap I a.f y
    rw [IdealSheafData.stalk_eq_map_germ _ _ U hU,ht,Ideal.map_span,Set.image_singleton,
      hi,Ideal.map_span,← Set.range_comp] at h
    exact h.symm
  obtain ⟨u,hu⟩ := ratios_local q w hp (algebraMap k _ ∘ c) (fun i => by
    have hi := he i
    change (a.f.stalkMap y).hom (v i.succ -
      algebraMap k _ (c i) * v 0) ∈ q.asIdeal at hi
    have hc : (a.f.stalkMap y).hom (algebraMap k _ (c i)) = algebraMap k _ (c i) := by
      apply IsFractionRing.injective _ Y.S.functionField
      change incl Y y _ = incl Y y _
      rw [show ∀ r, incl Y y ((a.f.stalkMap y).hom r) = a.pull (incl X _ r)
        from fun r => (Resolution.stalk_comm a y r).symm,
        AlgHom.commutes,AlgHom.commutes,Modification.pull_constants]
    rw [map_sub,map_mul,hc] at hi
    exact hi) _ hb
  refine ⟨u,fun i => ⟨?_,(hu i).2⟩⟩
  have hne : w 0 ≠ 0 := fun e => hp (show w 0 ∈ q.asIdeal from e ▸ q.asIdeal.zero_mem)
  have he' (j) : a.pull (incl X (a.f y) (v j)) = incl Y y (w j) := Resolution.stalk_comm a y _
  rw [map_div₀,he',he', (hu i).1,map_mul,mul_div_cancel_left₀]
  exact (map_ne_zero_iff _ (IsFractionRing.injective (Y.S.presheaf.stalk y)
    Y.S.functionField)).mpr hne

end BCHM.Directed.Contact
end

/-! Transfer of nonvanishing from the chosen points of the fibre to
the generic points of its divisorial components. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing MvPolynomial
open scoped Classical
universe u
namespace BCHM.Directed.Contact
variable {k : Type u} [Field k] {X Y : Variety k} {ι τ : Type} {d n : ℕ}
attribute [local instance] Variety.scalars

theorem regular_pull (a : Modification Y X) (y : Y.S) :
    letI := X.stalkScalars (a.f y)
    letI := Y.stalkScalars y
    ∃ φ : X.S.presheaf.stalk (a.f y) →ₐ[k] Y.S.presheaf.stalk y,
      (∀ b, incl Y y (φ b) = a.pull (incl X (a.f y) b)) ∧ φ.toRingHom = (a.f.stalkMap y).hom := by
  letI := X.stalkScalars (a.f y)
  letI := Y.stalkScalars y
  have he (b) : incl Y y ((a.f.stalkMap y).hom b) = a.pull (incl X (a.f y) b) :=
    (Resolution.stalk_comm a y b).symm
  refine ⟨{ (a.f.stalkMap y).hom with commutes' := ?_ },he,?_⟩
  · intro c
    apply IsFractionRing.injective _ Y.S.functionField
    change incl Y y ((a.f.stalkMap y).hom (algebraMap k _ c)) = incl Y y (algebraMap k _ c)
    rw [he,AlgHom.commutes,AlgHom.commutes,Modification.pull_constants]
  · rfl

theorem order_positive (a : Modification Y X) (hy : IsNormal Y.S) (E : Prime Y)
    (x : X.S) (he : a.f E.val = x) {u : X.S.presheaf.stalk x}
    (hu : u ≠ 0) (hm : u ∈ maximalIdeal _) : 0 < ord E (a.pull (incl X x u)) := by
  subst x
  have := primeStalkDVR hy E
  letI := X.stalkScalars (a.f E.val)
  letI := Y.stalkScalars E.val
  obtain ⟨φ,hφ,hl⟩ := regular_pull a E.val
  have hu' : φ u ≠ 0 := by
    intro he
    have h' := hφ u
    rw [he,map_zero] at h'
    exact hu ((IsFractionRing.injective _ X.S.functionField)
      ((map_eq_zero_iff _ a.pull.injective).mp h'.symm |>.trans (map_zero _).symm))
  have hm' : φ u ∈ maximalIdeal _ := by
    intro hn
    change IsUnit (φ.toRingHom u) at hn
    rw [hl] at hn
    exact hm ((isUnit_map_iff (a.f.stalkMap E.val).hom u).mp hn)
  rw [← hφ]
  exact (Scheme.mem_maximalIdeal_iff_one_le_ord hu').mp hm'

theorem unit_transfer {x : X.S} {y : Y.S} (a : Modification Y X) (hy : a.f y = x)
    (b : ι → X.S.presheaf.stalk x) (s : ι → Y.S.presheaf.stalk y)
    (h : letI := scalar Y y
         letI := Y.stalkScalars y
         ∀ i, ∃ r, incl Y y r = a.pull (incl X x (b i)) ∧ residue Y y (s i) = residue Y y r)
    (P : MvPolynomial ι k)
    (hn : letI := scalar X x
          letI := X.stalkScalars x
          aeval (residue X x ∘ b) P ≠ 0) :
    letI := Y.stalkScalars y
    IsUnit (aeval s P) := by
  subst x
  letI := Y.stalkScalars y
  letI := scalar Y y
  letI := X.stalkScalars (a.f y)
  letI := scalar X (a.f y)
  obtain ⟨φ,hφ,_⟩ := regular_pull a y
  have he : residue Y y ∘ s = residue Y y ∘ (φ ∘ b) := by
    funext i
    obtain ⟨r,hr,hs⟩ := h i
    have her : r = φ (b i) := IsFractionRing.injective _ Y.S.functionField
      (hr.trans (hφ _).symm)
    exact hs.trans (congrArg (residue Y y) her)
  change aeval (fun i => residue X (a.f y) (b i)) P ≠ 0 at hn
  rw [← comp_aeval_apply] at hn
  have hu : IsUnit (aeval b P) := (residue_ne_zero_iff_isUnit _).mp hn
  apply (residue_ne_zero_iff_isUnit _).mp
  change residue Y y (aeval s P) ≠ 0
  rw [comp_aeval_apply]
  change aeval (residue Y y ∘ s) P ≠ 0
  rw [he]
  change aeval (fun i => residue Y y (φ (b i))) P ≠ 0
  rw [← comp_aeval_apply,← comp_aeval_apply]
  exact (residue_ne_zero_iff_isUnit _).mpr (hu.map φ)

theorem image_transfer {x : X.S} {y : Y.S} (a : Modification Y X) (hy : a.f y = x)
    (E : Prime Y) (hs : E.val ⤳ y)
    (c : ι → k) (u : τ → X.S.presheaf.stalk x)
    (v : ι → X.F) (w : ι → Y.S.presheaf.stalk y)
    (hw : letI := Y.stalkScalars y
          ∀ i, incl Y y (w i) = a.pull (v i) ∧ w i - algebraMap k _ (c i) ∈ maximalIdeal _) :
    letI := X.stalkScalars x
    letI := scalar X x
    letI := scalar Y E.val
    letI := Y.stalkScalars E.val
    ∃ t : ι ⊕ τ → Y.S.presheaf.stalk E.val,
      incl Y E.val ∘ t = a.pull ∘ Sum.elim v (incl X x ∘ u) ∧
      ∀ P : MvPolynomial (ι ⊕ τ) k, aeval (Sum.elim (algebraMap k _ ∘ c) (residue X x ∘ u)) P ≠ 0 →
        aeval (residue Y E.val ∘ t) P ≠ 0 := by
  subst x
  letI := X.stalkScalars (a.f y)
  letI := scalar X (a.f y)
  letI := scalar Y E.val
  letI := Y.stalkScalars E.val
  letI := Y.stalkScalars y
  letI := scalar Y y
  obtain ⟨φ,hφ,_⟩ := regular_pull a y
  let s := Sum.elim w (φ ∘ u)
  let b := Sum.elim (algebraMap k (X.S.presheaf.stalk (a.f y)) ∘ c) u
  let σ : Y.S.presheaf.stalk y →ₐ[k] Y.S.presheaf.stalk E.val :=
    { (Y.S.presheaf.stalkSpecializes hs).hom with
      commutes' := fun r => by
        apply IsFractionRing.injective _ Y.S.functionField
        change incl Y E.val (Y.S.presheaf.stalkSpecializes hs (algebraMap k _ r)) = incl Y E.val (algebraMap k _ r)
        rw [specialize_germ,AlgHom.commutes,AlgHom.commutes] }
  refine ⟨σ ∘ s,?_,?_⟩
  · funext i
    change incl Y E.val (Y.S.presheaf.stalkSpecializes hs (s i)) = _
    rw [specialize_germ]
    cases i with
    | inl i => exact (hw i).1
    | inr i => exact hφ (u i)
  intro P hp
  have hb : residue X (a.f y) ∘ b =
      Sum.elim (algebraMap k _ ∘ c) (residue X (a.f y) ∘ u) := by
    funext i
    cases i <;> simp [b]
  rw [← hb] at hp
  have hu := unit_transfer a (y := y) rfl b s (by
    rintro (i|i)
    · refine ⟨algebraMap k _ (c i),?_,?_⟩
      · simp [b,Modification.pull_constants]
      change residue Y y (w i) = residue Y y (algebraMap k _ (c i))
      rw [← sub_eq_zero,← map_sub]
      exact (residue_eq_zero_iff _).mpr (hw i).2
    exact ⟨φ (u i),hφ _,rfl⟩) P hp
  change aeval (fun i => residue Y E.val (σ (s i))) P ≠ 0
  rw [← comp_aeval_apply,← comp_aeval_apply]
  exact (residue_ne_zero_iff_isUnit _).mpr (hu.map σ)

end BCHM.Directed.Contact
end

/-! A contact place for a system of local equations. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.Directed.Contact
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : Variety k}
    {K B : Divisor X} {d n : ℕ}
attribute [local instance] Variety.scalars

private theorem place (hx : IsNormal X.S) (x : X.S) (hd : Order.coheight x = (d+1 : ℕ))
    (v : Fin (d+1) → X.S.presheaf.stalk x) (hne : v 0 ≠ 0)
    (hm : ∀ i, v i ∈ maximalIdeal _)
    (hcut : ∀ q : PrimeSpectrum (X.S.presheaf.stalk x), (∀ i, v i ∈ q.asIdeal) → q = closedPoint _)
    (u : Fin n → X.S.presheaf.stalk x)
    (hu : letI := X.stalkScalars x
          letI := scalar X x
          AlgebraicIndependent k (residue X x ∘ u)) :
    ∃ (Y : Variety k) (a : Modification Y X) (E : Prime Y), IsNormal Y.S ∧ a.f E.val = x ∧
      letI := X.stalkScalars x
      letI := scalar Y E.val
      letI := Y.stalkScalars E.val
      ∃ t : Fin d ⊕ Fin n → Y.S.presheaf.stalk E.val,
        incl Y E.val ∘ t = a.pull ∘ Sum.elim
          (fun i => incl X x (v i.succ) / incl X x (v 0)) (incl X x ∘ u) ∧
        AlgebraicIndependent k (residue Y E.val ∘ t) := by
  letI := X.stalkScalars x
  letI := scalar X x
  obtain ⟨I,hI,hi⟩ := global_ideal x v hm hcut
  have hn : I ≠ ⊥ := by
    intro hz
    obtain ⟨U,hU,hx',_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
    rw [hz,IdealSheafData.stalk_eq_map_germ _ _ ⟨U,hU⟩ hx',Scheme.IdealSheafData.ideal_bot,
      Pi.bot_apply,Ideal.map_bot] at hi
    exact hne (show v 0 ∈ (⊥ : Ideal _) from hi.symm ▸ (show v 0 ∈ Ideal.span (Set.range v) from
        Ideal.mem_span_range_self))
  obtain ⟨Y,a,hy,_,ha⟩ := Resolution.normalized_blowup hx I hn
  have hs : {E : Prime Y | a.f E.val = x}.Finite := by
    refine (finiteOrderSupport (a.pull (incl X x (v 0)))).subset ?_
    exact fun E he => (order_positive a hy E x he hne (hm 0)).ne'
  obtain ⟨E,hE,h⟩ := independent_component _ hu hs.toFinset
    (a.pull ∘ Sum.elim (fun i : Fin d => incl X x (v i.succ) / incl X x (v 0)) (incl X x ∘ u))
    (by
      intro c
      obtain ⟨y,hy',w,hw⟩ := ratios x hd v hm hcut I hi a ha c
      obtain ⟨E,hEy,hEx⟩ := prime_above a hy x I hI ha y hy'
      exact ⟨E,hs.mem_toFinset.mpr hEx,image_transfer a hy' E hEy c u _ w hw⟩)
  exact ⟨Y,a,E,hy,hs.mem_toFinset.mp hE,h⟩

private theorem at_nonunit {x : X.S} (P : Prime X) (hp : P.val ⤳ x)
    (u : X.S.presheaf.stalk x) (hu : IsUnit (X.S.presheaf.stalkSpecializes hp u)) :
    incl X x u ∈ Set.range (algebraMap (X.S.presheaf.stalk P.val) X.S.functionField) ∧
    ord P (incl X x u) = 0 := by
  rw [← specialize_germ hp u]
  exact ⟨Set.mem_range_self _,Scheme.ord_algebraMap_eq_zero_of_isUnit hu⟩

private theorem quotient_unit {x : X.S} (P : Prime X) (hp : P.val ⤳ x)
    (u v : X.S.presheaf.stalk x) (hu : IsUnit (X.S.presheaf.stalkSpecializes hp u))
    (hv : IsUnit (X.S.presheaf.stalkSpecializes hp v)) :
    incl X x u / incl X x v ∈ Set.range (algebraMap (X.S.presheaf.stalk P.val) X.S.functionField) ∧
    ord P (incl X x u / incl X x v) = 0 := by
  obtain ⟨a,ha⟩ := isUnit_iff_exists_inv.mp hv
  let j := incl X P.val
  let b := X.S.presheaf.stalkSpecializes hp u * a
  have hb : IsUnit b := hu.mul (isUnit_iff_exists_inv.mpr ⟨_,(mul_comm _ _).trans ha⟩)
  have he : incl X x u / incl X x v = j b := by
    rw [← specialize_germ hp u,← specialize_germ hp v]
    have ha' := congrArg j ha
    rw [map_mul,map_one] at ha'
    unfold b
    rw [map_mul,div_eq_mul_inv,← eq_inv_of_mul_eq_one_left ((mul_comm _ _).trans ha')]
  rw [he]
  exact ⟨Set.mem_range_self _,Scheme.ord_algebraMap_eq_zero_of_isUnit hb⟩

theorem snc_parameters [CharZero k] (h : Dlt K B) (x : X.S)
    (hd : Order.coheight x = (d+1 : ℕ)) (hn : topologicalKrullDim X.S = (n+(d+1) : ℕ))
    (v : Fin (d+1) → X.S.presheaf.stalk x) (hv : ∀ i, v i ≠ 0 ∧ v i ∈ maximalIdeal _)
    (hcut : ∀ q : PrimeSpectrum (X.S.presheaf.stalk x), (∀ i, v i ∈ q.asIdeal) → q = closedPoint _)
    (hgood : ∀ P : Prime X, ∀ hp : x ∈ P.locus, B P ≠ 1 → ∀ i,
        IsUnit (X.S.presheaf.stalkSpecializes (show P.val ⤳ x from
          specializes_iff_mem_closure.mpr hp) (v i))) :
    SNCAt B x := by
  letI := X.stalkScalars x
  letI := scalar X x
  obtain ⟨u,hu⟩ := lift_basis x hd hn
  have hunit (i) : IsUnit (u i) := (residue_ne_zero_iff_isUnit _).mp (hu.ne_zero i)
  obtain ⟨Y,a,E,hy,he,s,hs,hi⟩ := place h.1.2.1.1 x hd v (hv 0).1 (fun i => (hv i).2) hcut u hu
  letI := scalar Y E.val
  letI := Y.stalkScalars E.val
  let e : Fin (d+n) ≃ Fin d ⊕ Fin n := finSumFinEquiv.symm
  let g := Sum.elim (fun i : Fin d => incl X x (v i.succ) / incl X x (v 0)) (incl X x ∘ u)
  let t : Fin (d+n+1) → X.F := Fin.cons (incl X x (v 0)) (g ∘ e)
  have hdim : topologicalKrullDim X.S = (d+n+1 : ℕ) := by
    rw [hn,add_comm d n,add_assoc]
  have ht (i) : t i ≠ 0 := by
    have hne (j) : incl X x (v j) ≠ 0 := Scheme.algebraMap_functionField_ne_zero (hv j).1
    cases i using Fin.cases with
    | zero => exact hne 0
    | succ i =>
      change g (e i) ≠ 0
      cases e i with
      | inl j => exact div_ne_zero (hne _) (hne _)
      | inr j => exact (IsUnit.map (incl X x) (hunit j)).ne_zero
  have hpos := order_positive a hy E x he (hv 0).1 (hv 0).2
  suffices SNCAt B (a.f E.val) by rwa [he] at this
  refine dvr_snc h hdim a hy E t ht hpos (s ∘ e)
    (fun i => (congrFun hs (e i)).symm) (hi.comp e e.injective) ?_
  intro P hP hb i
  rw [he] at hP
  have hsp : P.val ⤳ x := specializes_iff_mem_closure.mpr hP
  cases i using Fin.cases with
  | zero => exact at_nonunit P hsp _ (hgood P hP hb 0)
  | succ i =>
    simp only [t,Fin.cons_succ,Function.comp_apply]
    cases e i with
    | inl j => exact quotient_unit P hsp _ _ (hgood P hP hb j.succ) (hgood P hP hb 0)
    | inr j => exact at_nonunit P hsp (u j) ((hunit j).map (X.S.presheaf.stalkSpecializes hsp).hom)

end BCHM.Directed.Contact
end

/-! The generic points of the intersections of unit divisors are SNC in
characteristic zero. The local dimension bounds the number of equations
from below. By induction, every subcollection of that size has isolated
intersection at the point, so its normalized blowup gives a contact prime. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.Directed
open Contact Session4
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
   {X : Variety k} {K B : Divisor X}

theorem generic_snc_zero (hf : QFactorial X) (h : Dlt K B) (x : X.S)
    (hx : Stratum B (closure {x})) : SNCAt B x := by
  obtain ⟨m,hm⟩ := dimensionNatural X
  generalize he : (Order.coheight x).toNat = d
  induction d using Nat.strong_induction_on generalizing x with
  | ind d ih =>
    obtain ⟨hl,hx'⟩ := depth_bound hm x
    rw [he] at hl hx'
    obtain ⟨I,⟨P,hP⟩,hu,hmax⟩ := stratum_point.mp hx
    have hd : 1 ≤ d := by
      have hle := Order.coheight_anti (Scheme.le_iff_specializes.mpr
        (specializes_iff_mem_closure.mpr (hu _ hP).2))
      rw [P.property,← hx'] at hle
      exact_mod_cast hle
    obtain ⟨f,hf',hf'',_⟩ := component_cut h.1.2.1.1 hf x I hu hmax
    have hcard : d ≤ I.card := by
      have hh := height_equations f (fun i => (hf' i).2) hf''
      rw [ringKrullDim_stalk_eq_coheight,← hx',Fintype.card_coe] at hh
      exact_mod_cast hh
    obtain ⟨J,hJ,hcard'⟩ := Finset.exists_subset_card_eq hcard
    have hJ' : J.Nonempty := Finset.card_pos.mp (by omega)
    have hmax' (y : X.S) (hy : y ⤳ x) (hJy : ∀ Q ∈ J, y ∈ Q.locus) : y = x := by
      obtain ⟨w,hw,hwy,hmaxw⟩ := generization_in (⋂ Q ∈ J,Q.locus)
        (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_closure)
        (Set.mem_iInter₂.mpr hJy)
      have hu' (Q : Prime X) (hQ : Q ∈ J) : B Q = 1 ∧ w ∈ Q.locus :=
        ⟨(hu _ (hJ hQ)).1,Set.mem_iInter₂.mp hw Q hQ⟩
      have hs : Stratum B (closure {w}) := stratum_point.mpr
        ⟨J,hJ',hu',fun z hz hz' => hmaxw z (Set.mem_iInter₂.mpr hz') hz⟩
      by_cases hwe : w = x
      · exact (hy.antisymm (hwe ▸ hwy)).eq
      have hlt : x < w := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr (hwy.trans hy))
        (fun hw => hwe ((hwy.trans hy).antisymm (Scheme.le_iff_specializes.mp hw)).eq)
      have hlt' := Order.coheight_strictAnti hlt (by
        rw [← (depth_bound hm w).2]; exact WithTop.coe_lt_top _)
      rw [← (depth_bound hm w).2,← hx'] at hlt'
      have hlt'' : (Order.coheight w).toNat < d := by exact_mod_cast hlt'
      have hb := units_bound (ih _ hlt'' w hs rfl) J hu'
      rw [hcard',← (depth_bound hm w).2] at hb
      exact (hlt''.not_ge (by exact_mod_cast hb)).elim
    obtain ⟨v,hv,hcut,hgood⟩ :=
      component_cut h.1.2.1.1 hf x J (fun Q hQ => hu Q (hJ hQ)) hmax'
    cases d with
    | zero => omega
    | succ d =>
      let e : Fin (d+1) ≃ J :=
        (Fintype.equivFinOfCardEq (by simpa using hcard')).symm
      exact snc_parameters h x hx'.symm (n := m-(d+1)) (by rw [Nat.sub_add_cancel hl]; exact hm)
        (v ∘ e) (fun i => hv (e i)) (fun q hq => hcut q (by
          intro i
          obtain ⟨j,rfl⟩ := e.surjective i
          exact hq j)) (fun R hr hn i => hgood R hr hn (e i))

end BCHM.Directed
end
