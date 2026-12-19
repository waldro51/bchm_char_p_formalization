module

public import BCHM.Resolution
public import StacksFrontier.AlgebraicGeometry.Divisors.FittingIdeals.Basic
import StacksFrontier.AlgebraicGeometry.Scheme.Points.StalkSpecialization
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierStalk.VanishingIdealStalk
import StacksFrontier.RingTheory.RegularLocalRing.RegularParameterFactorization
import StacksFrontier.AlgebraicGeometry.UnitsNormalProper.Hartogs
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! The comparison between strict crossings and prime equations follows
BCHM.Session4.ExSNC. That module already depends on the perturbation theorem
in Divisors. Here we use only the finiteness of the order support, so the
comparison is available before proving perturbation. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session3
variable {k : Type u} [Field k] {X : Variety k}

theorem closureIdealInStalk (V : X.S.affineOpens) {x : X.S} (hx : x ∈ V.1)
    {y : X.S} (h : y ⤳ x) :
    IdealSheafData.stalk (Scheme.IdealSheafData.vanishingIdeal (Closeds.closure {y})) x =
      (IsLocalRing.maximalIdeal (X.S.presheaf.stalk y)).comap
        (X.S.presheaf.stalkSpecializes h).hom := by
  have hy : y ∈ V.1 := h.mem_open V.1.isOpen hx
  let S := X.S.presheaf.stalk x
  let T := X.S.presheaf.stalk y
  let p : Ideal Γ(X.S,V.1) := (V.2.primeIdealOf ⟨x, hx⟩).asIdeal
  let q : Ideal Γ(X.S,V.1) := (V.2.primeIdealOf ⟨y, hy⟩).asIdeal
  let : Algebra Γ(X.S,V.1) S := X.S.presheaf.algebra_section_stalk ⟨x, hx⟩
  let : Algebra Γ(X.S,V.1) T := X.S.presheaf.algebra_section_stalk ⟨y, hy⟩
  let : Algebra S T := (X.S.presheaf.stalkSpecializes h).hom.toAlgebra
  have : p.IsPrime := (V.2.primeIdealOf ⟨x, hx⟩).isPrime
  have : q.IsPrime := (V.2.primeIdealOf ⟨y, hy⟩).isPrime
  have : IsLocalization.AtPrime S p := V.2.isLocalization_stalk ⟨x, hx⟩
  have : IsLocalization.AtPrime T q := V.2.isLocalization_stalk ⟨y, hy⟩
  have hqp : q ≤ p := (PrimeSpectrum.le_iff_specializes _ _).mpr (by
    change (Scheme.homeoOfIso V.2.isoSpec) ⟨y, hy⟩ ⤳ (Scheme.homeoOfIso V.2.isoSpec) ⟨x, hx⟩
    exact ((subtype_specializes_iff (⟨y, hy⟩ : V.1) ⟨x, hx⟩).mpr h).map
      (Scheme.homeoOfIso V.2.isoSpec).continuous)
  have : IsScalarTower Γ(X.S,V.1) S T := IsScalarTower.of_algebraMap_eq' <| by
    exact congrArg CommRingCat.Hom.hom (TopCat.Presheaf.germ_stalkSpecializes X.S.presheaf hx h).symm
  have : (Ideal.map (algebraMap Γ(X.S,V.1) S) q).IsPrime :=
    Stacks.StalkSpecialization.isPrime_map_of_le hqp S
  have : IsLocalization.AtPrime T (Ideal.map (algebraMap Γ(X.S,V.1) S) q) :=
    Stacks.StalkSpecialization.isLocalization_atPrime_map_of_le hqp S T
  rw [IdealSheafData.stalk_eq_map_germ _ _ V hx,
    Stacks.Divisors.ideal_vanishingIdeal_closure_singleton y V V.2 hy]
  exact (IsLocalization.AtPrime.under_maximalIdeal T (Ideal.map (algebraMap Γ(X.S,V.1) S) q)).symm

private theorem specializationsMapIdeal (I : X.S.IdealSheafData) (V : X.S.affineOpens)
    {x y : X.S} (hx : x ∈ V.1) (hy : y ⤳ x) :
    (IdealSheafData.stalk I x).map (X.S.presheaf.stalkSpecializes hy).hom =
      IdealSheafData.stalk I y := by
  rw [IdealSheafData.stalk_eq_map_germ _ _ V hx, Ideal.map_map,
    IdealSheafData.stalk_eq_map_germ _ _ V (hy.mem_open V.1.isOpen hx)]
  exact congrArg (fun f : Γ(X.S,V.1) →+* X.S.presheaf.stalk y => (I.ideal V).map f)
    (congrArg CommRingCat.Hom.hom (TopCat.Presheaf.germ_stalkSpecializes X.S.presheaf hx hy))

theorem heightOneIdeal {x : X.S} (P : Prime X) (hp : P.val ⤳ x) :
    letI : Algebra (X.S.presheaf.stalk x) (X.S.presheaf.stalk P.val) :=
      (X.S.presheaf.stalkSpecializes hp).hom.toAlgebra
    ((IsLocalRing.maximalIdeal (X.S.presheaf.stalk P.val)).under
      (X.S.presheaf.stalk x)).height = 1 := by
  let S := X.S.presheaf.stalk x
  let T := X.S.presheaf.stalk P.val
  let : Algebra S T := (X.S.presheaf.stalkSpecializes hp).hom.toAlgebra
  let p : Ideal S := (IsLocalRing.maximalIdeal T).under S
  have : p.IsPrime := Ideal.comap_isPrime _ _
  have : IsLocalization.AtPrime T p := Stacks.StalkSpecialization.isLocalization_atPrime_stalkSpecializes hp
  have he := IsLocalization.AtPrime.ringKrullDim_eq_height p T
  rw [ringKrullDim_stalk_eq_coheight, P.property] at he
  exact_mod_cast he.symm

theorem compatibleGerm {x : X.S} (P : Prime X) (hp : P.val ⤳ x)
    (f : X.S.presheaf.stalk x) :
    algebraMap (X.S.presheaf.stalk P.val) X.S.functionField
        (X.S.presheaf.stalkSpecializes hp f) =
      algebraMap (X.S.presheaf.stalk x) X.S.functionField f := by
  obtain ⟨U, hx, g, hg⟩ := X.S.presheaf.exists_germ_eq f
  have hpU := hp.mem_open U.isOpen hx
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  rw [← hg]
  have hcomp := TopCat.Presheaf.germ_stalkSpecializes X.S.presheaf hx hp
  have hcomp' : X.S.presheaf.stalkSpecializes hp (X.S.presheaf.germ U x hx g) =
      X.S.presheaf.germ U P.val hpU g :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hcomp) g
  rw [hcomp', X.S.algebraMap_germ_eq_germToFunctionField hpU, X.S.algebraMap_germ_eq_germToFunctionField hx]

private theorem orderOfStalkEquation (hx : IsNormal X.S) (P : Prime X)
    (f : X.S.presheaf.stalk P.val) (n : ℕ)
    (hf : Ideal.span {f} = IsLocalRing.maximalIdeal (X.S.presheaf.stalk P.val) ^ n) :
    ord P (algebraMap (X.S.presheaf.stalk P.val) X.S.functionField f) = n := by
  have := Stacks.AlgebraicGeometry.UnitsNormalProper.isDiscreteValuationRing_stalk P.property
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (X.S.presheaf.stalk P.val)
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ,
    Ideal.span_singleton_pow, Ideal.span_singleton_eq_span_singleton] at hf
  obtain ⟨e, he⟩ := hf.symm
  exact Scheme.ord_algebraMap_eq_of_eq_unit_mul_pow f e hϖ n (by rw [← he, mul_comm])

theorem supportClosed (D : Divisor X) : IsClosed (support D) :=
  isClosed_biUnion_finset (fun _ _ => isClosed_closure)

private theorem equationOfPrimeStalk (fin : ∀ t : X.F, (Function.support fun P : Prime X => ord P t).Finite)
    (hx : IsNormal X.S) {x : X.S} (V : X.S.affineOpens)
    (hxV : x ∈ V.1) (P : Prime X) (f : X.S.presheaf.stalk x) (hf0 : f ≠ 0)
    (hf : Ideal.span {f} =
      IdealSheafData.stalk (Scheme.IdealSheafData.vanishingIdeal (Closeds.closure {P.val})) x) :
    LocalEquation P.divisor x (algebraMap (X.S.presheaf.stalk x) X.S.functionField f) := by
  let t := algebraMap (X.S.presheaf.stalk x) X.S.functionField f
  have ht : t ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hf0
  have hfinite : (Function.support fun P : Prime X => (ord P t : ℝ)).Finite :=
    (fin t).subset fun P hp h0 => hp (by simp [h0])
  let D : Divisor X := Finsupp.ofSupportFinite _ hfinite
  have hD : Principal D t := ⟨ht, fun _ => rfl⟩
  have hzero (Q : Prime X) (hQ : x ∈ Q.locus) : (D - P.divisor) Q = 0 := by
    have hp := specializes_iff_mem_closure.mpr hQ
    have heq := specializationsMapIdeal
      (Scheme.IdealSheafData.vanishingIdeal (Closeds.closure {P.val})) V hxV hp
    rw [← hf, Ideal.map_span] at heq
    simp only [Set.image_singleton] at heq
    have hst : IdealSheafData.stalk
        (Scheme.IdealSheafData.vanishingIdeal (Closeds.closure {P.val})) Q.val =
        IsLocalRing.maximalIdeal (X.S.presheaf.stalk Q.val) ^ (if Q = P then 1 else 0 : ℕ) := by
      by_cases hPQ : Q = P
      · subst Q
        simpa using Stacks.Divisors.stalk_vanishingIdeal_closure_singleton P.val
      · rw [ite_eq_right hPQ, pow_zero, Ideal.one_eq_top]
        apply (IdealSheafData.stalk_eq_top_iff_not_mem_support _ _).mpr
        change Q.val ∉ ((Scheme.IdealSheafData.vanishingIdeal (Closeds.closure {P.val})).support : Set X.S)
        rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
        intro hz
        have hle : Q.val ≤ P.val := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr hz)
        have hlt := lt_of_le_not_ge hle (fun hge => hPQ (Subtype.ext
          ((Scheme.le_iff_specializes.mp hge).antisymm (Scheme.le_iff_specializes.mp hle)).eq))
        have hh := Order.coheight_strictAnti hlt (show Order.coheight P.val < ⊤ by simp [P.property])
        rw [P.property, Q.property] at hh
        exact (lt_irrefl _ hh)
    have hord := orderOfStalkEquation hx Q (X.S.presheaf.stalkSpecializes hp f) _ (heq.trans hst)
    rw [compatibleGerm Q hp f] at hord
    rw [Finsupp.sub_apply, hD.2 Q, hord]
    by_cases hPQ : Q = P
    · subst Q; simp [Prime.divisor]
    · simp [Prime.divisor, hPQ, Ne.symm hPQ]
  have hx' : x ∉ support (D-P.divisor) := by
    simp only [support, Set.mem_iUnion]
    rintro ⟨Q, hQ, hxQ⟩
    exact Finsupp.mem_support_iff.mp hQ (hzero Q hxQ)
  refine ⟨⟨(support (D-P.divisor))ᶜ, (supportClosed _).isOpen_compl⟩, hx', ht, ?_⟩
  intro Q hQ
  have hnot : Q ∉ (D-P.divisor).support := fun hh =>
    hQ (Set.mem_iUnion.mpr ⟨Q, Set.mem_iUnion.mpr ⟨hh, subset_closure (Set.mem_singleton _)⟩⟩)
  have he := Finsupp.notMem_support_iff.mp hnot
  rw [Finsupp.sub_apply, sub_eq_zero, hD.2 Q] at he
  exact he.symm


theorem sncAtOfStrictAt (fin : ∀ t : X.F, (Function.support fun P : Prime X => ord P t).Finite)
    (hx : IsNormal X.S) (B : Closeds X.S) (D : Divisor X)
    (hB : support D ⊆ B) (x : X.S) (h : StrictAt X.S B x) : SNCAt D x := by
  obtain ⟨hreg, V, hxV, n, t, I, hn, ht, hI⟩ := h
  haveI := hreg
  let S := X.S.presheaf.stalk x
  have hprime (i : Fin n) : _root_.Prime (t i) := by
    let xs := List.ofFn t
    have hgen : Ideal.ofList xs = IsLocalRing.maximalIdeal S := by
      unfold Ideal.ofList
      rw [← ht]
      congr 1
      ext z
      simp [xs, List.mem_ofFn]
    have hlen : xs.length = (IsLocalRing.maximalIdeal S).spanFinrank := by
      rw [List.length_ofFn]
      exact_mod_cast hn.symm.trans (IsRegularLocalRing.spanFinrank_maximalIdeal (R := S)).symm
    exact IsRegularLocalRing.prime_of_mem_of_ofList_eq_maximalIdeal hgen hlen
      (List.mem_ofFn.mpr ⟨i, rfl⟩)
  let PSet := {P : Prime X // D P ≠ 0 ∧ x ∈ P.locus}
  let p (P : PSet) := IdealSheafData.stalk
    (Scheme.IdealSheafData.vanishingIdeal (Closeds.closure {P.val.val})) x
  have hex (P : PSet) : ∃ i : Fin n, Ideal.span {t i} = p P := by
    have hsup : P.val.locus ⊆ B := fun y hy =>
      hB (Set.mem_iUnion.mpr ⟨P.val, Set.mem_iUnion.mpr
        ⟨Finsupp.mem_support_iff.mpr P.property.1, hy⟩⟩)
    have hle := IdealSheafData.stalk_mono (Scheme.IdealSheafData.vanishingIdeal_antimono
      (show Closeds.closure {P.val.val} ≤ B from hsup)) x
    rw [IdealSheafData.stalk_eq_map_germ _ _ V hxV, hI] at hle
    have hmem : ∏ i ∈ I, t i ∈ p P := hle (Ideal.subset_span (Set.mem_singleton _))
    have hsp := specializes_iff_mem_closure.mpr P.property.2
    letI : Algebra S (X.S.presheaf.stalk P.val.val) :=
      (X.S.presheaf.stalkSpecializes hsp).hom.toAlgebra
    let q : Ideal S := (IsLocalRing.maximalIdeal (X.S.presheaf.stalk P.val.val)).under S
    have hq : p P = q := closureIdealInStalk V hxV hsp
    haveI : q.IsPrime := Ideal.comap_isPrime _ _
    have hq1 : q.height = 1 := heightOneIdeal P.val hsp
    rw [hq, Ideal.IsPrime.prod_mem_iff] at hmem
    obtain ⟨i, _, hi⟩ := hmem
    exact ⟨i, (Ideal.eq_span_singleton_of_height_eq_one hq1 hi (hprime i)).symm.trans hq.symm⟩
  choose j hj using hex
  have hjInj : Function.Injective j := by
    intro P Q h
    have hpq : p P = p Q := by rw [← hj P, ← hj Q, h]
    let R := Γ(X.S,V.1)
    let xV : V.1 := ⟨x,hxV⟩
    letI : Algebra R S := X.S.presheaf.algebra_section_stalk xV
    let r : Ideal R := (V.2.primeIdealOf xV).asIdeal
    haveI : r.IsPrime := (V.2.primeIdealOf xV).isPrime
    haveI : IsLocalization.AtPrime S r := V.2.isLocalization_stalk xV
    have hpx := specializes_iff_mem_closure.mpr P.property.2
    have hqx := specializes_iff_mem_closure.mpr Q.property.2
    let pV : V.1 := ⟨P.val.val, hpx.mem_open V.1.isOpen hxV⟩
    let qV : V.1 := ⟨Q.val.val, hqx.mem_open V.1.isOpen hxV⟩
    let p₀ := V.2.primeIdealOf pV
    let q₀ := V.2.primeIdealOf qV
    have hp₀ : p₀.asIdeal ≤ r :=
      (PrimeSpectrum.le_iff_specializes _ _).mpr
        (((subtype_specializes_iff pV xV).mpr hpx).map (Scheme.homeoOfIso V.2.isoSpec).continuous)
    have hq₀ : q₀.asIdeal ≤ r :=
      (PrimeSpectrum.le_iff_specializes _ _).mpr
        (((subtype_specializes_iff qV xV).mpr hqx).map (Scheme.homeoOfIso V.2.isoSpec).continuous)
    have hp₁ : p P = p₀.asIdeal.map (algebraMap R S) := by
      unfold p
      rw [IdealSheafData.stalk_eq_map_germ _ _ V hxV,
        Stacks.Divisors.ideal_vanishingIdeal_closure_singleton P.val.val V V.2 pV.property]
      rfl
    have hq₁ : p Q = q₀.asIdeal.map (algebraMap R S) := by
      unfold p
      rw [IdealSheafData.stalk_eq_map_germ _ _ V hxV,
        Stacks.Divisors.ideal_vanishingIdeal_closure_singleton Q.val.val V V.2 qV.property]
      rfl
    have hmap := congrArg (fun J : Ideal S => J.under R) (hp₁.symm.trans (hpq.trans hq₁))
    rw [IsLocalization.under_map_of_isPrime_disjoint r.primeCompl S p₀.isPrime
        (Set.disjoint_left.mpr fun z hz hz' => hz (hp₀ hz')),
      IsLocalization.under_map_of_isPrime_disjoint r.primeCompl S q₀.isPrime
        (Set.disjoint_left.mpr fun z hz hz' => hz (hq₀ hz'))] at hmap
    apply Subtype.ext
    apply Subtype.ext
    change pV.val = qV.val
    rw [← V.2.fromSpec_primeIdealOf pV, ← V.2.fromSpec_primeIdealOf qV]
    exact congrArg V.2.fromSpec (PrimeSpectrum.ext hmap)
  exact ⟨hreg, n, t, hn, ht, j, hjInj, fun P =>
    equationOfPrimeStalk fin hx V hxV P.val (t (j P)) (hprime _).ne_zero (hj P)⟩

end BCHM.Session3
end
end
