module

public import BCHM.Session3.Weil
public import BCHM.Session4.DirLow
public import BCHM.Session4.ExSNC
public import BCHM.Session4.StageIdeal
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.UFDExtension
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierAffineLocal
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierStalk.VanishingIdealStalk
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierWeilDivisor
public import StacksFrontier.AlgebraicGeometry.Divisors.FittingIdeals.Basic
public import StacksFrontier.AlgebraicGeometry.Divisors.ReducedSubschemeStalkInf
public import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionIntegral
public import StacksFrontier.AlgebraicGeometry.F6Rank89.IdealSheafStalk
public import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.FibreRegularity
public import StacksFrontier.AlgebraicGeometry.Properties.ReducedClosedSubscheme
public import StacksFrontier.AlgebraicGeometry.Variety.Smooth.RegularStalk
public import StacksFrontier.RingTheory.RegularLocalRing.RegularParameterFactorization

/-! Regular parameters and simultaneous transverse cuts of all strata. -/
universe u

set_option maxHeartbeats 1200000

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical

namespace BCHM.Session4

/-- A prime equation that does not divide the old equation cuts the
union by the product of both equations. -/
theorem principalInfOfPrime {R : Type*} [CommRing R] (f g : R)
    (hf : _root_.Prime f) (hn : ¬ f ∣ g) :
    Ideal.span {g} ⊓ Ideal.span {f} = Ideal.span {f*g} := by
  ext x
  simp only [Ideal.mem_inf,Ideal.mem_span_singleton]
  constructor
  · rintro ⟨⟨a,rfl⟩,ha⟩
    obtain ⟨b,hb⟩ := (hf.dvd_or_dvd ha).resolve_left hn
    exact ⟨b,by rw [hb]; ring⟩
  · rintro ⟨a,rfl⟩
    exact ⟨⟨f*a,by ring⟩,⟨g*a,by ring⟩⟩

/-- Appending one nonzero element of the maximal ideal of the
regular quotient drops its dimension by one. -/
theorem appendedParameterQuotient {R : Type*} [CommRing R] {fs : List R}
    (hfs : IsRegularLocalRing (R ⧸ Ideal.ofList fs))
    (hd : ringKrullDim (R ⧸ Ideal.ofList fs) + fs.length = ringKrullDim R)
    (f : R) (hf : Ideal.Quotient.mk (Ideal.ofList fs) f ≠ 0)
    (hfm : ¬ IsUnit (Ideal.Quotient.mk (Ideal.ofList fs) f))
    (hNew : IsRegularLocalRing ((R ⧸ Ideal.ofList fs) ⧸
      Ideal.span {Ideal.Quotient.mk (Ideal.ofList fs) f})) :
    IsRegularLocalRing (R ⧸ Ideal.ofList (fs ++ [f])) ∧
      ringKrullDim (R ⧸ Ideal.ofList (fs ++ [f])) + (fs ++ [f]).length = ringKrullDim R := by
  letI := hfs
  let e := DoubleQuot.quotQuotEquivQuotSup (Ideal.ofList fs) (Ideal.span {f})
  rw [Ideal.ofList_append,Ideal.ofList_singleton]
  have e' : ((R ⧸ Ideal.ofList fs) ⧸ Ideal.span {Ideal.Quotient.mk (Ideal.ofList fs) f}) ≃+*
      R ⧸ (Ideal.ofList fs ⊔ Ideal.span {f}) := by
    have he : Ideal.map (Ideal.Quotient.mk (Ideal.ofList fs)) (Ideal.span {f}) =
        Ideal.span {Ideal.Quotient.mk (Ideal.ofList fs) f} := by rw [Ideal.map_span,Set.image_singleton]
    rw [← he]
    exact e
  letI := hNew
  refine ⟨IsRegularLocalRing.of_ringEquiv e',?_⟩
  have := IsRegularLocalRing.isDomain (R ⧸ Ideal.ofList fs)
  have hdrop := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero hf) (mem_nonunits_iff.mpr hfm)
  rw [← ringKrullDim_eq_of_ringEquiv e']
  rw [List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one,
    add_comm (fs.length : WithBot ℕ∞) 1,← add_assoc,hdrop]
  exact hd

/-- A regular quotient of the expected codimension supplies the
parameter-product equation for a strict crossing. -/
theorem strictOfRegularParameterProduct {X : Scheme.{u}}
    (Z : Closeds X) (x : X) (V : X.affineOpens) (hx : x ∈ V.val)
    (hreg : IsRegularLocalRing (X.presheaf.stalk x))
    (fs : List (X.presheaf.stalk x))
    (hq : IsRegularLocalRing ((X.presheaf.stalk x) ⧸ Ideal.ofList fs))
    (hd : ringKrullDim ((X.presheaf.stalk x) ⧸ Ideal.ofList fs) + fs.length =
      ringKrullDim (X.presheaf.stalk x))
    (he : IdealSheafData.stalk (Scheme.IdealSheafData.vanishingIdeal Z) x =
      Ideal.span {fs.prod}) : StrictAt X Z x := by
  letI := hreg
  obtain ⟨ts,hst,hGen⟩ :=
    IsRegularLocalRing.exists_isSystemOfParameters_append_of_isRegularLocalRing_quotient hq hd
  let xs := fs ++ ts
  let n := xs.length
  let t : Fin n → X.presheaf.stalk x := xs.get
  have hle : fs.length ≤ n := by simp [n,xs]
  let e := Fin.castLEEmb hle
  let J := Finset.univ.map e
  have hs : Set.range t = {z | z ∈ xs} := by
    ext z
    exact List.mem_iff_get.symm
  refine ⟨hreg,V,hx,n,t,J,?_,?_,?_⟩
  · exact hst.2
  · rwa [hs,← Ideal.ofList]
  · have hp : fs.prod = ∏ i ∈ J, t i := by
      change fs.prod = ∏ i ∈ Finset.univ.map e, t i
      rw [Finset.prod_map, ← List.prod_ofFn]
      have hfun : fs.get = fun i => t (e i) := by
        funext i
        exact (List.getElem_append_left i.isLt).symm
      rw [← hfun,List.ofFn_get]
    rw [← IdealSheafData.stalk_eq_map_germ _ x V hx,he,hp]


end BCHM.Session4
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical

namespace BCHM.Session4

variable {X : Scheme.{u}} {x : X}

/-- A smooth cut transverse to the complete local intersection of old
branches preserves their strict crossing with the cut. The regular
quotient records smoothness of that intersection after cutting. -/
theorem strictUnionOfTransverseCut (Z H : Closeds X) (V : X.affineOpens)
    (hx : x ∈ V.val) (hreg : IsRegularLocalRing (X.presheaf.stalk x))
    (fs : List (X.presheaf.stalk x)) (hfs : ∀ a ∈ fs, _root_.Prime a)
    (hq : IsRegularLocalRing ((X.presheaf.stalk x) ⧸ Ideal.ofList fs))
    (hd : ringKrullDim ((X.presheaf.stalk x) ⧸ Ideal.ofList fs) + fs.length =
      ringKrullDim (X.presheaf.stalk x))
    (hZ : IdealSheafData.stalk (Scheme.IdealSheafData.vanishingIdeal Z) x = Ideal.span {fs.prod})
    (f : X.presheaf.stalk x) (hf : _root_.Prime f)
    (hF : IdealSheafData.stalk (Scheme.IdealSheafData.vanishingIdeal H) x = Ideal.span {f})
    (hn : Ideal.Quotient.mk (Ideal.ofList fs) f ≠ 0)
    (hm : ¬ IsUnit (Ideal.Quotient.mk (Ideal.ofList fs) f))
    (hNew : IsRegularLocalRing (((X.presheaf.stalk x) ⧸ Ideal.ofList fs) ⧸
      Ideal.span {Ideal.Quotient.mk (Ideal.ofList fs) f})) : StrictAt X (Z ⊔ H) x := by
  letI := hreg
  letI := IsRegularLocalRing.isDomain (X.presheaf.stalk x)
  obtain ⟨hr,hdim⟩ := appendedParameterQuotient hq hd f hn hm hNew
  have hMem : f ∉ Ideal.ofList fs := fun he => hn (Ideal.Quotient.eq_zero_iff_mem.mpr he)
  have hFactors (a : X.presheaf.stalk x) (ha : a ∈ fs) : ¬ f ∣ a := by
    intro hfa
    have ha' : a ∈ Ideal.ofList fs := Ideal.subset_span ha
    obtain ⟨b,hb⟩ := (hf.associated_of_dvd (hfs a ha) hfa).symm.dvd
    exact hMem (hb.symm ▸ Ideal.mul_mem_right _ _ ha')
  have hprod : ¬ f ∣ fs.prod := by
    intro hp
    have hsplit (l : List (X.presheaf.stalk x)) (hl : ∀ a ∈ l, a ∈ fs)
        (h : f ∣ l.prod) : False := by
      induction l with
      | nil =>
        exact hf.not_unit (isUnit_of_dvd_one (by simpa using h))
      | cons a l ih =>
        rw [List.prod_cons] at h
        exact (hf.dvd_or_dvd h).elim (hFactors a (hl a (by simp)))
          (ih (fun a ha => hl a (List.mem_cons_of_mem _ ha)))
    exact hsplit fs (fun _ h => h) hp
  have hUnion : IdealSheafData.stalk (Scheme.IdealSheafData.vanishingIdeal (Z ⊔ H)) x =
      Ideal.span {(fs ++ [f]).prod} := by
    have hInf : IdealSheafData.stalk (Scheme.IdealSheafData.vanishingIdeal (Z ⊔ H)) x =
        IdealSheafData.stalk (Scheme.IdealSheafData.vanishingIdeal Z) x ⊓
        IdealSheafData.stalk (Scheme.IdealSheafData.vanishingIdeal H) x := by
      rw [Scheme.IdealSheafData.vanishingIdeal_sup]
      simp_rw [IdealSheafData.stalk_eq_map_germ _ x V hx]
      exact @IsLocalization.map_inf _ _ (V.2.primeIdealOf ⟨x,hx⟩).asIdeal.primeCompl
        (X.presheaf.stalk x) _ (X.presheaf.algebra_section_stalk ⟨x,hx⟩)
        (V.2.isLocalization_stalk ⟨x,hx⟩) _ _
    rw [hInf,hZ,hF,principalInfOfPrime f fs.prod hf hprod,List.prod_append,List.prod_singleton,mul_comm]
  exact strictOfRegularParameterProduct (Z ⊔ H) x V hx hreg _ hr hdim hUnion

end BCHM.Session4
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.Ample Stacks.Divisors
open scoped Classical

namespace BCHM.Session4
variable {k : Type u} [Field k] {X : Variety k}

/-- The stalk of a closed subscheme is the corresponding quotient by
the stalk of its ideal. -/
def subschemeQuotientStalk {Y : Scheme.{u}} (I : Y.IdealSheafData) (z : I.subscheme)
    (J : Ideal (Y.presheaf.stalk (I.subschemeι z)))
    (hJ : IdealSheafData.stalk I (I.subschemeι z) = J) :
    (Y.presheaf.stalk (I.subschemeι z) ⧸ J) ≃+* I.subscheme.presheaf.stalk z := by
  have hker : RingHom.ker ((I.subschemeι).stalkMap z).hom = J := by
    rw [← IdealSheafData.stalk_ker_of_isClosedImmersion I.subschemeι z,
      Scheme.IdealSheafData.ker_subschemeι]
    exact hJ
  exact (Ideal.quotEquivOfEq hker.symm).trans
    (((I.subschemeι).stalkMap z).hom.quotientKerEquivOfSurjective
      (I.subschemeι.stalkMap_surjective z))

/-- The smooth zero scheme of a nonzero section of an invertible
module has reduced divisor with the same support. -/
theorem divisorOfSmoothSection (hx : IsNormal X.S) (L : X.S.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.S.sheaf.obj X.S.ringCatSheaf.property L] (s : Γ(L,⊤)) (hs : s ≠ 0)
    (hS : Smooth ((AlgebraicGeometry.zeroScheme X.S L s).subschemeι ≫ X.toSpec)) :
    ∃ H : Divisor X, BPF.IdealDivisor (AlgebraicGeometry.zeroScheme X.S L s) H ∧ Cartier H ∧
      support H = ((AlgebraicGeometry.zeroScheme X.S L s).support : Set X.S) ∧
      (∀ P : Prime X, H P = 0 ∨ H P = 1) := by
  let I := AlgebraicGeometry.zeroScheme X.S L s
  have hInv (x : X.S) : InvertibleAt I x := by
    obtain ⟨V,hV,hxV,t,ht,hIt⟩ := exists_affineOpen_ideal_eq_span_of_isEffectiveCartierDivisor I
      (AlgebraicGeometry.isEffectiveCartierDivisor_zeroScheme_of_ne_zero L s hs) x
    exact ⟨⟨V,hV⟩,hxV,t,ht.mem_nonZeroDivisors,hIt⟩
  have regularQuotient (y : X.S) (f : X.S.presheaf.stalk y)
      (he : IdealSheafData.stalk I y = Ideal.span {f}) (hy : y ∈ I.support) :
      IsRegularLocalRing ((X.S.presheaf.stalk y) ⧸ Ideal.span {f}) := by
    have hmem : y ∈ Set.range I.subschemeι := by
      rwa [Scheme.IdealSheafData.range_subschemeι]
    obtain ⟨z,hz⟩ := hmem
    subst y
    letI := hS
    have := isRegularLocalRing_stalk_of_smooth_over_field (I.subschemeι ≫ X.toSpec) z
    exact IsRegularLocalRing.of_ringEquiv (subschemeQuotientStalk I z _ he).symm
  obtain ⟨H,hH⟩ := idealDivisorExists I hInv
  refine ⟨H,hH,?_,(idealSupport hx hH).2,?_⟩
  · intro x
    obtain ⟨A,hA,t,_,ht,hHt⟩ := hH x
    have : Nonempty A.val := ⟨⟨x,hA⟩⟩
    exact ⟨A.val,X.S.germToFunctionField A.val t,hA,
      by rwa [← X.S.algebraMap_germ_eq_germToFunctionField hA],
      by simpa only [← X.S.algebraMap_germ_eq_germToFunctionField hA] using hHt⟩
  intro P
  obtain ⟨A,hA,t,ht,htn,hHt⟩ := hH P.val
  let f := X.S.presheaf.germ A.val P.val hA t
  have hI : IdealSheafData.stalk I P.val = Ideal.span {f} :=
    IdealSheafData.stalk_eq_span_germ_of_ideal_eq_span (U := A) hA ht
  rw [hHt P hA]
  by_cases hp : P.val ∈ I.support
  · right
    have hreg := regularQuotient P.val f hI hp
    have hf : f ≠ 0 := fun he => htn (by rw [show X.S.presheaf.germ A.val P.val hA t = 0 from he,map_zero])
    have hprime := IsRegularLocalRing.prime_of_isRegularLocalRing_quotient_span_singleton hf hreg
    have := primeStalkDVR hx P
    norm_cast
    exact Scheme.ord_algebraMap_irreducible hprime.irreducible
  · left
    have htop := (stalk_eq_top_iff_notMem_support I P.val).mpr hp
    have hu : IsUnit f := Ideal.span_singleton_eq_top.mp (hI.symm.trans htop)
    norm_cast
    exact Scheme.ord_algebraMap_eq_zero_of_isUnit hu

end BCHM.Session4
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical

namespace BCHM.Session4

variable {k : Type u} [Field k] {X : Variety k}

/- The coordinate prime and regular quotient computations are the local
arguments of Directed.strict_of_snc and Directed.regular_stratum. -/
private theorem cutCoordinatesRegular {R : Type*} [CommRing R] [IsRegularLocalRing R]
    {n : ℕ} (t : Fin n → R) (hd : ringKrullDim R = n)
    (ht : Ideal.span (Set.range t) = IsLocalRing.maximalIdeal R) (I : Finset (Fin n)) :
    IsRegularLocalRing (R ⧸ Ideal.span (t '' (I : Set (Fin n)))) ∧
    ringKrullDim (R ⧸ Ideal.span (t '' (I : Set (Fin n)))) + I.card = ringKrullDim R := by
  let J := Iᶜ
  let S := I.toList.map t
  let T := J.toList.map t
  have hs : S.length = I.card := by simp [S]
  have hst : (S ++ T).length = n := by
    simp [S,T,J,Finset.card_add_card_compl]
  have hgen : Ideal.ofList (S ++ T) = IsLocalRing.maximalIdeal R := by
    rw [Ideal.ofList,← ht]
    congr 1
    ext a
    simp only [Set.mem_ofPred_eq,List.mem_append,S,T,List.mem_map,Finset.mem_toList,
      J,Finset.mem_compl,Set.mem_range]
    constructor
    · rintro (⟨i,_,h⟩|⟨i,_,h⟩) <;> exact ⟨i,h⟩
    rintro ⟨i,rfl⟩
    by_cases hi : i ∈ I
    · exact .inl ⟨i,hi,rfl⟩
    exact .inr ⟨i,hi,rfl⟩
  have hm : (S ++ T).length = (IsLocalRing.maximalIdeal R).spanFinrank := by
    rw [hst]
    exact_mod_cast hd.symm.trans (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).symm
  have h := ((Stacks.RegularLocalRing.RegularSequence.solution R).1 _ hgen hm).2
    S.length (by simp)
  rw [List.take_left,hs] at h
  have hi : Ideal.ofList S = Ideal.span (t '' (I : Set (Fin n))) := by
    rw [Ideal.ofList]
    congr 1
    ext a
    simp [S]
  rwa [hi] at h


private theorem cutCoordinatePrime {R : Type*} [CommRing R] [IsRegularLocalRing R]
    {n : ℕ} (t : Fin n → R) (hd : ringKrullDim R = n)
    (ht : Ideal.span (Set.range t) = IsLocalRing.maximalIdeal R) (i : Fin n) :
    _root_.Prime (t i) := by
  let xs := List.ofFn t
  have hgen : Ideal.ofList xs = IsLocalRing.maximalIdeal R := by
    unfold Ideal.ofList
    rw [← ht]
    congr 1
    ext z
    simp [xs,List.mem_ofFn]
  have hlen : xs.length = (IsLocalRing.maximalIdeal R).spanFinrank := by
    rw [List.length_ofFn]
    exact_mod_cast hd.symm.trans (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).symm
  exact IsRegularLocalRing.prime_of_mem_of_ofList_eq_maximalIdeal hgen hlen
    (List.mem_ofFn.mpr ⟨i,rfl⟩)

private theorem cutOmittedCoordinate {R : Type*} [CommRing R] [IsRegularLocalRing R]
    {n : ℕ} (t : Fin n → R) (hd : ringKrullDim R = n)
    (ht : Ideal.span (Set.range t) = IsLocalRing.maximalIdeal R)
    (I : Finset (Fin n)) (k : Fin n) (h : t k ∈ Ideal.span (t '' (I : Set (Fin n)))) :
    k ∈ I := by
  by_contra hn
  let J := Finset.univ.erase k
  have hle : I ⊆ J := fun i hi => Finset.mem_erase.mpr
    ⟨fun he => hn (he ▸ hi),Finset.mem_univ _⟩
  have he : Ideal.span (t '' (J : Set (Fin n))) = IsLocalRing.maximalIdeal R := by
    rw [← ht]
    refine le_antisymm (Ideal.span_mono (Set.image_subset_range _ _)) (Ideal.span_le.mpr ?_)
    rintro _ ⟨i,rfl⟩
    by_cases hi : i = k
    · subst i
      exact Ideal.span_mono (Set.image_mono (show (I : Set (Fin n)) ⊆ J from hle)) h
    exact Ideal.subset_span ⟨i,Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩,rfl⟩
  have hfin : (IsLocalRing.maximalIdeal R).spanFinrank ≤ J.card := by
    rw [← he]
    exact (Submodule.spanFinrank_span_le_ncard_of_finite (J.finite_toSet.image t)).trans
      ((Set.ncard_image_le (f := t) J.finite_toSet).trans (by simp))
  have hdim : ringKrullDim R ≤ J.card :=
    (ringKrullDim_le_spanFinrank_maximalIdeal _).trans (by exact_mod_cast hfin)
  rw [hd] at hdim
  have hl : J.card < n := by
    simpa [J] using Finset.card_erase_lt_of_mem (Finset.mem_univ k)
  exact hl.not_ge (by exact_mod_cast hdim)

private theorem cutInfVanishing (x : X.S) (A : X.S.affineOpens) (hx : x ∈ A.1)
    (B C : Closeds X.S) :
    IdealSheafData.stalk (Scheme.IdealSheafData.vanishingIdeal (B ⊔ C)) x =
      IdealSheafData.stalk (Scheme.IdealSheafData.vanishingIdeal B) x ⊓
      IdealSheafData.stalk (Scheme.IdealSheafData.vanishingIdeal C) x := by
  rw [Scheme.IdealSheafData.vanishingIdeal_sup]
  simp_rw [IdealSheafData.stalk_eq_map_germ _ x A hx]
  exact @IsLocalization.map_inf _ _ (A.2.primeIdealOf ⟨x,hx⟩).asIdeal.primeCompl
    (X.S.presheaf.stalk x) _ (X.S.presheaf.algebra_section_stalk ⟨x,hx⟩)
    (A.2.isLocalization_stalk ⟨x,hx⟩) _ _

/-- Restriction to a stalk preserves joins of ideal sheaves, using
the affine-chart description of the ideal sheaf. -/
private theorem cutStalkISup {Y : Scheme.{u}} {I : Type*} (J : I → Y.IdealSheafData) (x : Y) :
    IdealSheafData.stalk (⨆ i, J i) x = ⨆ i, IdealSheafData.stalk (J i) x := by
  obtain ⟨U,hU,hx,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  let V : Y.affineOpens := ⟨U,hU⟩
  rw [IdealSheafData.stalk_eq_map_germ _ x V hx]
  simp only [Scheme.IdealSheafData.ideal_iSup,iSup_apply,Ideal.map_iSup]
  exact iSup_congr fun i => (IdealSheafData.stalk_eq_map_germ (J i) x V hx).symm

/-- Scheme-theoretic intersection of a specified finite set of branches. -/
def crossingIntersection (F : Finset (Prime X)) : X.S.IdealSheafData :=
  ⨆ P : F, Scheme.IdealSheafData.vanishingIdeal (Closeds.closure {P.val.val})

private theorem coordinatesOfBranch (hx : IsNormal X.S) (B : Divisor X) {x : X.S}
    (A : X.S.affineOpens) (hxV : x ∈ A.val) {n : ℕ}
    (t : Fin n → X.S.presheaf.stalk x) (hp : ∀ j, _root_.Prime (t j))
    (j : {P : Prime X // B P ≠ 0 ∧ x ∈ P.locus} → Fin n)
    (hj : ∀ P, LocalEquation P.val.divisor x (algebraMap _ X.S.functionField (t (j P))))
    (Q : {P : Prime X // B P ≠ 0 ∧ x ∈ P.locus}) :
    IdealSheafData.stalk (Scheme.IdealSheafData.vanishingIdeal (Closeds.closure {Q.val.val})) x =
      Ideal.span {t (j Q)} := by
  let P := Q.val
  let hp' := Q.property.2
  let i := j Q
  let S := X.S.presheaf.stalk x
  have hsp := specializes_iff_mem_closure.mpr hp'
  let : Algebra S (X.S.presheaf.stalk P.val) :=
    (X.S.presheaf.stalkSpecializes hsp).hom.toAlgebra
  let q : Ideal S := (IsLocalRing.maximalIdeal (X.S.presheaf.stalk P.val)).under S
  have : q.IsPrime := Ideal.comap_isPrime _ _
  have hq : IdealSheafData.stalk (Scheme.IdealSheafData.vanishingIdeal (Closeds.closure {P.val})) x = q :=
    closureIdealInStalk A hxV hsp
  have hq1 : q.height = 1 := heightOneIdeal P hsp
  refine hq.trans (Ideal.eq_span_singleton_of_height_eq_one hq1 ?_ (hp i))
  have := primeStalkDVR hx P
  let z := X.S.presheaf.stalkSpecializes hsp (t i)
  have hz : z ≠ 0 := by
    intro hz
    have he := compatibleGerm P hsp (t i)
    rw [show X.S.presheaf.stalkSpecializes hsp (t i) = 0 from hz,map_zero] at he
    exact (hp i).ne_zero ((map_eq_zero_iff _ (IsFractionRing.injective _ _)).mp he.symm)
  apply (Scheme.mem_maximalIdeal_iff_one_le_ord hz).mpr
  unfold z
  rw [compatibleGerm P hsp]
  obtain ⟨U,hu,_,he⟩ := hj Q
  have ho := he P (hsp.mem_open U.isOpen hu)
  change P.divisor P = (ord P (algebraMap S X.S.functionField (t i)) : ℝ) at ho
  simp [Prime.divisor] at ho
  exact_mod_cast ho.le

/-- A set of SNC branches meeting at a point cuts out the span of the
corresponding regular parameters. The same list gives the local union
equation by taking its product. -/
theorem crossingFrame (hx : IsNormal X.S) {B : Divisor X} {x : X.S} (h : SNCAt B x)
    (F : Finset (Prime X)) (hF : ∀ P ∈ F, B P ≠ 0 ∧ x ∈ P.locus) :
    ∃ (fs : List (X.S.presheaf.stalk x)),
      (∀ f ∈ fs, _root_.Prime f) ∧
      IdealSheafData.stalk (crossingIntersection F) x = Ideal.ofList fs ∧
      IsRegularLocalRing ((X.S.presheaf.stalk x) ⧸ Ideal.ofList fs) ∧
      ringKrullDim ((X.S.presheaf.stalk x) ⧸ Ideal.ofList fs) + fs.length =
        ringKrullDim (X.S.presheaf.stalk x) ∧
      IdealSheafData.stalk (Scheme.IdealSheafData.vanishingIdeal
        (F.sup fun P => Closeds.closure {P.val})) x = Ideal.span {fs.prod} := by
  obtain ⟨hr,n,t,hd,ht,j,hj,hLocal⟩ := h
  letI := hr
  obtain ⟨V,hV,hxV,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  let A : X.S.affineOpens := ⟨V,hV⟩
  let idx (P : F) : Fin n := j ⟨P.val,hF P.val P.property⟩
  let J := Finset.univ.image idx
  let fs := J.toList.map t
  have hPrime (i : Fin n) : _root_.Prime (t i) := cutCoordinatePrime t hd ht i
  have hi (P : F) : IdealSheafData.stalk
      (Scheme.IdealSheafData.vanishingIdeal (Closeds.closure {P.val.val})) x =
      Ideal.span {t (idx P)} :=
    coordinatesOfBranch hx B A hxV t hPrime j hLocal ⟨P.val,hF P.val P.property⟩
  have hJ : Ideal.ofList fs = Ideal.span (t '' (J : Set (Fin n))) := by
    rw [Ideal.ofList]
    congr 1
    ext a
    simp [fs]
  have hlen : fs.length = J.card := by simp [fs]
  have hReg := cutCoordinatesRegular t hd ht J
  rw [← hJ,← hlen] at hReg
  refine ⟨fs,?_,?_,hReg.1,hReg.2,?_⟩
  · intro f hf
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hf
    exact hPrime i
  · rw [crossingIntersection,cutStalkISup,hJ]
    simp_rw [hi]
    refine le_antisymm (iSup_le fun P => Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)) (Ideal.span_le.mpr ?_)
    · exact Ideal.subset_span ⟨idx P,Finset.mem_image.mpr ⟨P,Finset.mem_univ _,rfl⟩,rfl⟩
    · rintro f ⟨i,hi',rfl⟩
      obtain ⟨P,_,rfl⟩ := Finset.mem_image.mp hi'
      exact le_iSup (fun P : F => Ideal.span {t (idx P)}) P (Ideal.subset_span (Set.mem_singleton _))
  · rw [show fs.prod = ∏ i ∈ J, t i from Finset.prod_map_toList J t]
    have hUnion (T : Finset F) :
        IdealSheafData.stalk (Scheme.IdealSheafData.vanishingIdeal
          (T.sup fun P => Closeds.closure {P.val.val})) x =
            Ideal.span {∏ i ∈ T.image idx, t i} := by
      induction T using Finset.induction_on with
      | empty =>
        rw [IdealSheafData.stalk_eq_map_germ _ x A hxV]
        simp [Ideal.map_top]
      | @insert P T hT ih =>
        rw [Finset.sup_insert,cutInfVanishing x A hxV,hi P,ih,Finset.image_insert]
        have hn : idx P ∉ T.image idx := by
          intro hmem
          obtain ⟨Q,hQ,hEq⟩ := Finset.mem_image.mp hmem
          have e := congrArg Subtype.val (hj hEq)
          exact hT ((show Q = P from Subtype.ext e) ▸ hQ)
        rw [Finset.prod_insert hn,inf_comm]
        refine principalInfOfPrime (t (idx P)) _ (hPrime _) ?_
        intro hp
        have hfactors (I : Finset (Fin n)) (hI : I ⊆ T.image idx)
            (hdiv : t (idx P) ∣ ∏ i ∈ I, t i) : False := by
          induction I using Finset.induction_on with
          | empty => exact (hPrime _).not_unit (isUnit_of_dvd_one (by simpa using hdiv))
          | @insert i I hi' ih =>
            rw [Finset.prod_insert hi'] at hdiv
            rcases (hPrime _).dvd_or_dvd hdiv with hdv|hdv
            · have he := (hPrime _).associated_of_dvd (hPrime i) hdv
              have hm : t (idx P) ∈ Ideal.span (t '' (T.image idx : Set (Fin n))) := by
                obtain ⟨s,he⟩ := he.symm.dvd
                rw [he]
                exact Ideal.mul_mem_right _ _ (Ideal.subset_span
                  ⟨i,hI (Finset.mem_insert_self _ _),rfl⟩)
              exact hn (cutOmittedCoordinate t hd ht _ _ hm)
            · exact ih ((Finset.subset_insert _ _).trans hI) hdv
        exact hfactors _ (Finset.Subset.refl _) hp
    have hAll : (Finset.univ : Finset F).sup (fun P => Closeds.closure {P.val.val}) =
        F.sup (fun P => Closeds.closure {P.val}) := by
      apply le_antisymm
      · exact Finset.sup_le fun P _ => Finset.le_sup (f := fun R : Prime X => Closeds.closure {R.val}) P.property
      · exact Finset.sup_le fun P hP => Finset.le_sup (f := fun R : F => Closeds.closure {R.val.val}) (Finset.mem_univ (⟨P,hP⟩ : F))
    simpa only [hAll,J] using hUnion Finset.univ

end BCHM.Session4
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical

namespace BCHM.Session4

variable {k : Type u} [Field k] {X : Variety k}

open Stacks.Divisors

theorem cutIsRegularStalkGenerator {X : Scheme.{u}}
    (I : X.IdealSheafData) (hI : IsEffectiveCartierDivisor I) (x : X) :
    ∃ a : X.presheaf.stalk x, IsRegular a ∧ IdealSheafData.stalk I x = Ideal.span {a} := by
  by_cases hx : x ∈ I.support
  · obtain ⟨U, hU, hxU, f, hf, e, he⟩ :=
      (isEffectiveCartierDivisor_iff_affineLocal I).mp hI x hx
    let p := hU.primeIdealOf ⟨x, hxU⟩
    let : Algebra Γ(X, U) (X.presheaf.stalk x) :=
      X.presheaf.algebra_section_stalk ⟨x, hxU⟩
    have : IsLocalization.AtPrime (X.presheaf.stalk x) p.asIdeal :=
      hU.isLocalization_stalk ⟨x, hxU⟩
    refine ⟨(X.presheaf.germ U x hxU).hom f, ?_, ?_⟩
    · exact isRegular_iff_mem_nonZeroDivisors.mpr <| IsLocalization.map_nonZeroDivisors_le
        p.asIdeal.primeCompl (X.presheaf.stalk x) ⟨f, hf.mem_nonZeroDivisors, rfl⟩
    · rw [IdealSheafData.stalk_eq_map_germ I x ⟨U, hU⟩ hxU,
        ideal_eq_quotient_of_chart I U hU (Ideal.span {f}) e he, Ideal.map_span]
      simp only [Set.image_singleton]
  · exact ⟨1, isRegular_one,
      ((AlgebraicGeometry.IdealSheafData.stalk_eq_top_iff_not_mem_support I x).mpr hx).trans
        Ideal.span_singleton_one.symm⟩

/-- The support of the subscheme cut out by a finite set of branches
is their common intersection. -/
theorem memCrossingIntersectionSupport {F : Finset (Prime X)} {x : X.S} :
    x ∈ (crossingIntersection F).support ↔ ∀ P ∈ F, x ∈ P.locus := by
  change x ∈ ((crossingIntersection F).support : Set X.S) ↔ _
  rw [crossingIntersection,Scheme.IdealSheafData.support_iSup,Closeds.coe_iInf]
  simp only [Scheme.IdealSheafData.coe_support_vanishingIdeal,Set.mem_iInter]
  exact ⟨fun h P hP => h ⟨P,hP⟩,fun h P => h P.val P.property⟩

/-- All scheme-theoretic intersections of branches of an SNC divisor
are smooth over the perfect ground field. -/
theorem crossingIntersectionSmooth [PerfectField k] (hx : IsNormal X.S) (B : Divisor X)
    (h : ∀ x, SNCAt B x) (F : Finset (Prime X)) (hF : F ⊆ B.support) :
    Smooth ((crossingIntersection F).subschemeι ≫ X.toSpec) := by
  let I := crossingIntersection F
  let r := I.subschemeι ≫ X.toSpec
  have := X.locallyFiniteType
  haveI : LocallyOfFiniteType r := by dsimp [r]; infer_instance
  apply InfinitesimalLifting.smooth_of_forall_smoothAt
  intro y
  let x := I.subschemeι y
  have hX : x ∈ I.support := by
    have hX : x ∈ Set.range I.subschemeι := Set.mem_range_self y
    rwa [Scheme.IdealSheafData.range_subschemeι] at hX
  obtain ⟨fs,_,he,hreg,_,_⟩ := crossingFrame hx (h x) F (fun P hP =>
    ⟨Finsupp.mem_support_iff.mp (hF hP),(memCrossingIntersectionSupport.mp hX) P hP⟩)
  letI := hreg
  have hr : IsRegularLocalRing (I.subscheme.presheaf.stalk y) :=
    IsRegularLocalRing.of_ringEquiv (subschemeQuotientStalk I y (Ideal.ofList fs) he)
  refine (smoothAt_iff_isRegularLocalRing_stalk r y ?_).mpr hr
  letI : Algebra k (I.subscheme.residueField y) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ r.appTop ≫ I.subscheme.Γevaluation y).hom.toAlgebra
  exact Algebra.isTranscendentalSeparable_of_perfectField _ _

/-- A Cartier cut of each scheme-theoretic intersection, smooth after
restriction, supplies a transverse regular equation in its local ring. -/
theorem quotientOfSmoothIntersectionCut {I J : X.S.IdealSheafData}
    (hCart : Stacks.Divisors.IsEffectiveCartierDivisor (J.comap I.subschemeι))
    (hSmooth : Smooth (((J.comap I.subschemeι).subschemeι ≫ I.subschemeι) ≫ X.toSpec))
    (y : I.subscheme) (Q : Ideal (X.S.presheaf.stalk (I.subschemeι y)))
    (hQ : IdealSheafData.stalk I (I.subschemeι y) = Q)
    {f : X.S.presheaf.stalk (I.subschemeι y)}
    (hf : IdealSheafData.stalk J (I.subschemeι y) = Ideal.span {f})
    (hy : I.subschemeι y ∈ J.support) :
    Ideal.Quotient.mk Q f ≠ 0 ∧ ¬ IsUnit (Ideal.Quotient.mk Q f) ∧
      IsRegularLocalRing (((X.S.presheaf.stalk (I.subschemeι y)) ⧸ Q) ⧸
        Ideal.span {Ideal.Quotient.mk Q f}) := by
  let φ := I.subschemeι
  let S := J.comap φ
  let e := subschemeQuotientStalk I y Q hQ
  have he : e (Ideal.Quotient.mk Q f) = φ.stalkMap y f := by
    unfold e subschemeQuotientStalk
    rfl
  let t := φ.stalkMap y f
  have hS : IdealSheafData.stalk S y = Ideal.span {t} := by
    rw [AlgebraicGeometry.stalk_comap,hf,Ideal.map_span,Set.image_singleton]
  have hys : y ∈ S.support := by
    rw [Scheme.IdealSheafData.support_comap]
    exact hy
  have hnot : ¬ IsUnit t := by
    intro ht
    have htop : IdealSheafData.stalk S y = ⊤ :=
      hS.trans (Ideal.span_singleton_eq_top.mpr ht)
    exact (IdealSheafData.stalk_eq_top_iff_not_mem_support S y).mp htop hys
  obtain ⟨a,ha,haSpan⟩ :=
    cutIsRegularStalkGenerator S hCart y
  have hne : t ≠ 0 := by
    intro hzero
    have hbot : Ideal.span {a} = ⊥ := by rw [← haSpan,hS,hzero,Ideal.span_singleton_zero]
    have haz : a = 0 := by
      have hmem : a ∈ Ideal.span ({a} : Set (I.subscheme.presheaf.stalk y)) :=
        Ideal.subset_span (Set.mem_singleton _)
      rw [hbot,Ideal.mem_bot] at hmem
      exact hmem
    exact (show a ≠ 0 from ha.ne_zero) haz
  change e (Ideal.Quotient.mk Q f) = t at he
  refine ⟨fun hz => hne (by rw [← he,hz,map_zero]),fun hu => hnot (by rw [← he]; exact hu.map e),?_⟩
  have hyRange : y ∈ Set.range S.subschemeι := by rwa [Scheme.IdealSheafData.range_subschemeι]
  obtain ⟨z,hz⟩ := hyRange
  subst y
  letI : Smooth ((S.subschemeι ≫ φ) ≫ X.toSpec) := hSmooth
  have := isRegularLocalRing_stalk_of_smooth_over_field ((S.subschemeι ≫ φ) ≫ X.toSpec) z
  let e' := subschemeQuotientStalk S z (Ideal.span {t}) hS
  let e'' := Ideal.quotientEquiv (Ideal.span {Ideal.Quotient.mk Q f}) (Ideal.span {t}) e
    (by rw [Ideal.map_span,Set.image_singleton]; exact congrArg (fun u => Ideal.span {u}) he.symm)
  exact IsRegularLocalRing.of_ringEquiv (e''.trans e').symm

private theorem stalkVanishingSup (Z H : Closeds X.S) (x : X.S) (V : X.S.affineOpens)
    (hxV : x ∈ V.val) :
    IdealSheafData.stalk (Scheme.IdealSheafData.vanishingIdeal (Z ⊔ H)) x =
      IdealSheafData.stalk (Scheme.IdealSheafData.vanishingIdeal Z) x ⊓
      IdealSheafData.stalk (Scheme.IdealSheafData.vanishingIdeal H) x := by
  rw [Scheme.IdealSheafData.vanishingIdeal_sup]
  simp_rw [IdealSheafData.stalk_eq_map_germ _ x V hxV]
  exact @IsLocalization.map_inf _ _ (V.2.primeIdealOf ⟨x,hxV⟩).asIdeal.primeCompl
    (X.S.presheaf.stalk x) _ (X.S.presheaf.algebra_section_stalk ⟨x,hxV⟩)
    (V.2.isLocalization_stalk ⟨x,hxV⟩) _ _

private theorem finitePrimeUnion (F : Finset (Prime X)) :
    ((F.sup (fun P => Closeds.closure {P.val}) : Closeds X.S) : Set X.S) = ⋃ P ∈ F, P.locus := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert P F hP ih =>
    rw [Finset.sup_insert,Closeds.coe_sup,ih]
    simp [Prime.locus]

/-- Adding a smooth Cartier cut that remains smooth and Cartier on
each intersection of the old branches preserves strict crossings. -/
theorem strictSupportOfBertiniCut (hx : IsNormal X.S) (B : Divisor X) (h : ∀ x, SNCAt B x)
    (J : X.S.IdealSheafData) (hJ : Stacks.Divisors.IsEffectiveCartierDivisor J)
    (hs : Smooth (J.subschemeι ≫ X.toSpec))
    (hCut : ∀ F : Finset (Prime X), F ⊆ B.support →
      let I := crossingIntersection F
      Stacks.Divisors.IsEffectiveCartierDivisor (J.comap I.subschemeι) ∧
      Smooth (((J.comap I.subschemeι).subschemeι ≫ I.subschemeι) ≫ X.toSpec)) :
    ∀ x, StrictAt X.S ((⟨support B,supportClosed B⟩ : Closeds X.S) ⊔ J.support) x := by
  intro x
  let Z : Closeds X.S := ⟨support B,supportClosed B⟩
  by_cases hj : x ∈ J.support
  · let F := B.support.filter (fun P => x ∈ P.locus)
    have hF : F ⊆ B.support := Finset.filter_subset _ _
    have hf (P : Prime X) (hP : P ∈ F) : B P ≠ 0 ∧ x ∈ P.locus := by
      exact ⟨Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hP).1,(Finset.mem_filter.mp hP).2⟩
    let I := crossingIntersection F
    have hxI : x ∈ I.support := memCrossingIntersectionSupport.mpr (fun P hP => (hf P hP).2)
    have hxRan : x ∈ Set.range I.subschemeι := by rwa [Scheme.IdealSheafData.range_subschemeι]
    obtain ⟨y,hy⟩ := hxRan
    have hFdef : F = B.support.filter (fun P => x ∈ P.locus) := rfl
    clear_value F
    subst x
    obtain ⟨fs,hfs,hStalk,hreg,hDim,hProd⟩ := crossingFrame hx (h _) F hf
    let z := I.subschemeι y
    obtain ⟨f,hfr,hJf⟩ :=
      cutIsRegularStalkGenerator J hJ z
    obtain ⟨hCart,hSmooth⟩ := hCut F hF
    obtain ⟨hne,hnu,hNew⟩ := quotientOfSmoothIntersectionCut hCart hSmooth y _ hStalk hJf hj
    obtain ⟨V,hV,hzV,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top z)
    let A : X.S.affineOpens := ⟨V,hV⟩
    let G := B.support.filter (fun P => z ∉ P.locus)
    let Z₁ := F.sup fun P => Closeds.closure {P.val}
    let Z₂ := G.sup fun P => Closeds.closure {P.val}
    have hZ : Z = Z₁ ⊔ Z₂ := by
      apply Closeds.ext
      change support B = ((Z₁ ⊔ Z₂ : Closeds X.S) : Set X.S)
      rw [Closeds.coe_sup,finitePrimeUnion F,finitePrimeUnion G]
      ext v
      constructor
      · rintro hv
        obtain ⟨P,hP,hvP⟩ := Set.mem_iUnion₂.mp hv
        by_cases hz : z ∈ P.locus
        · exact Or.inl (Set.mem_iUnion₂.mpr ⟨P,by rw [hFdef]; exact Finset.mem_filter.mpr ⟨hP,hz⟩,hvP⟩)
        · exact Or.inr (Set.mem_iUnion₂.mpr ⟨P,Finset.mem_filter.mpr ⟨hP,hz⟩,hvP⟩)
      · rintro (hv|hv)
        · obtain ⟨P,hP,hvP⟩ := Set.mem_iUnion₂.mp hv
          exact Set.mem_iUnion₂.mpr ⟨P,hF hP,hvP⟩
        · obtain ⟨P,hP,hvP⟩ := Set.mem_iUnion₂.mp hv
          exact Set.mem_iUnion₂.mpr ⟨P,Finset.filter_subset _ _ hP,hvP⟩
    have hz₂ : z ∉ Z₂ := by
      change z ∉ (Z₂ : Set X.S)
      rw [finitePrimeUnion G]
      rintro hz
      obtain ⟨P,hP,hzP⟩ := Set.mem_iUnion₂.mp hz
      exact (Finset.mem_filter.mp hP).2 hzP
    have hUnit : IdealSheafData.stalk (Scheme.IdealSheafData.vanishingIdeal Z₂) z = ⊤ := by
      apply (IdealSheafData.stalk_eq_top_iff_not_mem_support _ _).mpr
      change z ∉ ((Scheme.IdealSheafData.vanishingIdeal Z₂).support : Set X.S)
      rwa [Scheme.IdealSheafData.coe_support_vanishingIdeal]
    have hZ' : IdealSheafData.stalk (Scheme.IdealSheafData.vanishingIdeal Z) z = Ideal.span {fs.prod} := by
      rw [hZ,stalkVanishingSup Z₁ Z₂ z A hzV,hUnit,inf_top_eq]
      exact hProd
    have hJS : J = Scheme.IdealSheafData.vanishingIdeal J.support := by
      letI := hs
      letI : IsReduced J.subscheme := by
        apply +allowSynthFailures isReduced_of_isReduced_stalk
        intro x
        have := isRegularLocalRing_stalk_of_smooth_over_field (J.subschemeι ≫ X.toSpec) x
        have := IsRegularLocalRing.isDomain (J.subscheme.presheaf.stalk x)
        infer_instance
      exact Scheme.IdealSheafData.eq_vanishingIdeal_of_isReduced_subscheme J J.support rfl
    have hJIntrinsic (v : X.S) (hv : v ∈ Set.range J.subschemeι) :
        IsRegularLocalRing ((X.S.presheaf.stalk v) ⧸ IdealSheafData.stalk J v) := by
      letI := hs
      obtain ⟨w,rfl⟩ := hv
      let e := subschemeQuotientStalk J w _ rfl
      have := isRegularLocalRing_stalk_of_smooth_over_field (J.subschemeι ≫ X.toSpec) w
      exact IsRegularLocalRing.of_ringEquiv e.symm
    have hJReg : IsRegularLocalRing ((X.S.presheaf.stalk z) ⧸ Ideal.span {f}) := by
      rw [← hJf]
      apply hJIntrinsic
      rwa [Scheme.IdealSheafData.range_subschemeι]
    have hf' : _root_.Prime f :=
      IsRegularLocalRing.prime_of_isRegularLocalRing_quotient_span_singleton hfr.ne_zero hJReg
    exact strictUnionOfTransverseCut Z J.support A hzV (h z).1 fs hfs hreg hDim
      hZ' f hf' (hJS ▸ hJf) hne hnu hNew
  · obtain ⟨hreg,A,hA,n,t,R,hd,hgen,hZ⟩ := Directed.strict_of_snc hx B x (h x)
    refine ⟨hreg,A,hA,n,t,R,hd,hgen,?_⟩
    have hUnit : IdealSheafData.stalk (Scheme.IdealSheafData.vanishingIdeal J.support) x = ⊤ := by
      apply (IdealSheafData.stalk_eq_top_iff_not_mem_support _ _).mpr
      change x ∉ ((Scheme.IdealSheafData.vanishingIdeal J.support).support : Set X.S)
      rwa [Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rw [← IdealSheafData.stalk_eq_map_germ _ x A hA,stalkVanishingSup Z J.support x A hA,
      hUnit,inf_top_eq,IdealSheafData.stalk_eq_map_germ _ x A hA]
    exact hZ

end BCHM.Session4
end
