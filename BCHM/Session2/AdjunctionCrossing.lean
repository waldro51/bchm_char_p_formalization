module
public import BCHM.Session2.AdjunctionSmooth
public import BCHM.Session2.AdjunctionRelation
import StacksFrontier.AlgebraicGeometry.Scheme.Points.StalkSpecialization
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierStalk.VanishingIdealStalk
import StacksFrontier.RingTheory.RegularLocalRing.RegularParameterFactorization
import StacksFrontier.RingTheory.RegularLocalRing.Basic
import StacksFrontier.AlgebraicGeometry.F6Rank89.IdealSheafStalk
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierWeilDivisor
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! Local crossing charts restrict by dropping the parameter of the chosen
component. Each remaining parameter cuts exactly one prime in the quotient
at a point where this prime is present. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.Adjunction
open Comparison
variable {k : Type u} [Field k] {X Y W : Variety k} {P : Prime X}

theorem samePrime {P Q : Prime X} (h : Q.val ∈ P.locus) : P = Q := by
  have hle := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr h)
  by_contra hn
  have hlt := lt_of_le_not_ge hle (fun hge => hn (Subtype.ext
    ((Scheme.le_iff_specializes.mp hle).antisymm (Scheme.le_iff_specializes.mp hge)).eq))
  have := Order.coheight_add_one_le hlt
  rw [P.property,Q.property] at this
  norm_num at this

private theorem parameterEquation (hx : IsNormal X.S) {x : X.S}
    (Q : Prime X) (hq : Q.val ⤳ x) (t : X.S.presheaf.stalk x)
    (ht : _root_.Prime t) (hn : ¬ IsUnit (X.S.presheaf.stalkSpecializes hq t)) :
    LocalEquation Q.divisor x (Graphs.germ X x t) := by
  obtain ⟨U,hU,hxU,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  let I := Dilution.branchIdeal Q
  let V : X.S.affineOpens := ⟨U,hU⟩
  have hi : IdealSheafData.stalk I x = Ideal.span {t} := by
    rw [show I = Dilution.branchIdeal Q from rfl,Dilution.branchIdeal,
      Session3.closureIdealInStalk V hxU hq]
    let R := X.S.presheaf.stalk x
    let := (X.S.presheaf.stalkSpecializes hq).hom.toAlgebra
    let J := (maximalIdeal (X.S.presheaf.stalk Q.val)).under R
    have : J.IsPrime := Ideal.comap_isPrime _ _
    have he : J.height = 1 := Session3.heightOneIdeal Q hq
    exact Ideal.eq_span_singleton_of_height_eq_one he hn ht
  have h0 : Graphs.germ X x t ≠ 0 := Scheme.algebraMap_functionField_ne_zero ht.ne_zero
  refine equation_of_generization _ _ h0 fun R hR => ?_
  have hs : (IdealSheafData.stalk I x).map (X.S.presheaf.stalkSpecializes hR).hom =
      IdealSheafData.stalk I R.val := by
    rw [IdealSheafData.stalk_eq_map_germ _ _ V hxU,Ideal.map_map,
      IdealSheafData.stalk_eq_map_germ _ _ V (hR.mem_open U.isOpen hxU)]
    exact congrArg (fun f : Γ(X.S,U) →+* X.S.presheaf.stalk R.val => (I.ideal V).map f)
      (congrArg CommRingCat.Hom.hom (TopCat.Presheaf.germ_stalkSpecializes X.S.presheaf hxU hR))
  rw [hi,Ideal.map_span,Set.image_singleton] at hs
  rw [ord,Graphs.germ,← Session3.compatibleGerm R hR t]
  by_cases he : Q = R
  · subst R
    have := primeDVR hx Q
    have hr : Irreducible (X.S.presheaf.stalkSpecializes hR t) :=
      (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr
        ((Stacks.Divisors.stalk_vanishingIdeal_closure_singleton Q.val).symm.trans hs.symm)
    simp [Scheme.ord_algebraMap_irreducible hr,Prime.divisor]
  · have htop : IdealSheafData.stalk I R.val = ⊤ := by
      apply (IdealSheafData.stalk_eq_top_iff_notMem_support _ _).mpr
      change R.val ∉ (I.support : Set X.S)
      rw [show I = Dilution.branchIdeal Q from rfl,Dilution.branchIdeal,
        Scheme.IdealSheafData.coe_support_vanishingIdeal]
      exact fun h => he (samePrime h)
    have hu : IsUnit (X.S.presheaf.stalkSpecializes hR t) :=
      Ideal.span_singleton_eq_top.mp (hs.trans htop)
    simp [Prime.divisor,he,Scheme.ord_algebraMap_eq_zero_of_isUnit hu]

private theorem dropParam {A C : Type u} [CommRing A] [CommRing C]
    [IsRegularLocalRing A] [IsLocalRing C] (φ : A →+* C) (hφ : Function.Surjective φ)
    {n : ℕ} (t : Fin (n+1) → A) (hd : ringKrullDim A = (n+1 : ℕ))
    (ht : Ideal.span (Set.range t) = maximalIdeal A) (hk : RingHom.ker φ = Ideal.span {t 0}) :
    IsRegularLocalRing C ∧ ringKrullDim C = n ∧
    Ideal.span (Set.range (fun i : Fin n => φ (t i.succ))) = maximalIdeal C := by
  let xs := List.ofFn t
  have hgen : Ideal.ofList xs = maximalIdeal A := by
    unfold Ideal.ofList
    rw [← ht]
    congr 1
    ext z
    simp [xs,List.mem_ofFn,-List.ofFn_succ]
  have hlen : xs.length = (maximalIdeal A).spanFinrank := by
    rw [List.length_ofFn]
    exact_mod_cast hd.symm.trans (IsRegularLocalRing.spanFinrank_maximalIdeal (R := A)).symm
  have hq := ((IsRegularLocalRing.isRegular_and_isRegularLocalRing_quotient_and_isMaximalCohenMacaulay
    A).1 xs hgen hlen).2 1 (by simp [xs])
  have he : Ideal.ofList (xs.take 1) = Ideal.span {t 0} := by
    simp [xs,List.ofFn_succ,Ideal.ofList]
  rw [he,← hk,hd] at hq
  let e := RingHom.quotientKerEquivOfSurjective (f := φ) hφ
  have := hq.1
  have hreg := IsRegularLocalRing.of_ringEquiv e
  refine ⟨hreg,?_,?_⟩
  · have h := hq.2
    rw [ringKrullDim_eq_of_ringEquiv e] at h
    let m := (maximalIdeal C).spanFinrank
    have hm : (m : WithBot ℕ∞) = ringKrullDim C := IsRegularLocalRing.spanFinrank_maximalIdeal (R := C)
    rw [← hm] at h ⊢
    exact_mod_cast Nat.succ.inj (show m+1 = n+1 by exact_mod_cast h)
  · rw [← map_maximalIdeal_of_surjective φ hφ,← ht,Ideal.map_span]
    refine le_antisymm (Ideal.span_mono ?_) (Ideal.span_le.mpr ?_)
    · rintro _ ⟨i,rfl⟩
      exact ⟨_,Set.mem_range_self i.succ,rfl⟩
    · rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
      cases i using Fin.cases with
      | zero =>
        rw [show φ (t 0) = 0 from RingHom.mem_ker.mp (by rw [hk]; exact Ideal.mem_span_singleton_self _)]
        exact (Ideal.span _).zero_mem
      | succ i => exact Ideal.subset_span (Set.mem_range_self i)

private theorem primeParameter {A : Type*} [CommRing A] [IsRegularLocalRing A]
    {d : ℕ} (hd : ringKrullDim A = d) (u : Fin d → A)
    (hu : Ideal.span (Set.range u) = maximalIdeal A) (i : Fin d) : _root_.Prime (u i) := by
  let xs := List.ofFn u
  have hgen : Ideal.ofList xs = maximalIdeal A := by
    unfold Ideal.ofList
    rw [← hu]
    congr 1
    ext z
    simp [xs,List.mem_ofFn,-List.ofFn_succ]
  have hlen : xs.length = (maximalIdeal A).spanFinrank := by
    rw [List.length_ofFn]
    exact_mod_cast hd.symm.trans (IsRegularLocalRing.spanFinrank_maximalIdeal (R := A)).symm
  exact IsRegularLocalRing.prime_of_mem_of_ofList_eq_maximalIdeal hgen hlen
    (List.mem_ofFn.mpr ⟨i,rfl⟩)


abbrev Nearby (B : Divisor X) (x : X.S) :=
  {R : Prime X // B R ≠ 0 ∧ x ∈ R.locus}

theorem oneNearby {B : Divisor X} {x : X.S} (hc : Order.coheight x = 2) (hB : B P = 0)
    (hp : x ∈ P.locus) (hs : SNCAt (P.divisor+B) x) :
    Subsingleton (Nearby B x) := by
  obtain ⟨_,n,t,hd,_,j,hj,_⟩ := hs
  rw [ringKrullDim_stalk_eq_coheight,hc] at hd
  obtain rfl : 2 = n := by exact_mod_cast hd
  let a : Nearby (P.divisor+B) x := ⟨P,by simp [Prime.divisor,hB],hp⟩
  let q (R : Nearby B x) : Nearby (P.divisor+B) x := ⟨R.val,by
    have hpR : P ≠ R.val := fun h => R.property.1 (h ▸ hB)
    simpa [Prime.divisor,hpR] using R.property.1,R.property.2⟩
  have hne (R) : j a ≠ j (q R) := fun h => R.property.1
    ((show P = R.val from congrArg Subtype.val (hj h)) ▸ hB)
  refine ⟨fun R T => Subtype.ext (show R.val = T.val from congrArg (fun z : Nearby (P.divisor+B) x => z.val)
    (hj (show j (q R) = j (q T) from ?_)))⟩
  have := hne R
  have := hne T
  omega

private theorem cutParameter {f : Y.S ⟶ X.S} (hy : IsNormal Y.S)
    (y : Y.S) (R : Prime X) (hR : f y ∈ R.locus)
    (t : X.S.presheaf.stalk (f y))
    (he : LocalEquation R.divisor (f y) (Graphs.germ X (f y) t))
    [IsRegularLocalRing (X.S.presheaf.stalk (f y) ⧸ Ideal.span {t})]
    (ht : _root_.Prime (f.stalkMap y t)) (Q : Prime Y) (hQ : Q.val ⤳ y) (hm : f Q.val ∈ R.locus) :
    LocalEquation Q.divisor y (Graphs.germ Y y (f.stalkMap y t)) := by
  have hr := Dilution.branchStalk R (specializes_iff_mem_closure.mpr hR) t he
  have hle : Closeds.closure {f Q.val} ≤ Closeds.closure {R.val} :=
    closure_minimal (Set.singleton_subset_iff.mpr hm) isClosed_closure
  have hn := IdealSheafData.stalk_mono (Scheme.IdealSheafData.vanishingIdeal_antimono hle)
    (f y) (show t ∈ IdealSheafData.stalk (Dilution.branchIdeal R) (f y)
      from hr.symm ▸ Ideal.mem_span_singleton_self _)
  obtain ⟨U,hu,hU,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (f y))
  rw [Session3.closureIdealInStalk ⟨U,hu⟩ hU (hQ.map f.continuous)] at hn
  refine parameterEquation hy Q hQ _ ht ?_
  rw [← f.stalkSpecializes_stalkMap_apply]
  exact fun h => hn ((isUnit_map_iff (f.stalkMap Q.val).hom _).mp h)

theorem crossingChart (a : Modification W Y) (ha : AlgebraicGeometry.IsFinite a.f)
    (i : Y.S ⟶ X.S) (hi : IsClosedImmersion i) (him : Set.range i = P.locus)
    (ν : Normalization P W) (hν : ν.ι = a.f ≫ i)
    (y : W.S) {B : Divisor X} (hB : B P = 0) (hs : SNCAt (P.divisor+B) (ν.ι y)) :
    let S := W.S.presheaf.stalk y
    IsRegularLocalRing S ∧
    ∃ (d : ℕ) (s : Fin d → S) (j : Nearby B (ν.ι y) ↪ Fin d),
      ringKrullDim S = d ∧ Ideal.span (Set.range s) = maximalIdeal S ∧
      ∀ R, ∃ u : X.F, LocalEquation R.val.divisor (ν.ι y) u ∧
        RestrictsFunction ν.ι u (Graphs.germ W y (s (j R))) ∧
        ∀ Q : Prime W, Q.val ⤳ y → ν.ι Q.val ∈ R.val.locus →
          LocalEquation Q.divisor y (Graphs.germ W y (s (j R))) := by
  have hp : ν.ι y ∈ P.locus :=
    specializes_iff_mem_closure.mp (ν.generic ▸ (genericPoint_specializes y).map ν.ι.continuous)
  obtain ⟨hr,m,u,hd,hu,k',hk,he⟩ := hs
  let p' : Nearby (P.divisor+B) (ν.ι y) := ⟨P,by simp [Prime.divisor,hB],hp⟩
  let q (R : Nearby B (ν.ι y)) : Nearby (P.divisor+B) (ν.ι y) := ⟨R.val,by
    have hpR : P ≠ R.val := fun h => R.property.1 (h ▸ hB)
    simpa [Prime.divisor,hpR] using R.property.1,R.property.2⟩
  cases m with
  | zero => exact Fin.elim0 (k' p')
  | succ n =>
    let e := Equiv.swap 0 (k' p')
    let t := u ∘ e
    have he0 : e 0 = k' p' := Equiv.swap_apply_left _ _
    have ht : Ideal.span (Set.range t) = maximalIdeal _ := by
      rw [show Set.range t = Set.range u from e.surjective.range_comp u,hu]
    have heP : LocalEquation P.divisor (ν.ι y) (Graphs.germ X (ν.ι y) (t 0)) := by
      simpa only [t,Function.comp_apply,he0] using he p'
    have ht0 := regularParam hd t ht 0
    have hi0 := Dilution.branchStalk P (specializes_iff_mem_closure.mpr hp) _ heP
    have hc : Function.Surjective (ν.ι.stalkMap y) ∧
        RingHom.ker (ν.ι.stalkMap y).hom =
          IdealSheafData.stalk (Dilution.branchIdeal P) (ν.ι y) := by
      have hq : IsRegularLocalRing (X.S.presheaf.stalk (ν.ι y)
          ⧸ IdealSheafData.stalk (Dilution.branchIdeal P) (ν.ι y)) := by rw [hi0]; exact ht0
      rw [hν] at hq ⊢
      exact normalizationQuotient a ha i hi him y hq
    obtain ⟨hr',hd',ht'⟩ := dropParam _ hc.1 t hd ht (hc.2.trans hi0)
    let s := fun o : Fin n => ν.ι.stalkMap y (t o.succ)
    have hj (R : Nearby B (ν.ι y)) : ∃ o : Fin n, e o.succ = k' (q R) := by
      obtain ⟨b,hb⟩ := e.surjective (k' (q R))
      have hn : b ≠ 0 := by
        rintro rfl
        exact R.property.1 ((show P = R.val from congrArg Subtype.val
          (hk (he0.symm.trans hb))) ▸ hB)
      obtain ⟨o,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hn
      exact ⟨o,hb⟩
    choose j hj using hj
    have hinj : Function.Injective j := by
      intro R T h
      exact Subtype.ext (show R.val = T.val from congrArg (fun z : Nearby (P.divisor+B) (ν.ι y) => z.val)
        (hk ((hj R).symm.trans (by rw [h,hj]))))
    refine ⟨hr',n,s,⟨j,hinj⟩,hd',ht',fun R => ?_⟩
    have hR : LocalEquation R.val.divisor (ν.ι y)
        (Graphs.germ X (ν.ι y) (t (j R).succ)) := by
      simp only [t,Function.comp_apply,hj]
      exact he (q R)
    have := regularParam hd t ht (j R).succ
    exact ⟨_,hR,Session1.restrict_germ ν.ι y _,cutParameter ν.normal y R.val R.property.2 _
      hR (primeParameter hd' s ht' (j R))⟩

theorem crossingSnc (a : Modification W Y) (ha : AlgebraicGeometry.IsFinite a.f)
    (i : Y.S ⟶ X.S) (hi : IsClosedImmersion i) (him : Set.range i = P.locus)
    (ν : Normalization P W) (hν : ν.ι = a.f ≫ i)
    (y : W.S) {B : Divisor X} (hB : B P = 0) (hs : SNCAt (P.divisor+B) (ν.ι y))
    {Θ : Divisor W} (hsupp : ∀ Q : Prime W, Θ Q ≠ 0 → Q.val ⤳ y → ν.ι Q.val ∈ support B) :
    SNCAt Θ y := by
  obtain ⟨hr,n,s,j,hd,ht,h⟩ := crossingChart a ha i hi him ν hν y hB hs
  have aux (Q : Nearby Θ y) : ∃ r : Nearby B (ν.ι y),
      LocalEquation Q.val.divisor y (Graphs.germ W y (s (j r))) := by
    have he := specializes_iff_mem_closure.mpr Q.property.2
    obtain ⟨R,hR,hm⟩ := Set.mem_iUnion₂.mp (hsupp Q.val Q.property.1 he)
    let r : Nearby B (ν.ι y) := ⟨R,Finsupp.mem_support_iff.mp hR,
      (he.map ν.ι.continuous).mem_closed isClosed_closure hm⟩
    obtain ⟨_,_,_,h₀⟩ := h r
    exact ⟨r,h₀ Q.val he hm⟩
  choose f hf using aux
  refine ⟨hr,n,s,hd,ht,j ∘ f,j.injective.comp ?_,hf⟩
  intro Q R he
  obtain ⟨U,hU,_,hu⟩ := hf Q
  obtain ⟨V,hV,_,hv⟩ := hf R
  have hq := specializes_iff_mem_closure.mpr Q.property.2
  have heq := hu Q.val (hq.mem_open U.isOpen hU)
  rw [he,← hv Q.val (hq.mem_open V.isOpen hV)] at heq
  by_contra hn
  have hne : R.val ≠ Q.val := fun h => hn (Subtype.ext h.symm)
  simp [Prime.divisor,hne] at heq

end BCHM.Adjunction
end
