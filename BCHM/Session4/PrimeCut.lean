module

import all BCHM.Session4.ExSNC
public import BCHM.Session4.ChartSystems
import StacksFrontier.RingTheory.RegularLocalRing.UniqueFactorization
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.Session4
open BB
variable {k : Type u} [Field k] {X : Variety k}

/-- At a regular point a nonzero first jet forces a prime local equation. -/
theorem primeOfFirstJet {R : Type u} [CommRing R] [IsRegularLocalRing R] [IsDomain R]
    {a : R} (ha : a ∈ maximalIdeal R) (h : a ∉ maximalIdeal R ^ 2) :
    _root_.Prime a := by
  have := IsRegularLocalRing.uniqueFactorizationMonoid R
  apply Irreducible.prime
  refine ⟨ha,fun b c he => ?_⟩
  by_contra! hc
  apply h
  rw [he,pow_two]
  exact Ideal.mul_mem_mul hc.1 hc.2

theorem primeOrderAtPoint (hx : IsNormal X.S) {x : X.S} (V : X.S.affineOpens)
    (hv : x ∈ V.1) (P : Prime X) (hp : P.val ⤳ x) (a : X.S.presheaf.stalk x)
    (ha : _root_.Prime a)
    (ho : ord P (algebraMap (X.S.presheaf.stalk x) X.S.functionField a) ≠ 0) :
    ord P (algebraMap (X.S.presheaf.stalk x) X.S.functionField a) = 1 := by
  let R := X.S.presheaf.stalk x
  let T := X.S.presheaf.stalk P.val
  let p := Ideal.span ({a} : Set R)
  let q := (maximalIdeal T).comap (X.S.presheaf.stalkSpecializes hp).hom
  have : p.IsPrime := (Ideal.span_singleton_prime ha.ne_zero).mpr ha
  have : q.IsPrime := Ideal.comap_isPrime _ _
  have hle : p ≤ q := by
    apply Ideal.span_le.mpr
    apply Set.singleton_subset_iff.mpr
    change ¬ IsUnit (X.S.presheaf.stalkSpecializes hp a)
    intro hu
    apply ho
    rw [← compatibleGerm P hp a]
    exact Scheme.ord_algebraMap_eq_zero_of_isUnit hu
  have he : p = q := by
    apply hle.eq_or_lt.resolve_right
    intro hlt
    have hp0 : p ≠ ⊥ := by simpa [p] using ha.ne_zero
    have hp1 : 1 ≤ p.height :=
      Order.one_le_iff_ne_zero.mpr (Ideal.height_eq_zero_iff_eq_bot.not.mpr hp0)
    have hq1 : q.height = 1 := heightOneIdeal P hp
    exact (by decide : ¬ (1 + 1 : ℕ∞) ≤ 1) ((add_le_add_left hp1 1).trans
      ((Ideal.height_add_one_le_of_lt_of_isPrime hlt).trans hq1.le))
  obtain ⟨U,hu,_,h⟩ := equationOfPrimeStalk hx V hv P a ha.ne_zero
    (he.trans (closureIdealInStalk V hv hp).symm)
  have h' := h P (hp.mem_open U.isOpen hu)
  have h'' : (1 : ℝ) = (ord P (algebraMap R X.S.functionField a) : ℝ) := by
    simpa [Prime.divisor] using h'
  exact_mod_cast h''.symm

/-- All prime generic points are on the affine chart. Consequently the
irreducible affine zero set determines the whole divisor support. -/
theorem soleComponent {A : Divisor X} {U : X.S.Opens}
    (hu : ∀ P ∈ A.support, P.val ∈ U)
    (hi : IsIrreducible (support A ∩ (U : Set X.S))) :
    ∃ P ∈ A.support, support A = P.locus ∧ ∀ Q ∈ A.support, Q = P := by
  have hcl : closure (support A ∩ (U : Set X.S)) = support A := by
    refine Set.Subset.antisymm (closure_minimal Set.inter_subset_left (supportClosed _)) ?_
    intro x hx
    obtain ⟨Q,hQ,hqx⟩ := Set.mem_iUnion₂.mp hx
    have hset : ({Q.val} : Set X.S) ⊆ support A ∩ (U : Set X.S) :=
      Set.singleton_subset_iff.mpr ⟨Set.mem_iUnion₂.mpr
        ⟨Q,hQ,subset_closure (Set.mem_singleton _)⟩,hu Q hQ⟩
    exact closure_mono hset hqx
  have hg := hi.isGenericPoint_genericPoint_closure
  rw [hcl] at hg
  obtain ⟨P,hP,hpg⟩ := Set.mem_iUnion₂.mp hg.mem
  have he : support A = P.locus := by
    refine Set.Subset.antisymm (fun x h => ?_) fun x h =>
      Set.mem_iUnion₂.mpr ⟨P,hP,h⟩
    exact specializes_iff_mem_closure.mp
      ((specializes_iff_mem_closure.mpr hpg).trans (hg.specializes h))
  refine ⟨P,hP,he,fun Q hQ => ?_⟩
  have hh : Q.val ∈ support A := Set.mem_iUnion₂.mpr ⟨Q,hQ,subset_closure (Set.mem_singleton _)⟩
  rw [he] at hh
  have hle : Q.val ≤ P.val := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr hh)
  by_contra hne
  have hlt := lt_of_le_not_ge hle (fun hge => hne (Subtype.ext
    ((Scheme.le_iff_specializes.mp hge).antisymm (Scheme.le_iff_specializes.mp hle)).eq))
  have h := Order.coheight_strictAnti hlt (show Order.coheight P.val < ⊤ by simp [P.property])
  rw [P.property,Q.property] at h
  exact lt_irrefl _ h

theorem reducedPrimeCut (hx : IsNormal X.S) {H A : Divisor X} {s z : X.F} {U : X.S.Opens}
    (hs : Chart H s U) (hz : Principal (A-H) z) (x : X.S) (hu : x ∈ U)
    (a : X.S.presheaf.stalk x) (ha : _root_.Prime a)
    (he : algebraMap (X.S.presheaf.stalk x) X.S.functionField a = s⁻¹*z)
    (hb : ∀ P ∈ A.support, P.val ∈ U)
    (hi : IsIrreducible (support A ∩ (U : Set X.S))) :
    ∃ P : Prime X, A = P.divisor := by
  have hxa : x ∈ support A := by
    by_contra hn
    obtain ⟨b,hb',he'⟩ := Bounded.Loss.gen_unit hx (chartEquation hs hu)
      ((generationLocus hz x).mp hn)
    have hab := IsFractionRing.injective _ X.S.functionField (he.trans he'.symm)
    exact ha.not_unit (hab.symm ▸ hb')
  obtain ⟨P,hP,heq,ht⟩ := soleComponent hb hi
  rw [heq] at hxa
  have hp : P.val ⤳ x := specializes_iff_mem_closure.mpr hxa
  have hval : A P = (ord P (algebraMap _ X.S.functionField a) : ℝ) := by
    obtain ⟨V,hv,_,hv'⟩ := chartEquation hs hu
    rw [he,ord,Scheme.ord_mul (inv_ne_zero hs.1) hz.1,Int.cast_add,
      ← show H P = (Scheme.ord s⁻¹ P.val : ℝ) from hv' P (hp.mem_open V.isOpen hv),
      ← show A P - H P = (Scheme.ord z P.val : ℝ) from hz.2 P]
    ring
  have hord := primeOrderAtPoint hx ⟨U,hs.2.2.1⟩ hu P hp a ha
    (fun e => Finsupp.mem_support_iff.mp hP (by rw [hval,e,Int.cast_zero]))
  refine ⟨P,?_⟩
  ext Q
  by_cases h : Q = P
  · subst Q
    simp [hval,hord,Prime.divisor]
  · have hn := Finsupp.notMem_support_iff.mp (fun hm => h (ht Q hm))
    simp [hn,Prime.divisor,h,Ne.symm h]

end BCHM.Session4
end
