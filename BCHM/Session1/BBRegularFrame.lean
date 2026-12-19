module

public import BCHM.Divisors
import StacksFrontier.RingTheory.RegularLocalRing.UniqueFactorization
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.AlgebraicGeometry.Stalk

/-! Local equations at an individual regular point of a normal variety.
The height-one primes through that point are separated in its local ring. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BB
variable {k : Type u} [Field k] {X : Variety k} {x : X.S}

private theorem orderAtSpecialization (P : Prime X) (h : P.val ⤳ x)
    (a : X.S.presheaf.stalk x) :
    algebraMap _ X.S.functionField (X.S.presheaf.stalkSpecializes h a) =
      algebraMap (X.S.presheaf.stalk x) X.S.functionField a := by
  have he := X.S.presheaf.stalkSpecializes_comp (genericPoint_specializes P.val) h
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) a

/-- A nonzero irreducible in the regular local ring can have positive
order at at most one height-one point through its centre. -/
private theorem oneBranch (hx : IsNormal X.S) [UniqueFactorizationMonoid (X.S.presheaf.stalk x)]
    (a : X.S.presheaf.stalk x) (ha : Irreducible a) (P Q : Prime X)
    (hp : P.val ⤳ x) (hq : Q.val ⤳ x)
    (hp' : ord P (algebraMap _ X.S.functionField a) ≠ 0)
    (hq' : ord Q (algebraMap _ X.S.functionField a) ≠ 0) : P = Q := by
  let A := X.S.presheaf.stalk x
  let p : PrimeSpectrum A := ⟨Ideal.span {a},Ideal.isPrime_span_singleton_of_prime ha.prime⟩
  let b : PrimeSpectrum A := ⟨⊥, inferInstance⟩
  let g := X.S.fromSpecStalk x
  have hbp : b ⤳ p := (PrimeSpectrum.le_iff_specializes b p).mp (show (⊥ : Ideal A) ≤ _ from bot_le)
  have hlt : g p < g b := by
    refine ⟨Scheme.le_iff_specializes.mpr (hbp.map g.continuous),fun hge => ?_⟩
    have he := ((Scheme.le_iff_specializes.mp hge).antisymm (hbp.map g.continuous)).eq
    have he' : p.asIdeal = b.asIdeal := congrArg PrimeSpectrum.asIdeal (g.injective he)
    have h : a ∈ b.asIdeal := he' ▸ (show a ∈ p.asIdeal from Ideal.subset_span rfl)
    exact ha.ne_zero (Ideal.mem_bot.mp h)
  have hbranch (R : Prime X) (h : R.val ⤳ x) (hn : ord R (algebraMap _ X.S.functionField a) ≠ 0) :
      R.val = g p := by
    let r := X.S.presheaf.stalkSpecializes h
    let y : Spec (X.S.presheaf.stalk R.val) := IsLocalRing.closedPoint _
    have hm : r a ∈ IsLocalRing.maximalIdeal _ := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      exact hn (by rw [← orderAtSpecialization R h]; exact Scheme.ord_algebraMap_eq_zero_of_isUnit hu)
    have hsp : p ⤳ Spec.map r y :=
      (PrimeSpectrum.le_iff_specializes _ _).mp (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hm))
    have heq : g (Spec.map r y) = R.val := by
      change (Spec.map (X.S.presheaf.stalkSpecializes h) ≫ X.S.fromSpecStalk x) y = _
      rw [Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
      exact Scheme.fromSpecStalk_closedPoint
    have hle := Scheme.le_iff_specializes.mpr (hsp.map g.continuous)
    rw [heq] at hle
    by_contra hne
    have hlt' : R.val < g p := ⟨hle,fun hg => hne
      ((Scheme.le_iff_specializes.mp hg).antisymm (Scheme.le_iff_specializes.mp hle)).eq⟩
    have h₁ := Order.coheight_add_one_le hlt'
    have h₂ := Order.coheight_add_one_le hlt
    rw [R.property] at h₁
    have h₃ : 1 ≤ Order.coheight (g p) := le_trans le_add_self h₂
    exact (by decide : ¬ (1:ℕ∞)+1 ≤ 1) ((add_le_add_left h₃ 1).trans h₁)
  exact Subtype.ext ((hbranch P hp hp').trans (hbranch Q hq hq').symm)

private theorem isolatePrime (hx : IsNormal X.S) (hs : IsRegularLocalRing (X.S.presheaf.stalk x))
    (P : Prime X) (hp : P.val ⤳ x) :
    ∃ t : X.F, t ≠ 0 ∧ ord P t = 1 ∧ ∀ Q : Prime X, Q.val ⤳ x → Q ≠ P → ord Q t = 0 := by
  have := IsRegularLocalRing.uniqueFactorizationMonoid (X.S.presheaf.stalk x)
  let A := X.S.presheaf.stalk x
  let ι := algebraMap A X.S.functionField
  have aux (a : A) : ∃ t : X.F, t ≠ 0 ∧ ord P t = ord P (ι a) ∧
      ∀ Q : Prime X, Q.val ⤳ x → Q ≠ P → ord Q t = 0 := by
    induction a using WfDvdMonoid.induction_on_irreducible with
    | zero => exact ⟨1,one_ne_zero,by simp [ord],fun _ _ _ => by simp [ord]⟩
    | unit a ha =>
      have h := ha.map (X.S.presheaf.stalkSpecializes hp).hom
      refine ⟨1,one_ne_zero,?_,fun _ _ _ => by simp [ord]⟩
      rw [show ι a = _ from (orderAtSpecialization P hp a).symm]
      exact (show ord P 1 = 0 by simp [ord]).trans
        (Scheme.ord_algebraMap_eq_zero_of_isUnit h).symm
    | mul a i ha hi ih =>
      obtain ⟨t,ht,he,hq⟩ := ih
      have ha' : ι a ≠ 0 := Scheme.algebraMap_functionField_ne_zero ha
      have hi' : ι i ≠ 0 := Scheme.algebraMap_functionField_ne_zero hi.ne_zero
      have hmul : ord P (ι (i*a)) = ord P (ι i) + ord P (ι a) := by
        rw [map_mul,ord,Scheme.ord_mul hi' ha']; rfl
      by_cases he' : ord P (ι i) = 0
      · exact ⟨t,ht,by rw [hmul,he',zero_add,he],hq⟩
      refine ⟨ι i*t,mul_ne_zero hi' ht,?_,fun Q hQ hpQ => ?_⟩
      · rw [hmul,← he]; exact Scheme.ord_mul hi' ht
      have h0 : ord Q (ι i) = 0 := by
        by_contra hne
        exact hpQ (oneBranch hx i hi Q P hQ hp hne he')
      rw [show ord Q (ι i*t) = ord Q (ι i) + ord Q t from Scheme.ord_mul hi' ht, h0, hq Q hQ hpQ, add_zero]
  have := primeStalkDVR hx P
  obtain ⟨t,ht⟩ := IsDiscreteValuationRing.exists_irreducible (X.S.presheaf.stalk P.val)
  obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective A
    (algebraMap (X.S.presheaf.stalk P.val) X.S.functionField t)
  have he' : ord P (ι a / ι b) = 1 := he.symm ▸ Scheme.ord_algebraMap_irreducible ht
  have ha' : ι a ≠ 0 := fun h => by simp [h,ord] at he'
  have hb' : ι b ≠ 0 := fun h => by simp [h,ord] at he'
  obtain ⟨s,hs',hsP,hQs⟩ := aux a
  obtain ⟨r,hr,hrP,hQr⟩ := aux b
  refine ⟨s/r,div_ne_zero hs' hr,?_,fun Q hQ h => ?_⟩
  · rw [show ord P (s/r) = ord P s - ord P r from Scheme.ord_div _ hs' hr,hsP,hrP]
    rw [ord,Scheme.ord_div _ ha' hb'] at he'
    exact he'
  rw [show ord Q (s/r) = ord Q s - ord Q r from Scheme.ord_div _ hs' hr,
    hQs Q hQ h,hQr Q hQ h,sub_zero]

theorem equationOfOrder (D : Divisor X) (x : X.S) (t : X.F) (ht : t ≠ 0)
    (h : ∀ P : Prime X, P.val ⤳ x → D P = (ord P t : ℝ)) : LocalEquation D x t := by
  obtain ⟨G,hG,_⟩ := principalExists t ht
  have hcl : IsClosed (support (D-G)) := isClosed_biUnion_finset fun _ _ => isClosed_closure
  refine ⟨⟨_,hcl.isOpen_compl⟩,?_,ht,fun P hp => ?_⟩
  · intro hm
    obtain ⟨P,hP,hx⟩ := Set.mem_iUnion₂.mp hm
    exact (Finsupp.mem_support_iff.mp hP)
      (by rw [Finsupp.sub_apply,h P (specializes_iff_mem_closure.mpr hx),hG.2,sub_self])
  · rw [← hG.2]
    by_contra he
    exact hp (Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr
      (by rwa [Finsupp.sub_apply,sub_ne_zero]),subset_closure rfl⟩)

theorem equationAtRegular (hx : IsNormal X.S) (hs : IsRegularLocalRing (X.S.presheaf.stalk x))
    (D : Divisor X) (hd : IntegralDiv D) : ∃ t, LocalEquation D x t := by
  choose n hn using hd
  have h (P : Prime X) : ∃ t : X.F, t ≠ 0 ∧ ∀ Q : Prime X, Q.val ⤳ x →
      ord Q t = if Q = P then 1 else 0 := by
    by_cases hp : P.val ⤳ x
    · obtain ⟨t,ht,he,hq⟩ := isolatePrime hx hs P hp
      refine ⟨t,ht,fun Q hQ => ?_⟩
      split
      · subst Q; exact he
      exact hq Q hQ ‹Q ≠ P›
    refine ⟨1,one_ne_zero,fun Q hQ => ?_⟩
    simp [ord,show Q ≠ P by rintro rfl; contradiction]
  choose t ht he using h
  have hne (P : Prime X) (_ : P ∈ D.support) := zpow_ne_zero (n P) (ht P)
  refine ⟨_,equationOfOrder D x _ (Finset.prod_ne_zero_iff.mpr hne) (fun Q hQ => ?_)⟩
  rw [ord,Scheme.ord_prod _ _ _ hne,Int.cast_sum,Finset.sum_eq_single Q]
  · simpa [ord,Scheme.ord_zpow,show Scheme.ord (t Q) Q.val = 1 by simpa [ord] using he Q Q hQ]
      using hn Q
  · intro P _ hne'
    have h0 : Scheme.ord (t P) Q.val = 0 := by simpa [ord,Ne.symm hne'] using he P Q hQ
    simp [Scheme.ord_zpow,h0]
  · intro hQ'
    have hz := Finsupp.notMem_support_iff.mp hQ'
    have hn' : n Q = 0 := by exact_mod_cast (hn Q).symm.trans hz
    simp [hn']

end BCHM.BB
