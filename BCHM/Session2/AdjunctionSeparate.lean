module
public import BCHM.Adjunction
import BCHM.Session2.ResolutionPlace
import StacksFrontier.AlgebraicGeometry.F6Rank89.IdealSheafStalk
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierWeilDivisor
import Mathlib.Tactic.Ring

/-! Separating the strict transforms of two primes by blowing up the
sum of their ideals. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Adjunction
open Comparison
variable {k : Type u} [Field k] {X W : Variety k}

private theorem principalComparison {A : Type u} [CommRing A] [IsDomain A] [IsLocalRing A]
    (I J : Ideal A) {t : A} (h : I ⊔ J = Ideal.span {t}) : I ≤ J ∨ J ≤ I := by
  by_cases ht : t = 0
  · rw [ht,Ideal.span_singleton_zero] at h
    exact .inl ((le_sup_left.trans h.le).trans bot_le)
  obtain ⟨i,hi,j,hj,he⟩ := Submodule.mem_sup.mp (h.symm ▸ Ideal.subset_span (Set.mem_singleton t) :
    t ∈ I ⊔ J)
  obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp ((le_sup_left.trans h.le : I ≤ _) hi)
  obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp ((le_sup_right.trans h.le : J ≤ _) hj)
  have he' : a+b = 1 := mul_left_cancel₀ ht (by rwa [mul_add,mul_one])
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add (he'.symm ▸ isUnit_one) with ha | hb
  · obtain ⟨u,rfl⟩ := ha
    refine .inr (le_sup_right.trans (h.le.trans ((Ideal.span_singleton_le_iff_mem _).mpr ?_)))
    simpa [mul_assoc] using I.mul_mem_right (↑u⁻¹) hi
  · obtain ⟨u,rfl⟩ := hb
    refine .inl (le_sup_left.trans (h.le.trans ((Ideal.span_singleton_le_iff_mem _).mpr ?_)))
    simpa [mul_assoc] using J.mul_mem_right (↑u⁻¹) hj

private theorem stalkMoves (I : X.S.IdealSheafData) {x y : X.S} (h : y ⤳ x)
    (U : X.S.affineOpens) (hx : x ∈ U.1) :
    (IdealSheafData.stalk I x).map (X.S.presheaf.stalkSpecializes h).hom =
      IdealSheafData.stalk I y := by
  rw [IdealSheafData.stalk_eq_map_germ _ _ U hx,Ideal.map_map,
    IdealSheafData.stalk_eq_map_germ _ _ U (h.mem_open U.1.isOpen hx)]
  exact congrArg (fun f : Γ(X.S,U.1) →+* X.S.presheaf.stalk y => (I.ideal U).map f)
    (congrArg CommRingCat.Hom.hom (TopCat.Presheaf.germ_stalkSpecializes X.S.presheaf hx h))

theorem separateBySum (I J : X.S.IdealSheafData) (x : X.S) (hi : InvertibleAt (I ⊔ J) x)
    {y z : X.S} (hy : y ⤳ x) (hz : z ⤳ x) (hyI : y ∈ I.support) (hyJ : y ∉ J.support)
    (hzI : z ∉ I.support) (hzJ : z ∈ J.support) : False := by
  obtain ⟨U,hu,t,_,ht⟩ := hi
  have hs : IdealSheafData.stalk I x ⊔ IdealSheafData.stalk J x =
      Ideal.span {X.S.presheaf.germ U.1 x hu t} := by
    rw [IdealSheafData.stalk_eq_map_germ _ _ U hu,IdealSheafData.stalk_eq_map_germ _ _ U hu,
      ← Ideal.map_sup,← show (I ⊔ J).ideal U = I.ideal U ⊔ J.ideal U from rfl,ht,
      Ideal.map_span,Set.image_singleton]
  rcases principalComparison _ _ hs with h | h
  · apply (IdealSheafData.stalk_eq_top_iff_notMem_support J z).mp _ hzJ
    apply top_unique
    rw [← (IdealSheafData.stalk_eq_top_iff_notMem_support I z).mpr hzI,
      ← stalkMoves I hz U hu,← stalkMoves J hz U hu]
    exact Ideal.map_mono h
  · apply (IdealSheafData.stalk_eq_top_iff_notMem_support I y).mp _ hyI
    apply top_unique
    rw [← (IdealSheafData.stalk_eq_top_iff_notMem_support J y).mpr hyJ,
      ← stalkMoves I hy U hu,← stalkMoves J hy U hu]
    exact Ideal.map_mono h

theorem separatedModel (hx : IsNormal X.S) (P R : Prime X) (he : P ≠ R) :
    ∃ (W : Variety k) (a : Modification W X), IsNormal W.S ∧
      ∀ y z w : W.S, a.f y = P.val → a.f z = R.val → y ⤳ w → z ⤳ w → False := by
  let I := Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({P.val} : Set X.S))
  let J := Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({R.val} : Set X.S))
  have hI : (I.support : Set X.S) = P.locus := Scheme.IdealSheafData.coe_support_vanishingIdeal _
  have hJ : (J.support : Set X.S) = R.locus := Scheme.IdealSheafData.coe_support_vanishingIdeal _
  have hp : P.val ∈ I.support := by change P.val ∈ (I.support : Set X.S);rw [hI];exact subset_closure rfl
  have hr : R.val ∈ J.support := by change R.val ∈ (J.support : Set X.S);rw [hJ];exact subset_closure rfl
  have hp' : P.val ∉ J.support := fun h => he (samePrime (hJ ▸ h : P.val ∈ R.locus)).symm
  have hr' : R.val ∉ I.support := fun h => he (samePrime (hI ▸ h : R.val ∈ P.locus))
  have hn : I ⊔ J ≠ ⊥ := by
    intro e
    have hm : P.val ∈ (I ⊔ J).support := by rw [e,Scheme.IdealSheafData.support_bot];trivial
    rw [Scheme.IdealSheafData.support_sup] at hm
    exact hp' hm.2
  obtain ⟨W,a,hw,_,ha⟩ := Resolution.normalized_blowup hx (I ⊔ J) hn
  refine ⟨W,a,hw,fun y z w hy hz hy' hz' => ?_⟩
  have hi : InvertibleAt ((I.comap a.f) ⊔ (J.comap a.f)) w := by
    rw [← Scheme.IdealSheafData.comap_sup]
    exact ha w
  apply separateBySum _ _ w hi hy' hz'
  all_goals rw [Scheme.IdealSheafData.support_comap]
  · exact show a.f y ∈ I.support by rwa [hy]
  · exact show a.f y ∉ J.support by rwa [hy]
  · exact show a.f z ∉ I.support by rwa [hz]
  · exact show a.f z ∈ J.support by rwa [hz]

end BCHM.Adjunction
end
