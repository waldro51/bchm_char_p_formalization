module
public import BCHM.Session2.AdjunctionEstimate
public import BCHM.Session2.AdjunctionBaseChange
public import BCHM.Session2.DilutionDescent
import BCHM.Session4.ExSNC
import StacksFrontier.AlgebraicGeometry.F6Rank89.IdealSheafStalk
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierWeilDivisor
import Mathlib.Tactic.Linarith

/-! An auxiliary resolution principalizes the complement of the prescribed
open. Each point over the complement then lies on a boundary component
with coefficient strictly less than one. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Adjunction
variable {k : Type u} [Field k] {X Y W T : Variety k} {d : ℕ}

theorem invertibleThrough (hx : IsNormal X.S) (J : X.S.IdealSheafData) (x : X.S)
    (hi : InvertibleAt J x) (hm : x ∈ J.support) :
    ∃ R : Prime X, R.val ∈ J.support ∧ x ∈ R.locus := by
  obtain ⟨U,hu,t,ht,he⟩ := hi
  have hu' (y : X.S) (hy : y ∈ U.1) :
      y ∉ J.support ↔ IsUnit (X.S.presheaf.germ U.1 y hy t) := by
    rw [← IdealSheafData.stalk_eq_top_iff_notMem_support,
      IdealSheafData.stalk_eq_span_germ_of_ideal_eq_span (U := U) hy he,
      Ideal.span_singleton_eq_top]
  have : Nonempty U.1 := ⟨⟨x,hu⟩⟩
  let s := X.S.germToFunctionField U.1 t
  have hs : s ≠ 0 := by
    have hm := nonZeroDivisors.ne_zero ht
    exact (map_ne_zero_iff _ (X.S.germToFunctionField_injective U.1)).mpr hm
  by_contra! hn
  have hlocal : LocalEquation 0 x s := by
    apply equation_of_generization _ _ hs
    intro R hR
    have hne : R.val ∉ J.support := fun h => hn R h (specializes_iff_mem_closure.mp hR)
    have hy := hR.mem_open U.1.isOpen hu
    unfold s
    rw [ord,← X.S.algebraMap_germ_eq_germToFunctionField hy,
      Scheme.ord_algebraMap_eq_zero_of_isUnit ((hu' _ hy).mp hne)]
    simp
  obtain ⟨V,hV,_,he'⟩ := hlocal
  obtain ⟨u,hunit,hv⟩ := Session1.germ_unit_of_order_zero hx hV s hs (fun R hR => by
    have hh := he' R hR
    rw [Finsupp.zero_apply] at hh
    exact_mod_cast hh.symm)
  have heq : X.S.presheaf.germ U.1 x hu t = u := by
    apply IsFractionRing.injective (X.S.presheaf.stalk x) X.S.functionField
    rw [X.S.algebraMap_germ_eq_germToFunctionField hu,hv]
  exact (hu' x hu).mpr (heq.symm ▸ hunit) hm

theorem isoCoheight {a : Modification W X} (Q : Prime W)
    (h : IsoAt a.f (a.f Q.val)) : Order.coheight (a.f Q.val) = 1 := by
  obtain ⟨U, hu, hi⟩ := h
  let y : (a.f ⁻¹ᵁ U).toScheme := ⟨Q.val, hu⟩
  calc
    _ = Order.coheight ((a.f ∣_ U) y) := by
      rw [← morphismRestrict_base_coe a.f U y]
      exact coheight_eq_of_isOpenImmersion U.ι
    _ = Order.coheight y := coheight_eq_of_isOpenImmersion (a.f ∣_ U)
    _ = Order.coheight Q.val := (coheight_eq_of_isOpenImmersion (a.f ⁻¹ᵁ U).ι).symm
    _ = 1 := Q.property

def ContainsZeroCentres (K B : Divisor X) (U : X.S.Opens) : Prop :=
  ∀ (W : Variety k), IsNormal W.S → ∀ (a : Modification W X) (E : Prime W),
    LogDiscrepancy a K B E 0 → a.f E.val ∈ U

theorem resolveCentres [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    {K B : Divisor X} (hc : SubLC K B)
    (U : X.S.Opens) (hu : genericPoint X.S ∈ U) (hz : ContainsZeroCentres K B U) :
    ∃ (W : Variety k) (a : Modification W X) (L C : Divisor W),
      SubPair L C ∧ SubLC L C ∧ PushesTo a L K ∧ PullsTo a (K+B) (L+C) ∧
      (∀ y, SNCAt C y) ∧ ∀ y : W.S, a.f y ∉ U →
        ∃ R : Prime W, C R < 1 ∧ y ∈ R.locus ∧ SNCAt (C+(1-C R) • R.divisor) y := by
  have : Fact p.Prime := ⟨hp⟩
  have hf : (frobenius k p).Finite :=
    RingHom.Finite.of_surjective _ (surjective_frobenius k p)
  let Z : Closeds X.S := ⟨support B, Session4.supportClosed B⟩
  have hZ : Z ≠ ⊤ := by
    intro he
    have hm : genericPoint X.S ∈ support B :=
      show genericPoint X.S ∈ Z from by rw [he]; trivial
    obtain ⟨P, _, hP⟩ := Set.mem_iUnion₂.mp hm
    have heq : P.val = genericPoint X.S :=
      ((specializes_iff_mem_closure.mpr hP).antisymm (genericPoint_specializes _)).eq
    have hco : Order.coheight (genericPoint X.S) = 0 := Order.coheight_top _
    have hp' := P.property
    rw [heq, hco] at hp'
    exact zero_ne_one hp'
  let I := Scheme.IdealSheafData.vanishingIdeal (⟨_,U.isOpen.isClosed_compl⟩ : Closeds X.S)
  have hI (x : X.S) : x ∈ I.support ↔ x ∉ U := by
    change x ∈ (I.support : Set X.S) ↔ _
    unfold I
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have hI' : I.support ≠ ⊤ := fun h => ((hI _).mp (by rw [h];trivial)) hu
  let M : Markings X := ⟨{Z},by simpa using hZ,{I},by simpa using hI',∅,∅,by simp⟩
  have hM : M.closedUnion = Z ⊔ I.support := by simp [M,Markings.closedUnion]
  have hg : M.GoodOn ⊥ := by simp [Markings.GoodOn,M]
  have h := hc.1
  obtain ⟨W,a,_,hw,_,_,hi,⟨T,hT,hbad,hs⟩,_⟩ := simultaneousResolution hf h.1 M ⊥ hg
  rw [hM] at hT
  obtain ⟨L,⟨hl,hpush⟩,_⟩ := canonicalLift a h.1 hw K h.2.1
  obtain ⟨J,hpull,hcar,hj⟩ := pullbackExists h.1 hw a (K+B) h.2.2
  let C := J-L
  have he : L+C = J := by simp [C]
  have hsub : SubPair L C := ⟨hw,hl,by rwa [he]⟩
  have hpc : PullsTo a (K+B) (L+C) := he.symm ▸ hpull
  have hlt := (Dilution.subLcCrepant a h hsub hpush hpc).mp hc
  have hC (Q : Prime W) (hn : C Q ≠ 0) : Q.val ∈ T := by
    by_contra hq
    have hiso : IsoAt a.f (a.f Q.val) := Classical.byContradiction fun hh => hq (hbad Q.val hh)
    let P : Prime X := ⟨a.f Q.val,isoCoheight Q hiso⟩
    have hb : B P = 0 := by
      apply Finsupp.notMem_support_iff.mp
      intro hP
      apply hq
      apply hT
      exact Or.inl (Set.mem_iUnion₂.mpr ⟨P,hP,subset_closure (Set.mem_singleton _)⟩)
    apply hn
    change (J-L) Q = 0
    rw [Finsupp.sub_apply,hj P Q rfl,hpush P Q rfl,Finsupp.add_apply,hb,add_zero,sub_self]
  have hsnc (D : Divisor W) (hD : ∀ Q : Prime W, D Q ≠ 0 → Q.val ∈ T) (y : W.S) :
      SNCAt D y := by
    apply Session4.sncAtOfStrictAt hw T D _ y (hs y)
    intro t ht
    obtain ⟨Q,hQ,hqt⟩ := Set.mem_iUnion₂.mp ht
    exact (closure_minimal (Set.singleton_subset_iff.mpr
      (hD Q (Finsupp.mem_support_iff.mp hQ))) T.isClosed) hqt
  refine ⟨W,a,L,C,hsub,hlt,hpush,hpc,hsnc C hC,fun y hy => ?_⟩
  obtain ⟨R,hr,hRy⟩ := invertibleThrough hw (I.comap a.f) y (hi I (by simp [M]) y)
    (by rw [Scheme.IdealSheafData.support_comap]; exact (hI _).mpr hy)
  rw [Scheme.IdealSheafData.support_comap] at hr
  have hR : C R < 1 := by
    refine (hlt.bound R).lt_of_ne fun h1 => (hI _).mp hr (hz W hw a R ⟨L,hl,hpush,?_⟩)
    simpa [h1,add_comm] using hpc R
  refine ⟨R,hR,hRy,hsnc _ (fun Q hQ => ?_) y⟩
  by_cases eq : R = Q
  · subst Q; exact hT (Or.inr hr)
  exact hC Q (by simpa [Prime.divisor,eq] using hQ)

end BCHM.Adjunction
end
