module

public import BCHM.Session4.Perturb
public import BCHM.Session4.NonLocus
import StacksFrontier.AlgebraicGeometry.Divisors.FittingIdeals.Basic

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4
variable {k : Type u} [Field k] {X W : Variety k} {K B : Divisor X}

private theorem principalJoin {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
    (I J : Ideal R) (a : R) (ha : I ⊔ J = Ideal.span {a}) :
    I ≤ J ∨ J ≤ I := by
  have hx : a ∈ I ⊔ J := ha.symm ▸ Ideal.mem_span_singleton_self _
  obtain ⟨b,hb,c,hc,he⟩ := Submodule.mem_sup.mp hx
  obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp (show b ∈ Ideal.span {a} by
    rw [← ha]; exact Submodule.mem_sup_left hb)
  obtain ⟨v,hv⟩ := Ideal.mem_span_singleton.mp (show c ∈ Ideal.span {a} by
    rw [← ha]; exact Submodule.mem_sup_right hc)
  by_cases hz : a = 0
  · rw [hz,Ideal.span_singleton_zero] at ha
    exact .inl (le_trans (le_sup_left.trans ha.le) bot_le)
  have huv : u + v = 1 := mul_left_cancel₀ hz (by rw [mul_add,← hu,← hv,he,mul_one])
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add (huv.symm ▸ isUnit_one) with h|h
  · right
    have ha' : a ∈ I := by
      have := I.mul_mem_right (↑h.unit⁻¹) hb
      simpa [hu,mul_assoc] using this
    exact le_sup_right.trans (ha.le.trans ((Ideal.span_singleton_le_iff_mem _).mpr ha'))
  · left
    have ha' : a ∈ J := by
      have := J.mul_mem_right (↑h.unit⁻¹) hc
      simpa [hv,mul_assoc] using this
    exact le_sup_left.trans (ha.le.trans ((Ideal.span_singleton_le_iff_mem _).mpr ha'))

private def primeIdeal (P : Prime X) :=
  Scheme.IdealSheafData.vanishingIdeal (Closeds.closure {P.val})

private theorem memPrimeSupport (P Q : Prime X) :
    P.val ∈ (primeIdeal Q).support ↔ P = Q := by
  change P.val ∈ ((primeIdeal Q).support : Set X.S) ↔ _
  rw [primeIdeal,Scheme.IdealSheafData.coe_support_vanishingIdeal]
  refine ⟨fun h => ?_,fun h => by rw [h]; exact subset_closure (Set.mem_singleton _)⟩
  have hle : P.val ≤ Q.val := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr h)
  by_contra hne
  have ht := lt_of_le_not_ge hle (fun hge => hne (Subtype.ext
    ((Scheme.le_iff_specializes.mp hge).antisymm (Scheme.le_iff_specializes.mp hle)).eq))
  have := Order.coheight_strictAnti ht (show Order.coheight Q.val < ⊤ by simp [Q.property])
  rw [Q.property,P.property] at this
  exact lt_irrefl _ this

private theorem stalkMono {x y : W.S} (hy : y ⤳ x) (I J : W.S.IdealSheafData)
    (hle : IdealSheafData.stalk I x ≤ IdealSheafData.stalk J x) :
    IdealSheafData.stalk I y ≤ IdealSheafData.stalk J y := by
  obtain ⟨U,hU,hx,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  let V : W.S.affineOpens := ⟨U,hU⟩
  have hm (A : W.S.IdealSheafData) :
      (IdealSheafData.stalk A x).map (W.S.presheaf.stalkSpecializes hy).hom =
        IdealSheafData.stalk A y := by
    rw [IdealSheafData.stalk_eq_map_germ _ _ V hx,Ideal.map_map,
      IdealSheafData.stalk_eq_map_germ _ _ V (hy.mem_open V.1.isOpen hx)]
    exact congrArg (fun f : Γ(W.S,V.1) →+* W.S.presheaf.stalk y => (A.ideal V).map f)
      (congrArg CommRingCat.Hom.hom (TopCat.Presheaf.germ_stalkSpecializes W.S.presheaf hx hy))
  rw [← hm,← hm J]
  exact Ideal.map_mono hle

private theorem noContainment (a : Modification W X) {P Q : Prime X} (hne : P ≠ Q)
    (E : Prime W) (he : a.f E.val = P.val) {x : W.S} (hx : x ∈ E.locus) :
    ¬ IdealSheafData.stalk ((primeIdeal Q).comap a.f) x ≤
      IdealSheafData.stalk ((primeIdeal P).comap a.f) x := by
  intro hle
  have h := stalkMono (specializes_iff_mem_closure.mpr hx) _ _ hle
  rw [(IdealSheafData.stalk_eq_top_iff_not_mem_support _ E.val).mpr (by
    rw [Scheme.IdealSheafData.support_comap]
    change a.f E.val ∉ (primeIdeal Q).support
    rwa [he,memPrimeSupport])] at h
  have hn := (IdealSheafData.stalk_eq_top_iff_not_mem_support _ E.val).mp (top_unique h)
  rw [Scheme.IdealSheafData.support_comap] at hn
  exact hn (show a.f E.val ∈ (primeIdeal P).support by rw [he,memPrimeSupport])

/-- Principalizing the sum of two ideals separates the strict transforms.
At a purported common point the two pulled-back ideals are comparable,
contradicting their stalks at one of the two generic points. -/
private theorem separatePair (a : Modification W X) {P Q : Prime X} (hne : P ≠ Q)
    (E F : Prime W) (he : a.f E.val = P.val) (hf : a.f F.val = Q.val)
    (h : ∀ x, InvertibleAt ((primeIdeal P ⊔ primeIdeal Q).comap a.f) x) :
    Disjoint E.locus F.locus := by
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨A,hxA,t,_,ht⟩ := h x
  rw [Scheme.IdealSheafData.comap_sup] at ht
  have hi : IdealSheafData.stalk ((primeIdeal P).comap a.f) x ⊔
      IdealSheafData.stalk ((primeIdeal Q).comap a.f) x =
        Ideal.span {W.S.presheaf.germ A.val x hxA t} := by
    rw [IdealSheafData.stalk_eq_map_germ _ _ A hxA,
      IdealSheafData.stalk_eq_map_germ _ _ A hxA,← Ideal.map_sup]
    change (((primeIdeal P).comap a.f ⊔ (primeIdeal Q).comap a.f).ideal A).map _ = _
    rw [ht,Ideal.map_span,Set.image_singleton]
  exact (principalJoin _ _ _ hi).elim (noContainment a hne.symm F hf hy)
    (noContainment a hne E he hx)

/-- Resolve all pairwise intersections in one application of marked
resolution, retaining a strict crossings support for the crepant boundary. -/
theorem separateResolution [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (h : SubPair K B) :
    ∃ (W : Variety k) (a : Modification W X) (L G : Divisor W),
      SubPair L G ∧ PushesTo a L K ∧ PullsTo a (K+B) (L+G) ∧ (∀ x, SNCAt G x) ∧
      {E : Prime W | Exceptional a E}.Finite ∧
      ∀ E F : Prime W, E ≠ F → G E ≠ 0 → G F ≠ 0 → ¬ Disjoint E.locus F.locus →
        Exceptional a E ∨ Exceptional a F := by
  let I := (B.support ×ˢ B.support).image (fun t => primeIdeal t.1 ⊔ primeIdeal t.2)
  have hI (J) (hj : J ∈ I) : J.support ≠ ⊤ := by
    obtain ⟨⟨P,Q⟩,hPQ,rfl⟩ := Finset.mem_image.mp hj
    intro ht
    have hm : genericPoint X.S ∈ (primeIdeal P ⊔ primeIdeal Q).support := by rw [ht]; trivial
    rw [Scheme.IdealSheafData.support_sup] at hm
    have hm' : genericPoint X.S ∈ ((primeIdeal P).support : Set X.S) := hm.1
    rw [primeIdeal,Scheme.IdealSheafData.coe_support_vanishingIdeal] at hm'
    exact genericOutside B (Set.mem_iUnion₂.mpr ⟨P,(Finset.mem_product.mp hPQ).1,hm'⟩)
  obtain ⟨W,a,L,G,_,hw,hl,hL,hG,_,hinv,hfin,hs⟩ :=
    resolveMarked hp h 0 Session1.realZero I hI
  have hpush : PushesTo a G B := by
    intro P E he
    have h' := (hG.pushesTo h.1 hw) P E he
    rwa [Finsupp.add_apply,Finsupp.add_apply,hL P E he,add_right_inj] at h'
  refine ⟨W,a,L,G,⟨hw,hl,pullRCartier a h.1 hw h.2.2 hG⟩,hL,hG,
    by simpa using hs 0,hfin,fun E F hne hE hF hi => ?_⟩
  by_contra hbad
  rw [not_or] at hbad
  let P : Prime X := ⟨a.f E.val,not_not.mp hbad.1⟩
  let Q : Prime X := ⟨a.f F.val,not_not.mp hbad.2⟩
  have hne' : P ≠ Q := fun he => hne ((a.primeOver h.1 P).unique rfl
    (congrArg Subtype.val he.symm))
  apply hi
  apply separatePair a hne' E F rfl rfl
  refine hinv _ (Finset.mem_image.mpr ⟨(P,Q),Finset.mem_product.mpr ⟨?_,?_⟩,rfl⟩)
  · exact Finsupp.mem_support_iff.mpr ((hpush P E rfl) ▸ hE)
  · exact Finsupp.mem_support_iff.mpr ((hpush Q F rfl) ▸ hF)

end BCHM.Session4
end
end
