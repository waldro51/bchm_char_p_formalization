module

public import BCHM.Session5.BigBase
public import BCHM.Session5.MovJet
public import BCHM.Session5.MovPolar
public import BCHM.Session5.Raise
import BCHM.Session2.ResolutionProduct
import BCHM.Session5.DesProper
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import all BCHM.Session1.SystemsVolume

/-! A point valuation bounding the coefficient of the principalized fibre. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.NV.MovingPlace
open MovingJet
variable {k : Type u} [Field k] {X Y W : Variety k}

lemma atGenerization {X Y : Scheme.{u}} (f : Y ⟶ X) {x y : Y}
    (h : x ⤳ y) (u : Y.presheaf.stalk y) (he : pointIdeal f y = Ideal.span {u})
    (hm : ¬ IsUnit (Y.presheaf.stalkSpecializes h u)) :
    f x = f y ∧ pointIdeal f x = Ideal.span {Y.presheaf.stalkSpecializes h u} := by
  let e := X.presheaf.stalkSpecializes (h.map f.continuous)
  have h1 : (maximalIdeal _).map ((e ≫ f.stalkMap x).hom) =
      Ideal.span {Y.presheaf.stalkSpecializes h u} := by
    unfold e
    rw [f.stalkSpecializes_stalkMap,CommRingCat.hom_comp,← Ideal.map_map]
    change (pointIdeal f y).map _ = _
    rw [he,Ideal.map_span,Set.image_singleton]
  have : IsLocalHom e.hom := by
    refine ⟨fun a ha => by_contra fun hna => ?_⟩
    have hb := Ideal.mem_map_of_mem ((e ≫ f.stalkMap x).hom)
      (show a ∈ maximalIdeal _ from hna)
    rw [h1] at hb
    exact ((Ideal.span_singleton_le_iff_mem _).mpr
      (show Y.presheaf.stalkSpecializes h u ∈ maximalIdeal _ from hm) hb)
      (ha.map (f.stalkMap x).hom)
  have hxy : f x = f y := by
    have hc : Spec.map e ≫ X.fromSpecStalk (f y) = X.fromSpecStalk (f x) :=
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk _
    have hh := congrArg (fun g : Spec (X.presheaf.stalk (f x)) ⟶ X =>
      g (closedPoint _)) hc
    change X.fromSpecStalk (f y) (Spec.map e (closedPoint _)) =
      X.fromSpecStalk (f x) (closedPoint _) at hh
    erw [Spec_closedPoint,Scheme.fromSpecStalk_closedPoint,Scheme.fromSpecStalk_closedPoint] at hh
    exact hh.symm
  refine ⟨hxy,?_⟩
  have hsurj : Function.Surjective e.hom := by
    unfold e
    generalize h.map f.continuous = hs
    revert hs
    rw [hxy]
    intro hs
    rw [X.presheaf.stalkSpecializes_refl]
    exact Function.surjective_id
  rw [CommRingCat.hom_comp,← Ideal.map_map,map_maximalIdeal_of_surjective _ hsurj] at h1
  exact h1

/- A regular point supplies a valuation with positive order on the maximal ideal
and discrepancy at most dimension times that order. This form also covers curves. -/
set_option maxHeartbeats 1600000 in
theorem pointProbe [IsAlgClosed k] {K Δ : Divisor X} (hk : KltPair K Δ)
    {d : ℕ} (hd : topologicalKrullDim X.S = ↑(d+1 : ℕ))
    (x : X.S) (hx : IsClosed ({x} : Set X.S)) (hr : IsRegularLocalRing (X.S.presheaf.stalk x)) :
    ∃ (v : Place X) (t : v.T.S.presheaf.stalk v.E.val) (c : ℝ),
      v.center = x ∧ pointIdeal v.a.f v.E.val = Ideal.span {t} ∧
      0 < ord v.E (Graphs.germ v.T v.E.val t) ∧
      LogDiscrepancy v.a K Δ v.E c ∧
      c ≤ (↑(d+1 : ℕ) : ℝ) * ord v.E (Graphs.germ v.T v.E.val t) := by
  have hn := hk.1.1
  obtain ⟨Y,a,hy,hb,y,rfl,hcl⟩ := Bounded.pointBlowup hn x hx hr hd
  obtain ⟨t,s,ht,hs,h0,hs0,hm,he⟩ := Bounded.localParameters a hcl hb hr hx hd
  obtain ⟨E,hE,hE'⟩ := Bounded.primeThroughNonunit hy (s 0) hs0
    (by rw [← hs]; exact Ideal.mem_span_range_self)
  let z := Y.S.presheaf.stalkSpecializes hE (s 0)
  have hz : Graphs.germ Y E.val z = Graphs.germ Y y (s 0) :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (Y.S.presheaf.stalkSpecializes_comp (genericPoint_specializes E.val) hE)) (s 0)
  have hne : ¬ IsUnit z := by
    intro h
    have h' : ord E (Graphs.germ Y E.val z) = 0 := Scheme.ord_algebraMap_eq_zero_of_isUnit h
    rw [hz] at h'
    exact hE'.ne' h'
  obtain ⟨hx',hm'⟩ := atGenerization a.f hE (s 0) hm hne
  obtain ⟨L,hL,hpush,hval⟩ := hk.2.2 Y hy a
  obtain ⟨b,hb,_⟩ := hval E
  obtain ⟨c,hc,hdisc⟩ := Bounded.pointDiscrepancy a hn hy hd hx hcl t s ht hs h0 he E hE
    K hk.1.2.1 L hL hpush
  have hcmp := (hb.add_smul hc (-1)).nonneg hn
    (by rw [neg_one_smul,← sub_eq_add_neg,add_sub_cancel_left]; exact hk.2.1)
  have hpos : (1:ℝ) ≤ ord E (Graphs.germ Y y (s 0)) := by
    exact_mod_cast (show (1:ℤ) ≤ ord E (Graphs.germ Y y (s 0)) from hE')
  refine ⟨⟨Y,hy,a,E⟩,z,1+L E-b,hx',hm',?_,⟨L,hL,hpush,by rwa [sub_sub_cancel]⟩,?_⟩
  · change 0 < ord E (Graphs.germ Y E.val z)
    rw [hz]
    exact hE'
  · change _ ≤ _ * (ord E (Graphs.germ Y E.val z) : ℝ)
    rw [hz,Nat.cast_add,Nat.cast_one]
    linarith

end BCHM.NV.MovingPlace
end

/-! The full pullback of a closed point's ideal on a model admitting
a map to the normalized point blowup. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.NV.MovingPlace
open Session1 MovingJet
variable {k : Type u} [Field k] {X Z W Y V : Variety k}

def FibreEquations (f : X.S ⟶ Z.S) (z : Z.S) (F : Divisor X) : Prop :=
  ∀ x : X.S, ∃ b : X.S.presheaf.stalk x, b ≠ 0 ∧
    LocalEquation F x (algebraMap _ X.S.functionField b) ∧
    (f x = z → pointIdeal f x = Ideal.span {b}) ∧ (f x ≠ z → IsUnit b)

lemma fibrePull (a : Modification Y Z) {E : Divisor Y} {z : Z.S}
    (hy : IsNormal Y.S) (h : BB.PointFrames a z E) (he : Cartier E)
    (g : W.S ⟶ Y.S) (hs : Function.Surjective g) :
    ∃ F, RestrictsCartier g E F ∧ FibreEquations (g ≫ a.f) z F := by
  obtain ⟨F,hF,hF'⟩ := properExists hs hy (realCartier he)
  obtain ⟨φ,hφ,hm⟩ := surjectiveFieldMap hs
  refine ⟨F,properRestricts hs hy hF' he,fun x => ?_⟩
  obtain ⟨b,hb,hb',h₁,h₂⟩ := h (g x)
  have hb'' := properFrame hs hy hF' φ hφ hb'
  rw [hm] at hb''
  have hu : g.stalkMap x b ≠ 0 := by
    intro heq
    apply (map_ne_zero φ).mpr (Scheme.algebraMap_functionField_ne_zero hb)
    rw [hm,heq,map_zero]
  refine ⟨_,hu,hb'',fun hx => ?_,fun hx => (h₂ hx).map (g.stalkMap x).hom⟩
  have hh : pointIdeal a.f (g x) = Ideal.span {b} := h₁ hx
  rw [pointIdealComp,hh,Ideal.map_span,Set.image_singleton]

lemma fibreSupport {g : W.S ⟶ Z.S} {F : Divisor W} {z : Z.S}
    (h : FibreEquations g z F) : 0 ≤ F ∧ ∀ E, F E ≠ 0 → g E.val = z := by
  constructor
  · intro E
    obtain ⟨b,hb,⟨_,hx,_,he⟩,_⟩ := h E.val
    rw [Finsupp.zero_apply,he E hx,ord]
    exact_mod_cast Scheme.ord_algebraMap_nonneg hb
  · intro E he
    obtain ⟨b,_,⟨_,hx,_,hE⟩,_,hv⟩ := h E.val
    by_contra hne
    exact he (by rw [hE E hx,ord,Scheme.ord_algebraMap_eq_zero_of_isUnit (hv hne),Int.cast_zero])

lemma pointIdealOp {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (x : A) :
    pointIdeal (f ≫ g) x ≤ pointIdeal f x := by
  rw [pointIdealComp]
  apply Ideal.map_mono
  apply Ideal.map_le_iff_le_comap.mpr
  intro t ht
  exact fun hu => ht (IsUnit.of_map (g.stalkMap (f x)).hom _ hu)

set_option maxHeartbeats 1000000 in
theorem fibreOrder (a : Modification V X) (b : Modification W V) (q : Modification W X)
    (ha : b.f ≫ a.f = q.f) (g : X.S ⟶ Z.S) {z : Z.S} {F : Divisor W}
    (hv : IsNormal V.S) (hw : IsNormal W.S)
    (h : FibreEquations (q.f ≫ g) z F) (E : Prime V) (he : g (a.f E.val) = z)
    (t : V.S.presheaf.stalk E.val) (ht : pointIdeal a.f E.val = Ideal.span {t})
    (P : Prime W) (hp : b.f P.val = E.val) :
    (ord E (Graphs.germ V E.val t) : ℝ) ≤ F P := by
  obtain ⟨u,hu,⟨_,hP,_,hF⟩,hs,_⟩ := h P.val
  have hu' : u ∈ pointIdeal (q.f ≫ g) P.val := by
    rw [hs (by rw [← ha,Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,hp,he])]
    exact Ideal.mem_span_singleton_self _
  have hu'' := pointIdealOp q.f g P.val hu'
  rw [← ha,pointIdealComp] at hu''
  let T : V.S.presheaf.stalk (b.f P.val) := V.S.presheaf.stalkSpecializes (specializes_of_eq hp) t
  have heq (x : V.S) (h : x = E.val) :
      pointIdeal a.f x = Ideal.span {V.S.presheaf.stalkSpecializes (specializes_of_eq h) t} := by
    subst x
    rw [V.S.presheaf.stalkSpecializes_refl]
    exact ht
  have ht' : pointIdeal a.f (b.f P.val) = Ideal.span {T} := heq _ hp
  rw [ht',Ideal.map_span,Set.image_singleton] at hu''
  obtain ⟨w,hw'⟩ := Ideal.mem_span_singleton.mp hu''
  have hne : b.f.stalkMap P.val T * w ≠ 0 := hw' ▸ hu
  have hg : Graphs.germ V (b.f P.val) T = Graphs.germ V E.val t :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (V.S.presheaf.stalkSpecializes_comp (genericPoint_specializes (b.f P.val))
        (specializes_of_eq hp))) t
  have hval : ord P (algebraMap _ W.S.functionField (b.f.stalkMap P.val T)) =
      ord E (Graphs.germ V E.val t) := by
    rw [b.pull_stalk]
    exact (b.ord_pull hv hw P E hp _).trans (congrArg (ord E) hg)
  rw [hF P hP,hw',map_mul,← hval]
  unfold ord
  rw [Scheme.ord_mul (Scheme.algebraMap_functionField_ne_zero (left_ne_zero_of_mul hne))
    (Scheme.algebraMap_functionField_ne_zero (right_ne_zero_of_mul hne)),Int.cast_add]
  apply le_add_of_nonneg_right
  exact_mod_cast Scheme.ord_algebraMap_nonneg (right_ne_zero_of_mul hne)

end BCHM.NV.MovingPlace
end

/-! Resolve a point valuation, a model of the base, and the support of
the relevant divisors on the same regular model. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.MovingPlace
open MovingJet
variable {k : Type u} [Field k] {X Y W U Z : Variety k}
variable {π : X.S ⟶ U.S}

lemma sendGeneric (f : X.S ⟶ Z.S) (h : Function.Surjective f) :
    f (genericPoint X.S) = genericPoint Z.S := by
  obtain ⟨x,hx⟩ := h (genericPoint Z.S)
  exact ((show f (genericPoint X.S) ⤳ genericPoint Z.S from
    hx ▸ (genericPoint_specializes x).map f.continuous).antisymm (genericPoint_specializes _)).eq

lemma ontoModification (a : Modification Y Z) (g : W.S ⟶ Y.S)
    (hp : ProjectiveOver (g ≫ a.f)) (hs : Function.Surjective (g ≫ a.f)) :
    Function.Surjective g := by
  have := a.projective.1.isSeparated
  have := isProper_of_isProjectiveMorphism g (IsProjectiveMorphism.of_comp g a.f hp.1)
  obtain ⟨O,ho,hi⟩ := Resolution.iso_generic a
  have ha := sendGeneric a.f (Resolution.surjective a)
  have hgen := (stalkAndFibre a.f O (genericPoint Y.S) (by rw [ha]; exact ho)).2
    (g (genericPoint W.S)) ((sendGeneric _ hs).trans ha.symm)
  have hc := g.isClosedMap _ isClosed_univ
  rw [Set.image_univ] at hc
  intro y
  exact (genericPoint_specializes y).mem_closed hc ⟨_,hgen⟩

set_option maxHeartbeats 1500000 in
theorem resolveFibre [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hπ : ProjectiveOver π) (hx : IsNormal X.S) (B : Divisor X)
    (g : X.S ⟶ Z.S) (hg : Contraction g) (a : Modification Y Z)
    (z : Z.S) (hc : IsClosed ({z} : Set Z.S)) (hz : genericPoint Z.S ≠ z)
    (v : Place X) :
    ∃ (W : Variety k) (q : Modification W X) (b : Modification W v.T)
      (r : W.S ⟶ Y.S) (S : Closeds W.S),
      b.f ≫ v.a.f = q.f ∧ r ≫ a.f = q.f ≫ g ∧ Function.Surjective r ∧ IsNormal W.S ∧
      (∀ E : Prime W, q.f E.val ∈ support B ∨ g (q.f E.val) = z → E.val ∈ S) ∧
      (∀ w, ¬IsoAt q.f (q.f w) → w ∈ S) ∧ ∀ w, StrictAt W.S S w := by
  obtain ⟨O,ho,hi⟩ := Resolution.iso_generic a
  have hgen := sendGeneric g hg.2.2.1
  obtain ⟨R,e,d,_,_,hd,_⟩ := strictModel hx g hg.1.2 a O (by rw [hgen]; exact ho)
  have : Fact p.Prime := ⟨hp⟩
  have hfrob : (frobenius k p).Finite :=
    RingHom.Finite.of_surjective _ (surjective_frobenius k p)
  let A : Closeds X.S :=
    ⟨support B ∪ g ⁻¹' {z},(Session3.supportClosed B).union (hc.preimage g.continuous)⟩
  have ha : A ≠ ⊤ := by
    intro he
    have h : genericPoint X.S ∈ A := by rw [he]; trivial
    rcases h with h|h
    · exact Session3.genericOutside B h
    exact hz (hgen.symm.trans h)
  let V : Σ W : Variety k, Modification W X := ⟨v.T,v.a⟩
  let T : Σ W : Variety k, Modification W X := ⟨R,e⟩
  let M : Markings X :=
    ⟨{A},fun z h => (Finset.mem_singleton.mp h).symm ▸ ha,∅,by simp,{V,T},∅,by simp⟩
  have hM : M.closedUnion = A := by simp [M,Markings.closedUnion]
  have hok : M.GoodOn ⊥ :=
    ⟨by simp,by simp [M],fun J _ => Resolution.iso_of_local J.2.f ⊥ (by simp),by simp [M]⟩
  obtain ⟨W,q,_,hw,hm,_,_,⟨S,hS,hbad,hstrict⟩,_⟩ := simultaneousResolution hfrob hx M ⊥ hok
  obtain ⟨u,hu⟩ := hm V (Finset.mem_insert_self _ _)
  obtain ⟨w,hw'⟩ := hm T (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  rw [hM] at hS
  let Q : MapGraph π := ⟨v.T,v.normal,v.a,X,hx,π,hπ,v.a.f,rfl⟩
  obtain ⟨b,heq⟩ := graphModification Q q u hu
  have he : (w ≫ d) ≫ a.f = q.f ≫ g := by
    rw [Category.assoc,hd,← Category.assoc]
    exact congrArg (· ≫ g) hw'
  refine ⟨W,q,b,w ≫ d,S,by rw [heq];exact hu,he,?_,hw,fun E hE => hS hE,hbad,hstrict⟩
  apply ontoModification a
  · rw [he]
    exact ⟨IsProjectiveMorphism.comp q.projective.1 hg.1.1,
      by rw [Category.assoc,hg.1.2,q.projective.2]⟩
  · rw [he]
    exact hg.2.2.1.comp (Resolution.surjective q)

end BCHM.NV.MovingPlace
end
