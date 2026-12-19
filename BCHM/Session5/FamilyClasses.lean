module

public import BCHM.Session5.FamilyGraph
import BCHM.Session5.Products
import BCHM.Session1.FrameRelations
import BCHM.Session1.BBRestriction
import BCHM.Session5.DimCurve

/-! A classifying morphism for a completed family. The normalization
twist is the same on every fibre, including after restriction to an open. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NR.Family
open Completion NV Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y T C : Variety k}

theorem firstClass (Q : Product X C) {D : Divisor Q.W} (hc : Cartier D)
    {x : X.S} (hx : IsClosed ({x} : Set X.S)) : ∃ E, Q.atFirst D x E := by
  obtain ⟨j,hj,hj'⟩ := Q.firstSection x hx
  obtain ⟨E,hE⟩ := restrictCartier_exists Q.normal j hc
  exact ⟨E,j,hj,hj',hE⟩

theorem firstRestriction (Q : Product X C) {D : Divisor Q.W} {E : Divisor C}
    {x : X.S} (hx : IsClosed ({x} : Set X.S)) {j : C.S ⟶ Q.W.S}
    (hj : j ≫ Q.snd = 𝟙 _) (hj' : ∀ t, Q.fst (j t) = x)
    (he : Q.atFirst D x E) : RestrictsCartier j D E :=
  restriction Q hx hj hj' he

theorem firstLinear (Q : Product X C) {D : Divisor Q.W} {A E : Divisor C}
    {x : X.S} (hx : IsClosed ({x} : Set X.S))
    (ha : Q.atFirst D x A) (he : Q.atFirst D x E) : LinEq A E := by
  obtain ⟨j,hj,hj',h⟩ := ha
  exact linear Q.normal h (firstRestriction Q hx hj hj' he)

theorem firstTwist (Q : Product X C) (hn : IsNormal C.S) {D H : Divisor Q.W}
    {A E : Divisor C} {x : X.S} (ha : Q.atFirst D x A) (he : RestrictsCartier Q.snd E H) :
    Q.atFirst (D + H) x (A + E) := by
  obtain ⟨j,hj,hj',h⟩ := ha
  refine ⟨j,hj,hj',restrict_add h (restrictCartierThrough hn he ?_)⟩
  rw [hj]
  exact Dimension.CurveTheory.identityRestriction _ he.1

theorem classify (hs : Regular C) (hd : topologicalKrullDim C.S = 1)
    (hp : IsHProjective C.toSpec) (J : Jacobian C) (i : T.S ⟶ C.S)
    (hx : IsNormal X.S) (Q : Product X C) (D : Divisor Q.W) (hc : Cartier D) :
    ∃ (I : Divisor T) (f : X.S ⟶ J.J.S), f ≫ J.J.toSpec = X.toSpec ∧
      (∀ x : X.S, IsClosed ({x} : Set X.S) → ∀ E,
        Takes Q D i x E → Takes J.P J.D i (f x) (E + I)) ∧
      ((∀ x y, f x = f y) →
        ∃ A : Divisor C, ∀ x : X.S, IsClosed ({x} : Set X.S) → Q.atFirst D x A) := by
  have hn := Completion.normalOfRegular hs
  obtain ⟨B,H,hH,hz⟩ := Completion.normalize Q hs hd hp D hc
  obtain ⟨I,hI⟩ := restrictCartier_exists hn i hH.1
  obtain ⟨f,hf,h⟩ := J.families X hx Q _ (cartier_add hc hH.2.1) hz
  refine ⟨I,f,hf,fun x hx E he => ?_,fun hconst => ?_⟩
  · obtain ⟨A,hA⟩ := firstClass Q hc hx
    exact takesOfOpen J.P hn (h x hx _ (firstTwist Q hn hA hH))
      (restrict_add (openRestriction Q hx hA he) hI)
  · obtain ⟨p,hp⟩ := closedPoints_nonempty X.S
    obtain ⟨A,hA⟩ := firstClass Q hc hp
    refine ⟨A,fun x hx => ?_⟩
    obtain ⟨E,hE⟩ := firstClass Q hc hx
    have ha := h p hp _ (firstTwist Q hn hA hH)
    rw [hconst p x] at ha
    have hl := firstLinear J.P (NR.closedImage f hf x hx) ha (h x hx _ (firstTwist Q hn hE hH))
    have he : LinEq A E := by simpa [LinEq] using hl
    obtain ⟨j,hj,hj',h⟩ := hE
    exact ⟨j,hj,hj',transfer h he⟩

theorem rigid [Uncountable k] (hs : Regular C) (hd : topologicalKrullDim C.S = 1)
    (hp : IsHProjective C.toSpec) (J : Jacobian C) (i : T.S ⟶ C.S) [IsOpenImmersion i]
    (hx : IsNormal X.S) (Q : Product X C) (D : Divisor Q.W) (hc : Cartier D)
    (O : X.S.Opens) (ho : (O : Set X.S).Nonempty) (E : Divisor T)
    (h : ∀ x ∈ O, IsClosed ({x} : Set X.S) → Takes Q D i x E) :
    ∀ x : X.S, IsClosed ({x} : Set X.S) → Takes Q D i x E := by
  have hn := Completion.normalOfRegular hs
  obtain ⟨I,f,hf,hc,hu⟩ := classify hs hd hp J i hx Q D hc
  have hconst : ∀ x y, f x = f y := by
    apply constantOnOpen f hf O ho
    apply (countable i hn J (E + I)).mono
    rintro _ ⟨x,⟨ho,hx⟩,rfl⟩
    exact ⟨NR.closedImage f hf x hx,hc x hx _ (h x ho hx)⟩
  have := varietyFiniteType X
  have := LocallyOfFiniteType.jacobsonSpace X.toSpec
  obtain ⟨y,hy,hcl⟩ := nonempty_inter_closedPoints ho O.isOpen.isLocallyClosed
  obtain ⟨A,hA⟩ := hu hconst
  have he := openRestriction Q hcl (hA y hcl) (h y hy hcl)
  exact fun x hx => takesOfOpen Q hn (hA x hx) he

theorem pullOnOpen (Q : Product X C) (P : Product Y C) (i : T.S ⟶ C.S)
    (f : X.S ⟶ Y.S) (hf : f ≫ Y.toSpec = X.toSpec)
    (D : Divisor P.W) (hc : Cartier D) :
    ∃ B : Divisor Q.W, Cartier B ∧ ∀ x : X.S, IsClosed ({x} : Set X.S) → ∀ E,
      Takes P D i (f x) E ↔ Takes Q B i x E := by
  have h : (Q.fst ≫ f) ≫ Y.toSpec = Q.snd ≫ C.toSpec := by
    rw [Category.assoc,hf,Q.square.w]
  let u := P.square.lift _ _ h
  have hu : u ≫ P.fst = Q.fst ≫ f := P.square.lift_fst _ _ _
  have hv : u ≫ P.snd = Q.snd := P.square.lift_snd _ _ _
  obtain ⟨B,hB⟩ := restrictCartier_exists P.normal u hc
  refine ⟨B,hB.2.1,fun x hx E => ⟨fun h => ?_,fun h => ?_⟩⟩
  · obtain ⟨j,hj,hx'⟩ := Q.firstSection x hx
    have he : (i ≫ j) ≫ Q.snd = i := by rw [Category.assoc,hj,Category.comp_id]
    refine ⟨i ≫ j,he,fun t => hx' (i t),restrictCartierThrough P.normal hB
      (restriction P (NR.closedImage f hf x hx) ?_ ?_ h)⟩
    · rw [Category.assoc,hv,he]
    · intro t
      rw [Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,hu,Scheme.Hom.comp_apply]
      exact congrArg f (hx' (i t))
  · obtain ⟨j,hj,hx',hE⟩ := h
    refine ⟨j ≫ u,by rw [Category.assoc,hv,hj],fun t => ?_,along P.normal Q.normal hB hE⟩
    rw [Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,hu,Scheme.Hom.comp_apply,hx']

theorem extend (hx : IsNormal X.S) (P : Product X T) (D : Divisor P.W) (hc : Cartier D)
    (i : T.S ⟶ C.S) [IsOpenImmersion i] (hi : i ≫ C.toSpec = T.toSpec)
    (hs : Regular C) (ht : Regular T) (hy : Regular Y) (a : Y.S ⟶ X.S)
    (ha : a ≫ X.toSpec = Y.toSpec) :
    ∃ (Q : Product Y C) (F : Divisor Q.W), Cartier F ∧
      (∀ y : Y.S, IsClosed ({y} : Set Y.S) → ∀ E,
        P.atFirst D (a y) E → Takes Q F i y E) ∧
      (∀ t : T.S, IsClosed ({t} : Set T.S) → ∀ A M,
        P.atSecond D t A → RestrictsCartier a A M → Q.atSecond F (i t) M) := by
  have hn := Completion.normalOfRegular hy
  obtain ⟨Q⟩ := Product.exists_product hn (Completion.normalOfRegular hs)
  obtain ⟨R⟩ := Product.exists_product hn (Completion.normalOfRegular ht)
  have he : (R.fst ≫ a) ≫ X.toSpec = R.snd ≫ T.toSpec := by
    rw [Category.assoc,ha,R.square.w]
  let u := P.square.lift _ _ he
  have hu : u ≫ P.fst = R.fst ≫ a := P.square.lift_fst _ _ _
  have hu' : u ≫ P.snd = R.snd := P.square.lift_snd _ _ _
  obtain ⟨v,hv,hv₁,hv₂⟩ := openChange Q R i hi
  obtain ⟨G,hG⟩ := restrictCartier_exists P.normal u hc
  obtain ⟨F,hF⟩ := extendCartier v Q.normal (productRegular Q hy hs) hG.2.1
  refine ⟨Q,F,hF.1,fun y hy E h => ?_,fun t ht A M h hm => ?_⟩
  · obtain ⟨j,hj,hy'⟩ := R.firstSection y hy
    have hr : RestrictsCartier j G E := by
      apply restrictCartierThrough P.normal hG
      exact firstRestriction P (NR.closedImage a ha y hy)
        (by rw [Category.assoc,hu',hj]) (fun t => by
          rw [Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,hu,Scheme.Hom.comp_apply,hy']) h
    refine ⟨j ≫ v,by rw [Category.assoc,hv₂,← Category.assoc,hj,Category.id_comp],
      fun t => ?_,along Q.normal R.normal hF hr⟩
    rw [Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,hv₁,hy']
  · obtain ⟨j,hj,ht'⟩ := R.secondSection t ht
    obtain ⟨l,hl,htl,hA⟩ := h
    have he : j ≫ u = a ≫ l := by
      refine overUnique P.swap ht (p := a) ?_ ?_ ?_ ?_
      · change (j ≫ u) ≫ P.fst = a
        rw [Category.assoc,hu,← Category.assoc,hj,Category.id_comp]
      · intro y
        change P.snd ((j ≫ u) y) = t
        rw [Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,hu',ht']
      · change (a ≫ l) ≫ P.fst = a
        rw [Category.assoc,hl,Category.comp_id]
      · exact fun y => htl (a y)
    have hr : RestrictsCartier j G M :=
      restrictCartierThrough P.normal hG (by rw [he]; exact along P.normal hx hA hm)
    refine ⟨j ≫ v,by rw [Category.assoc,hv₁,hj],fun y => ?_,along Q.normal R.normal hF hr⟩
    rw [Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,hv₂,Scheme.Hom.comp_apply,ht']

end BCHM.NR.Family
end
