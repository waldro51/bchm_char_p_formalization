module

public import BCHM.Session5.FamilyClasses
import BCHM.Session1.FrameRelations
import BCHM.Session5.MovStrict
import Mathlib.Tactic.Abel

/-! Specialize the comparison to all graph points by passing a normal
curve through a given point and the good open. The comparison family
on this curve has countably many classes on the open, hence only one. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NR.Family
open Completion NV Session1
variable {k : Type u} [Field k] [IsAlgClosed k] [Uncountable k]
variable {X W T C Y : Variety k}

def Agrees (P : Product X T) (D : Divisor P.W) (J : Jacobian C)
    (i : T.S ⟶ C.S) (I : Divisor T) (x : X.S) (z : J.J.S) : Prop :=
  ∀ E : Divisor T, P.atFirst D x E → Takes J.P J.D i z (E + I)

theorem specialize (hn : IsNormal X.S) (P : Product X T) (D : Divisor P.W) (hc : Cartier D)
    (ht : Regular T) (hs : Regular C) (hd : topologicalKrullDim C.S = 1)
    (hp : IsHProjective C.toSpec) (J : Jacobian C) (i : T.S ⟶ C.S) [IsOpenImmersion i]
    (hi : i ≫ C.toSpec = T.toSpec) (I : Divisor T)
    (hy : Regular Y) (a : Y.S ⟶ X.S) (ha : a ≫ X.toSpec = Y.toSpec)
    (g : Y.S ⟶ J.J.S) (hg : g ≫ J.J.toSpec = Y.toSpec)
    (O : Y.S.Opens) (ho : (O : Set Y.S).Nonempty)
    (h : ∀ y ∈ O, IsClosed ({y} : Set Y.S) → Agrees P D J i I (a y) (g y)) :
    ∀ y, IsClosed ({y} : Set Y.S) → Agrees P D J i I (a y) (g y) := by
  obtain ⟨Q,F,hF,hq,_⟩ := Family.extend hn P D hc i hi hs ht hy a ha
  obtain ⟨B,hB,hb⟩ := pullOnOpen Q J.P i g hg J.D J.cartier
  have h₀ (y : Y.S) (hy : IsClosed ({y} : Set Y.S))
      {j : T.S ⟶ Q.W.S} (hj : j ≫ Q.snd = i) (hj' : ∀ t, Q.fst (j t) = y)
      (E : Divisor T) (he : P.atFirst D (a y) E) :
      RestrictsCartier j F E := restriction Q hy hj hj' (hq y hy E he)
  have he : ∀ y ∈ O, IsClosed ({y} : Set Y.S) → Takes Q (B + -F) i y I := by
    intro y ho hy
    obtain ⟨E,hE⟩ := firstClass P hc (NR.closedImage a ha y hy)
    obtain ⟨j,hj,hj',hr⟩ := (hb y hy _).mp (h y ho hy E hE)
    refine ⟨j,hj,hj',?_⟩
    have hsum := restrict_add hr (restrict_neg (h₀ y hy hj hj' E hE))
    rwa [show E + I + -E = I by abel] at hsum
  have hu := rigid hs hd hp J i (Completion.normalOfRegular hy) Q _
    (cartier_add hB (cartier_neg hF)) O ho I he
  intro y hy E hE
  obtain ⟨j,hj,hj',hr⟩ := hu y hy
  refine (hb y hy _).mpr ⟨j,hj,hj',?_⟩
  have hsum := restrict_add (h₀ y hy hj hj' E hE) hr
  rwa [show F + (B + -F) = B by abel] at hsum

theorem onGraph (hn : IsNormal X.S) (P : Product X T) (D : Divisor P.W) (hc : Cartier D)
    (ht : Regular T) (hs : Regular C) (hd : topologicalKrullDim C.S = 1)
    (hp : IsHProjective C.toSpec) (J : Jacobian C) (i : T.S ⟶ C.S) [IsOpenImmersion i]
    (hi : i ≫ C.toSpec = T.toSpec) (I : Divisor T)
    (hw : IsHProjective W.toSpec) (a : Modification W X)
    (g : W.S ⟶ J.J.S) (hg : g ≫ J.J.toSpec = W.toSpec)
    (O : W.S.Opens) (ho : (O : Set W.S).Nonempty)
    (h : ∀ w ∈ O, IsClosed ({w} : Set W.S) → Agrees P D J i I (a.f w) (g w)) :
    ∀ w, IsClosed ({w} : Set W.S) → Agrees P D J i I (a.f w) (g w) := by
  intro w hw'
  by_cases hwo : w ∈ O
  · exact h w hwo hw'
  have := varietyFiniteType W
  have := LocallyOfFiniteType.jacobsonSpace W.toSpec
  obtain ⟨p,hp',hpc⟩ := nonempty_inter_closedPoints ho O.isOpen.isLocallyClosed
  obtain ⟨R,hr,⟨q,hq⟩⟩ := throughPair W hw hw' hpc (fun e => hwo (e.symm ▸ hp'))
  have hne : ((R.f ⁻¹ᵁ O) : Set R.T.S).Nonempty := ⟨q,show R.f q ∈ O from hq.symm ▸ hp'⟩
  have hu := specialize hn P D hc ht hs hd hp J i hi I (regularCurve R.normal R.dim)
    (R.f ≫ a.f) (by rw [Category.assoc,a.projective.2,R.overK])
    (R.f ≫ g) (by rw [Category.assoc,hg,R.overK]) _ hne
    (fun y hy hc => h (R.f y) hy (NR.closedImage R.f R.overK y hc))
  have := varietyFiniteType R.T
  have := LocallyOfFiniteType.jacobsonSpace R.T.toSpec
  obtain ⟨y,hy,hyc⟩ := nonempty_inter_closedPoints
    (Z := R.f ⁻¹' {w}) (by obtain ⟨y,hy⟩ := hr; exact ⟨y,hy⟩)
    (hw'.preimage R.f.continuous).isLocallyClosed
  change R.f y = w at hy
  have hv := hu y hyc
  rwa [Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,hy] at hv

theorem countableGraph (hn : IsNormal X.S) (hx : IsHProjective X.toSpec)
    (P : Product X T) (D : Divisor P.W) (hc : Cartier D)
    (ht : Regular T) (hs : Regular C) (hd : topologicalKrullDim C.S = 1)
    (hp : IsHProjective C.toSpec) (J : Jacobian C) (i : T.S ⟶ C.S) [IsOpenImmersion i]
    (hi : i ≫ C.toSpec = T.toSpec) (I : Divisor T)
    (U : X.S.Opens) (hu : (U : Set X.S).Nonempty)
    (f : U.toScheme ⟶ J.J.S) (hf : f ≫ J.J.toSpec = U.ι ≫ X.toSpec)
    (h : ∀ y : U.toScheme, IsClosed ({y} : Set U.toScheme) →
      Agrees P D J i I (U.ι y) (f y)) :
    ∃ (W : Variety k) (a : Modification W X) (g : W.S ⟶ J.J.S) (j : U.toScheme ⟶ W.S),
      g ≫ J.J.toSpec = W.toSpec ∧ j ≫ g = f ∧
      ∀ x : X.S, IsClosed ({x} : Set X.S) →
       (g '' {w : W.S | a.f w = x ∧ IsClosed ({w} : Set W.S)}).Countable := by
  obtain ⟨W,a,g,j,hg,hj,hf',hj'⟩ := Family.graph U hu f hf J.projective
  have hw : IsHProjective W.toSpec := by
    rw [← a.projective.2]
    exact IsProjectiveMorphism.comp a.projective.1 hx
  have ho : ((a.f ⁻¹ᵁ U) : Set W.S).Nonempty := by
    let y : U.toScheme := ⟨hu.choose,hu.choose_spec⟩
    exact ⟨j y,hj'.le (Set.mem_range_self y)⟩
  have hh (w : W.S) (hm : w ∈ a.f ⁻¹ᵁ U) (hc : IsClosed ({w} : Set W.S)) :
      Agrees P D J i I (a.f w) (g w) := by
    obtain ⟨y,rfl⟩ := hj'.ge hm
    have hcy : IsClosed ({y} : Set U.toScheme) := by
      have h' := (NR.closedImage a.f a.projective.2 _ hc)
      rw [← Scheme.Hom.comp_apply,hj] at h'
      have e : U.ι ⁻¹' {U.ι y} = {y} := Set.ext fun _ => U.ι.isOpenEmbedding.injective.eq_iff
      rw [← e]
      exact h'.preimage U.ι.continuous
    rw [← Scheme.Hom.comp_apply,hj,← Scheme.Hom.comp_apply,hf']
    exact h y hcy
  have hu' := onGraph hn P D hc ht hs hd hp J i hi I hw a g hg _ ho hh
  refine ⟨W,a,g,j,hg,hf',fun x hx => ?_⟩
  obtain ⟨E,hE⟩ := firstClass P hc hx
  apply (countable i (Completion.normalOfRegular hs) J (E + I)).mono
  rintro _ ⟨w,⟨hw,hc⟩,rfl⟩
  exact ⟨NR.closedImage g hg w hc,hu' w hc _ (hw.symm ▸ hE)⟩

end BCHM.NR.Family
end
