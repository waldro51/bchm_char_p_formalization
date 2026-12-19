module

public import BCHM.Session5.FamilySpecialize
import BCHM.Session5.DimCurve
import BCHM.Session1.FrameRelations
import BCHM.Session1.BBRestriction

/-! Triviality of the endpoint difference. See-saw is needed only on
the regular locus. Equality there suffices since the source is normal. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NR.Family
open Completion NV Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X C T Y : Variety k}

theorem endpoint (hy : IsNormal Y.S) (hc : IsNormal C.S) (Q : Product Y C)
    (D : Divisor Q.W) (hd : Cartier D) (A : Divisor C)
    (ha : ∀ x : Y.S, IsClosed ({x} : Set Y.S) → Q.atFirst D x A)
    (saw : ∀ F, Cartier F → (∀ x : Y.S, IsClosed ({x} : Set Y.S) → Q.atFirst F x 0) →
      ∃ G, RestrictsCartier Q.fst G F) :
    ∃ M : Divisor Y, ∀ t E, Q.atSecond D t E → LinEq M E := by
  obtain ⟨x,hx⟩ := closedPoints_nonempty Y.S
  obtain ⟨_,_,_,h⟩ := ha x hx
  obtain ⟨H,hH⟩ := restrictCartier_exists hc Q.snd h.2.1
  have h0 (x : Y.S) (hx : IsClosed ({x} : Set Y.S)) : Q.atFirst (D + -H) x 0 := by
    simpa using firstTwist Q hc (ha x hx) (restrict_neg hH)
  obtain ⟨M,hM⟩ := saw _ (cartier_add hd (cartier_neg hH.2.1)) h0
  refine ⟨M,fun t E he => ?_⟩
  obtain ⟨j,hj,hj',hr⟩ := he
  have hh : RestrictsCartier j H 0 := restrictCartierThrough hc hH
    (Completion.constant _ hH.1 (fun x y => (hj' x).trans (hj' y).symm))
  have he := along hy Q.normal hM (restrict_add hr (restrict_neg hh))
  rw [hj,neg_zero,add_zero] at he
  exact linear hy (Dimension.CurveTheory.identityRestriction _ hM.1) he

theorem trivial [Uncountable k] (hn : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (A B : Divisor X) (h : CurveEquiv A B)
    (jac : ∀ C : Variety k, Regular C → topologicalKrullDim C.S = 1 →
      IsHProjective C.toSpec → Nonempty (Jacobian C))
    (hconst : ∀ (C : Variety k), Regular C → topologicalKrullDim C.S = 1 →
      IsHProjective C.toSpec → ∀ (J : Jacobian C) (W : Variety k) (a : Modification W X)
        (g : W.S ⟶ J.J.S), g ≫ J.J.toSpec = W.toSpec →
      (∀ x : X.S, IsClosed ({x} : Set X.S) →
        (g '' {w : W.S | a.f w = x ∧ IsClosed ({w} : Set W.S)}).Countable) →
      ∀ w w', g w = g w')
    (saw : ∀ (Y : Variety k), IsNormal Y.S → ∀ (C : Variety k), Regular C →
      topologicalKrullDim C.S = 1 → IsHProjective C.toSpec → ∀ (Q : Product Y C) (F : Divisor Q.W),
      Cartier F → (∀ x : Y.S, IsClosed ({x} : Set Y.S) → Q.atFirst F x 0) →
      ∃ G, RestrictsCartier Q.fst G F) : LinEq A B := by
  obtain ⟨T,P,D,s,t,ht,hT,hD,hs,ht',hA,hB⟩ := h
  obtain ⟨C,i,hc,hd,hpc,hi,hik⟩ := compactCurve ht hT
  obtain ⟨J⟩ := jac C hc hd hpc
  obtain ⟨U,hu,hy,hbig⟩ := regularOpen hn
  let Y := openPart X U hu
  let l : Y.S ⟶ X.S := U.ι
  have : IsOpenImmersion l := inferInstanceAs (IsOpenImmersion U.ι)
  have hn' := Completion.normalOfRegular hy
  obtain ⟨Q,F,hF,h₁,h₂⟩ := Family.extend hn P D hD i hik hc ht hy l rfl
  obtain ⟨I,f,hf,hcl,huni⟩ := classify hc hd hpc J i hn' Q F hF
  have h (y : U.toScheme) (hc : IsClosed ({y} : Set U.toScheme)) :
      Agrees P D J i I (U.ι y) (f y) :=
    fun E hE => hcl y hc E (h₁ y hc E hE)
  obtain ⟨W,a,g,j,hg,hj,hg'⟩ := countableGraph hn hp P D hD ht hc hd hpc J i hik I U hu f hf h
  have hgc := hconst C hc hd hpc J W a g hg hg'
  obtain ⟨E,hE⟩ := huni (fun x y => by rw [← hj]; exact hgc (j x) (j y))
  obtain ⟨M,hM⟩ := endpoint hn' (Completion.normalOfRegular hc) Q F hF E hE
    (saw Y hn' C hc hd hpc Q)
  have hres (p : T.S) (hp : IsClosed ({p} : Set T.S))
      (L : Divisor X) (hL : P.atSecond D p L) : RestrictsCartier l L M := by
    obtain ⟨u,hu,hu',h⟩ := hL
    obtain ⟨N,hN⟩ := restrictCartier_exists hn l h.2.1
    exact transfer hN (hM _ _ (h₂ p hp L N ⟨u,hu,hu',h⟩ hN))
  exact linearOnBig l hn hbig (hres s hs A hA) (hres t ht' B hB)

end BCHM.NR.Family
end
