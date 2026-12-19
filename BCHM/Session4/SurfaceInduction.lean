module

public import BCHM.Session4.SurfaceStep
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Applications
open NV.Increment
variable {k : Type u} [Field k] [IsAlgClosed k] {X : Variety k}

/-- Successively normalize prime members through the current lifted curve.
At each step the degree multiplier is that of the chosen member. -/
theorem bySuccessiveCuts {p : ℕ} [CharP k p] (hp : p.Prime)
    (cut : ∀ (Z : Variety k), IsNormal Z.S → IsHProjective Z.toSpec →
      3 ≤ topologicalKrullDim Z.S → ∀ (H : Divisor Z), Cartier H → AbsAmple H →
      ∀ C : Curve Z, ∃ (P : Prime Z) (m : ℕ), 0 < m ∧
        LinEq P.divisor (m • H) ∧ Set.range C.f ⊆ P.locus)
    (hx : IsNormal X.S) (hpr : IsHProjective X.toSpec)
    {n : ℕ} (I : IntersectionForm X (n+2)) (H : Divisor X) (hh : Cartier H)
    (ha : AbsAmple H) (C : Curve X) :
    ∃ (Y : Variety k) (g : Y.S ⟶ X.S) (J : IntersectionForm Y 2)
      (m : ℕ) (R : Curve Y),
      IsNormal Y.S ∧ (∀ y, IsRegularLocalRing (Y.S.presheaf.stalk y)) ∧
      IsHProjective Y.toSpec ∧ ProjectiveOver g ∧ Set.range (R.f ≫ g) = Set.range C.f ∧
      0 < m ∧ ∀ A B D E, Restricts g A D → Restricts g B E →
        J.value (Fin.cons D (fun _ => E)) = m * I.pair H A B := by
  induction n generalizing X with
  | zero => exact surfaceLift hp hx hpr I H C
  | succ n ih =>
    have hdim : 3 ≤ topologicalKrullDim X.S := by
      rw [I.dimension]
      exact_mod_cast (show 3 ≤ n.succ+2 by omega)
    obtain ⟨P,m,hm,he,hsub⟩ := cut X hx hpr hdim H hh ha C
    let M := fun Q : Prime X => (sliceExists (n := n+2) hpr I.dimension Q).some
    let N := M P
    have := X.quasiProjective.isSeparated
    have hf : ProjectiveOver N.f :=
      ⟨IsProjectiveMorphism.of_comp _ X.toSpec (by rw [N.hk]; exact N.proj),N.hk⟩
    have : AlgebraicGeometry.IsFinite N.f := N.finite
    have hsub' : Set.range C.f ⊆ Set.range N.f :=
      hsub.trans (closure_minimal (Set.singleton_subset_iff.mpr ⟨_,N.generic⟩)
        N.f.isClosedMap.isClosed_range)
    obtain ⟨T,b,_,hb,heq⟩ := NR.coverInImage hf C hsub'
    obtain ⟨G,hG,hg,hg'⟩ := pullPolarization hx N.normal hf hh ha
    obtain ⟨Y,g,J,r,R,hy,hreg,hy',hgp,hrange,hr,hJ⟩ :=
      ih N.normal N.proj N.form G hG hg T
    refine ⟨Y,g ≫ N.f,J,r*m,R,hy,hreg,hy',
      ⟨IsProjectiveMorphism.comp hgp.1 hf.1,by rw [Category.assoc,hf.2,hgp.2]⟩,
      ?_,Nat.mul_pos hr hm,?_⟩
    · rw [← Category.assoc]
      change Set.range (N.f ∘ (R.f ≫ g)) = _
      rw [Set.range_comp,hrange,← Set.range_comp]
      change Set.range (T.f ≫ N.f) = _
      rw [← heq]
      exact Function.Surjective.range_comp hb _
    intro A B D E hd he'
    obtain ⟨A',hA⟩ := takeRes hx N.f (realRes hd).1
    obtain ⟨B',hB⟩ := takeRes hx N.f (realRes he').1
    rw [hJ A' B' D E (through hx hA hd) (through hx hB he'),
      cutPairing hx hpr I M hh he hg' hA hB,Nat.cast_mul,mul_assoc]

end BCHM.Applications
end
end
