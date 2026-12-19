module

public import BCHM.Session3.GMainAssembly
import BCHM.Session2.ComparisonReturn
import BCHM.Induction
import BCHM.Session3.GenericAll
import BCHM.Session3.GroundAll
import BCHM.Systems
import BCHM.Session1.SystemsResolution
import BCHM.Session4.ExDimension

/-! Interfaces for the simultaneous induction. This file is downstream
of Graphs because the existing ComparisonReturn and Systems imports
already depend on that file. The assembled proofs use those interfaces
only in the indicated dimensions. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
universe u

namespace BCHM.Graphs
variable {k : Type u} [Field k] [IsAlgClosed k] {p n l : ℕ} [CharP k p]
  {X W T U : Variety k}

theorem single_fan (hp : p.Prime) (ρ : ℚ) : Session3.Zero.SingleFan k p n ρ := by
  intro X V hd hn e D hr _ pos off C
  have h := hd.2
  rw [e] at h
  have hnp : n < p := by exact_mod_cast h
  have h5 := hd.1
  exact Comparison.singleFG hp e (byDimension p (n-1) hp (by omega)) hd hn D hr pos off C

theorem finite_chart (hp : p.Prime) : Session3.PencilStep.FiniteChart k p n := by
  intro X W e hd hn D C J hr hc B hb h
  have hdim := hd.2
  rw [e] at hdim
  have hnp : n < p := by exact_mod_cast hdim
  have h5 := hd.1
  exact Comparison.finiteChart hp e (byDimension p (n-1) hp (by omega)) hd hn hr hc B hb h

theorem comparisons_with_lower (hp : p.Prime) (ih : 3 ≤ n → Through.{u} p (n-1)) :
    Comparisons k p n :=
  comparisons_of_chart hp ih (fun ρ _ => single_fan hp ρ) (finite_chart hp)

theorem systems_below (hp : p.Prime) : LowerSystems k p l := by
  refine ⟨fun d _ r => Bounded.systemThresholdACC p d r hp,
    fun d _ r => Bounded.systemThresholdBound p d r hp,?_,
    Bounded.pointDenominators p l hp⟩
  intro X _ L Θ h r M v hv ht
  obtain ⟨n,A,hn,hA,_,hlc,_⟩ := Bounded.averageList hp h M
    (fun _ : Fin 1 => v) (fun _ => hv) (fun _ => ht) 0
  exact ⟨n,A,hn,hA,hlc 0⟩

/-- At the generic point of an arbitrary smooth base, the induction
on larger bases discharges the relative hypothesis. All lower-dimensional
programs in the comparison are supplied at the same bound. -/
theorem floors_of_through (hp : p.Prime) (hd : InRange p X)
    (hn : topologicalKrullDim X.S = n) (ih : Through.{u} p (n-1)) (a : Modification X W)
    (S : Prime X) (K B : Divisor X) (h : NegativeFloor a K S B)
    (f : W.S ⟶ U.S) (hf : f ≫ U.toSpec = W.toSpec)
    (hs : Regular U) (hdom : DenseRange f) :
    (∃ V : U.S.Opens, (V : Set U.S).Nonempty ∧ FlipOn a K (S.divisor+B) (f ⁻¹ᵁ V)) ∧
      (IsIso U.toSpec → FlipExists a K (S.divisor+B)) :=
  Generic.generic_floors hp hd hn (comparisons_with_lower hp (fun _ => ih))
    (systems_below hp) a S K B h f hf hs hdom

theorem chart_flip_with_lower (hp : p.Prime) (hd : InRange p T) (hk : LargeConstants k)
    (hn : topologicalKrullDim T.S = n) (ih : 3 ≤ n → Through.{u} p (n-1))
    (large : LargerBases k n 0) (Z : Chart T) :
    FlipExists Z.a Z.K Z.S.divisor :=
  chart_flip_of_comparison hp hd hk hn ih (comparisons_with_lower hp ih) large
    (fun _ => systems_below hp) Z

theorem exceptional_endpoint_of_through (hp : p.Prime) (hd : InRange p X)
    (hn : topologicalKrullDim X.S = n) (ih : Through.{u} p (n-1)) (a : Modification X W)
    (hw : IsNormal W.S) (hx : Regular X) (K B : Divisor X)
    (hb : Dlt K B) (hr : RationalDiv B) {r : ℕ} (E : Fin r → Prime X)
    (hE : Enumerates a E) (he : ∀ i, B (E i) = 1) (hs : Spanning a E)
    (ha : AmpleFraction a.f B) :
    ∃ (φ : BirationalContraction a.f) (L G : Divisor φ.Y), QFactorial φ.Y ∧
      TransformsTo φ K L ∧ TransformsTo φ B G ∧ Dlt L G ∧
      Negative φ (K+B) (L+G) ∧ Nef φ.ρ (L+G) :=
  exceptional_endpoint_of_fan hp hd a hw hx K B hb hr E hE he hs ha hn ih
    (fun _ _ => single_fan hp _)

theorem bare_transition_of_through (hp : p.Prime) (hd : InRange p X)
    (hn : topologicalKrullDim X.S = n) (ih : Through.{u} p (n-1))
    (a : Modification X W) (hW : IsAffine W.S) (K B : Divisor X) (S : Prime X)
    (h : NegativeFloor a K S B) (D : Prime W) (hD : a.f S.val = D.val)
    (hf : ¬ FlipExists a K (S.divisor+B)) (F : Finset X.F)
    (hF : (F : Set X.F) ⊆ Complement a D) :
    ∃ Z : Chart X, Z.Failed ∧ (F : Set X.F) ⊆ Z.A ∧
      ∃ s ∈ Complement a D, s ≠ 0 ∧ s ∈ Z.A ∧ s⁻¹ ∈ Z.A ∧
        Z.C = Invert (Complement a D) s := by
  have c : Comparisons k p n := comparisons_with_lower hp (fun _ => ih)
  exact bare_transition_of_comparison hp (c.atDim hn) hd a hW K B S h D hD hf F hF

theorem larger_of_through (hp : p.Prime) (hd : InRange p T)
    (hn : topologicalKrullDim T.S = n) (ih : Through.{u} p (n-1)) :
    LargerBases k n 0 := by
  intro X W U a S K B hx _ hs h f hf hdom
  have hr : InRange p X := ⟨hd.1,(hx.trans hn.symm).trans_lt hd.2⟩
  exact (floors_of_through hp hr hx ih a S K B h f hf hs hdom).1

theorem marked_transition_of_through (hp : p.Prime) (hd : InRange p T)
    (hn : topologicalKrullDim T.S = n) (ih : Through.{u} p (n-1)) (Z : Chart T)
    (hf : Z.Failed) (χ : T.F → k) (hc : BadCharacter Z χ)
    (F : Finset T.F) (hF : (F : Set T.F) ⊆ Z.C) (B : Marks Z)
    (I : Finset T.F) (hi : I.Nonempty) (hz : 0 ∉ I) (hm : (I : Set T.F) ⊆ Z.m)
    (t : ℚ) (ht : 0 < t) (h : Positive Z B.val I t) :
    ∃ Y : Chart T, Y.Failed ∧ Transition Z Y ∧ MarkedPair Y B I t ∧
      (∀ f ∈ F, f ∈ Y.A ∧ f - scalar T (χ f) ∈ Y.m) ∧
      0 < idealOrder I Y.v ∧ B.val Y.v + (t:ℝ) * idealOrder I Y.v < Y.q := by
  have c : Comparisons k p n := comparisons_with_lower hp (fun _ => ih)
  exact marked_transition_of_comparison hp (c.atDim hn) hd hn ih
    (larger_of_through hp hd hn ih) Z hf χ hc F hF B I hi hz hm t ht h

theorem residual_sequence_of_through (hp : p.Prime) (hd : InRange p T)
    (hn : topologicalKrullDim T.S = n) (ih : Through.{u} p (n-1))
    (hk : LargeConstants k) (Z : Chart T) (hf : Z.Failed) :
    ∃ (Y : Chart T) (M : Variety k) (a : Modification M Y.W) (J : Prime M)
      (Θ : Divisor M) (H : ResidualData J Θ (Complement a Y.D)),
      Descendant Z Y ∧ Regular M ∧ SmoothPrime J ∧
      (∀ f ∈ Complement a Y.D, ∃ t : k,
        f = scalar M t ∨ 0 < primeWeight J Θ (f - scalar M t)) ∧
      ∀ w q l, SameResidue (Complement a Y.D) (primeWeight J Θ) w →
        Scores J Θ w q l → 0 < q → (∀ i, q ≤ evaluate (H.rows i) w) →
        Proportional w (primeWeight J Θ) := by
  exact (hf (chart_flip_with_lower hp hd hk hn (fun _ => ih)
    (larger_of_through hp hd hn ih) Z)).elim

/-- The global floor statement follows from the program in smaller
dimensions and the descent on the dimension of the base over large
constant fields. The algebraic extension does not change the total
dimension used in the comparisons. -/
theorem floors_with_lower (hp : p.Prime) (hd : InRange p X)
    (hn : topologicalKrullDim X.S = n) (ih : 3 ≤ n → Through.{u} p (n-1))
    (larger : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] [CharP Ω p],
      LargeConstants Ω → LargerBases Ω n 0)
    (a : Modification X W) (S : Prime X) (K B : Divisor X)
    (h : NegativeFloor a K S B) (f : W.S ⟶ U.S) (hf : f ≫ U.toSpec = W.toSpec)
    (hdom : DenseRange f) :
    (∃ V : U.S.Opens, (V : Set U.S).Nonempty ∧ FlipOn a K (S.divisor+B) (f ⁻¹ᵁ V)) ∧
    (IsIso U.toSpec → FlipExists a K (S.divisor+B)) := by
  have h3 : 3 ≤ n := by
    have h' := h.dim_three
    rw [hn] at h'
    exact_mod_cast h'
  refine floors_of_large hp ?_ ?_ hd a S K B h f hf hdom
  · intro Ω _ _ _ hk
    rw [hn]
    have c : Comparisons Ω p n := comparisons_with_lower hp ih
    refine ⟨(comparison_inputs hp c (by exact_mod_cast h3)).1, prime_flips_of_affine ?_⟩
    apply affine_floor_of_comparison hp c
    intro Y e hr Z
    exact chart_flip_with_lower hp hr hk e ih (larger Ω hk) Z
  · intro Y V e hr
    have hy := e.trans hn
    exact rankOneDescentOf (lengthOn_of_through hp hr hy (ih h3))
      (generationOn_of_through hp hr hy (ih h3))

/-- For total dimension at most three the larger-base input is
discharged by the relative dimension estimate. -/
theorem floors_through_three (hp : p.Prime) (hd : InRange p X)
    (hn : topologicalKrullDim X.S = n) (hn' : n ≤ 3)
    (ih : 3 ≤ n → Through.{u} p (n-1))
    (a : Modification X W) (S : Prime X) (K B : Divisor X)
    (h : NegativeFloor a K S B) (f : W.S ⟶ U.S) (hf : f ≫ U.toSpec = W.toSpec)
    (hdom : DenseRange f) :
    (∃ V : U.S.Opens, (V : Set U.S).Nonempty ∧ FlipOn a K (S.divisor+B) (f ⁻¹ᵁ V)) ∧
    (IsIso U.toSpec → FlipExists a K (S.divisor+B)) :=
  floors_with_lower hp hd hn ih (fun _ _ _ _ _ => larger_bases_of_low (by omega))
    a S K B h f hf hdom

end BCHM.Graphs
end
