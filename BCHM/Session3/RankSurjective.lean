module
public import BCHM.Session3.RankInequality
import BCHM.Session2.FoundationsFormula
import BCHM.Session1.FrameRelations
import Mathlib.Tactic.Linarith

/-! Every numerical divisor class after extending an algebraically closed
field is represented by a divisor over the original field. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.Ample Stacks.RelativeAmple Stacks.RelativeVeryAmple
open Stacks.AmpleLocallyClosed (pullbackModule)
open scoped Classical
universe u
namespace BCHM.Session3.Rank
open Session1 Foundations.Rational
variable {k K : Type u} [Field k] [Field K] [IsAlgClosed k] [IsAlgClosed K]
  {X W : Variety k} {Y Z : Variety K} {π : X.S ⟶ W.S} {ρ : Y.S ⟶ Z.S}
  {e : k →+* K} {i : Y.S ⟶ X.S} {L : Y.S.Modules}

attribute [local instance] LineStage.finite

set_option maxHeartbeats 1000000 in
theorem match_degree (hopen : FibreOpen.{u}) (hx : IsNormal X.S)
    (hy : IsNormal Y.S) (hπ : ProjectiveOver π)
    (j : Z.S ⟶ W.S)
    (hi : IsPullback i Y.toSpec X.toSpec (Spec.map (CommRingCat.ofHom e)))
    (hj : IsPullback j Z.toSpec W.toSpec (Spec.map (CommRingCat.ofHom e)))
    (he : i ≫ π = ρ ≫ j) (hp : ProjectiveOver ρ)
    (B : ScalarDivisors i hx hy) (R : LineStage e i L)
    (M : R.V.Modules) [IsInvertibleModule R.V M] (x : closedPoints R.T)
    {D : Divisor X} {P : Divisor Y} (hd : Cartier D) (hP : Cartier P)
    (u : pullbackModule (sectionAt R.square x) M ≅ sheaf hx D)
    (w : pullbackModule R.a M ≅ sheaf hy P) (C : Curve Y) (hc : C.Vertical ρ) :
    degree C P = degree C (B.F D) := by
  refine le_antisymm (upper_degree hopen hx hy hπ j hi hj he hp B R M x hd hP u w C hc) ?_
  have h₀ := Foundations.Rational.zero_cartier X
  have := inv_sheaf hx h₀
  have : IsInvertibleModule R.V (pullbackModule R.p (sheaf hx 0)) :=
    Stacks.InvertiblePullback.isInvertibleModule_pullback R.p (sheaf hx 0)
  obtain ⟨N,hN,⟨v⟩⟩ := complement_exists M (pullbackModule R.p (sheaf hx 0))
  obtain ⟨z⟩ := B.iso _ h₀
  have hF := B.cartier _ h₀
  let u' := split_iso _ hx hd h₀ v u (on_section _ (sectionAt_fst R.square x) _)
  let w' := split_iso _ hy hP hF v w (from_stage R z)
  have hle := upper_degree hopen hx hy hπ j hi hj he hp B R N x
    (cartier_add h₀ (cartier_neg hd)) (cartier_add hF (cartier_neg hP)) u' w' C hc
  rw [map_add,map_neg,minus_degree hy C hP hF,minus_degree hy C (B.cartier _ hd) hF] at hle
  linarith

set_option maxHeartbeats 600000 in
theorem match_cartier (hopen : FibreOpen.{u}) (hx : IsNormal X.S)
    (hy : IsNormal Y.S) (hπ : ProjectiveOver π)
    (j : Z.S ⟶ W.S)
    (hi : IsPullback i Y.toSpec X.toSpec (Spec.map (CommRingCat.ofHom e)))
    (hj : IsPullback j Z.toSpec W.toSpec (Spec.map (CommRingCat.ofHom e)))
    (he : i ≫ π = ρ ≫ j) (hp : ProjectiveOver ρ)
    (B : ScalarDivisors i hx hy)
    (desc : ∀ M : Y.S.Modules, IsInvertibleModule Y.S M → Nonempty (LineStage e i M))
    {P : Divisor Y} (hP : Cartier P) :
    ∃ D : Divisor X, Cartier D ∧ ∀ C : Curve Y, C.Vertical ρ → degree C P = degree C (B.F D) := by
  obtain ⟨R⟩ := desc _ (inv_sheaf hy hP)
  have hft : LocallyOfFiniteType R.d := R.finite
  have := R.irreducible
  have := R.line
  have := LocallyOfFiniteType.jacobsonSpace R.d
  obtain ⟨y,_,hy'⟩ := nonempty_inter_closedPoints (Set.univ_nonempty (α := R.T))
    isOpen_univ.isLocallyClosed
  let x : closedPoints R.T := ⟨y,hy'⟩
  let M := pullbackModule (sectionAt R.square x) R.M
  have : Stacks.SheafOfModules.IsInvertible X.S.sheaf.obj X.S.ringCatSheaf.property M :=
    stacksIsInvertible _ M
  obtain ⟨D,hd,⟨u⟩⟩ := divisor_of_invertible hx M
  exact ⟨D,hd,match_degree hopen hx hy hπ j hi hj he hp B R R.M x hd hP u R.iso⟩

theorem match_real (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (B : ScalarDivisors i hx hy)
    (h : ∀ {P : Divisor Y}, Cartier P → ∃ D : Divisor X,
      Cartier D ∧ ∀ C : Curve Y, C.Vertical ρ → degree C P = degree C (B.F D))
    {P : Divisor Y} (hP : RCartier P) :
    ∃ D : Divisor X, RCartier D ∧ NumEq ρ P (B.F D) := by
  obtain ⟨n,c,M,hm,rfl⟩ := hP
  choose D hd he using fun i => h (hm i)
  let U := ∑ i, c i • D i
  have hc : RCartier U := ⟨n,c,D,hd,rfl⟩
  have h₁ : RCartier (∑ i, c i • M i) := ⟨n,c,M,hm,rfl⟩
  have h₂ : RCartier (B.F U) :=
    ⟨n,c,fun i => B.F (D i),fun i => B.cartier _ (hd i),by simp [U]⟩
  refine ⟨U,hc,realSub h₁ h₂,fun C hv => ?_⟩
  have heq : degree C (∑ i, c i • M i) = degree C (B.F U) := by
    unfold U
    rw [map_sum]
    simp only [map_smul]
    rw [degree_sum hy C _ _ (fun i => realSmul (realCartier (hm i)) _),
      degree_sum hy C _ _ (fun i => realSmul (realCartier (B.cartier _ (hd i))) _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [degree_smul hy C (realCartier (hm i)),he i C hv,
      degree_smul hy C (realCartier (B.cartier _ (hd i)))]
  simpa only [neg_one_smul,← sub_eq_add_neg,heq,neg_one_mul,add_neg_cancel,sub_self] using
    linearDegree hy C _ _ (-1) h₁ h₂

end BCHM.Session3.Rank
end
