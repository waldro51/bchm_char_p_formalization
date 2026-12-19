module
public import BCHM.Session3.RankFamily
import BCHM.Session2.ResolutionComposite
import BCHM.Session1.CurveBounds
import BCHM.Session1.ProjectiveAmple
import BCHM.Session1.FrameRelations
import BCHM.Session2.FoundationsFormula
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.Tactic.Linarith

/-! Transfer a one-sided numerical bound. A fixed ample margin is enough
on each closed fibre for every power, so the normalized error goes to zero
on each vertical curve after the field extension. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open Stacks.Ample Stacks.RelativeAmple Stacks.RelativeVeryAmple
open Stacks.AmpleLocallyClosed (pullbackModule)
open Stacks.RelativeAmpleBaseChange (pullbackModuleCompIso pullbackModuleCongr)
open scoped Classical
universe u
namespace BCHM.Session3.Rank
open Session1 Foundations.Rational
variable {k K : Type u} [Field k] [Field K] [IsAlgClosed k] [IsAlgClosed K]
  {X W : Variety k} {Y Z : Variety K}
  {π : X.S ⟶ W.S} {ρ : Y.S ⟶ Z.S}
  {e : k →+* K} {i : Y.S ⟶ X.S} {L : Y.S.Modules}

attribute [local instance] LineStage.finite

theorem degree_test (hx : IsNormal X.S) (hπ : ProjectiveOver π)
    {A H : Divisor X} (ha : Cartier A) (hh : AmpleCartier π H)
    (h : ∀ C : Curve X, C.Vertical π → degree C H ≤ degree C A) :
    AmpleCartier π A := by
  have := isProper_of_isProjectiveMorphism π hπ.1
  have ham : Ample π H := ⟨0,fun _ => 1, fun _ => H,fun _ => ⟨one_pos,hh⟩,by simp⟩
  have hn : Nef π (A-H) := by
    apply (nefCurveCriterion _ hπ hx _ (realSub (realCartier ha) (realCartier hh.1))).mpr
    intro C hc
    rw [sub_eq_add_neg,minus_degree hx C hh.1 ha]
    exact sub_nonneg.mpr (h C hc)
  exact Resolution.ample_cartier _ ha (by simpa using ampleAddNef _ hπ hx _ _ ham hn)

set_option maxHeartbeats 900000 in
theorem ample_on_sections (hopen : FibreOpen.{u}) (hx : IsNormal X.S)
    (hπ : ProjectiveOver π) (R : LineStage e i L)
    (M N : R.V.Modules) [IsInvertibleModule R.V M]
    [IsInvertibleModule R.V N] (x : closedPoints R.T)
    {D H : Divisor X} (hd : Cartier D) (hh : AmpleCartier π H)
    (u : pullbackModule (sectionAt R.square x) M ≅ sheaf hx D)
    (n : ℕ) (hn : 0 < n)
    (v : tensorModules R.V (tensorPowModule R.V M (n : ℤ)) N ≅
      pullbackModule R.p (sheaf hx (H + n • D))) (y : closedPoints R.T) :
    IsRelativelyAmple π (pullbackModule (sectionAt R.square y) N) := by
  have := R.compact
  have := R.irreducible
  have := LocallyOfFiniteType.isLocallyNoetherian R.d
  have : AlgebraicGeometry.IsNoetherian R.T := {}
  let T := pullbackModule (sectionAt R.square y) M
  have : Stacks.SheafOfModules.IsInvertible X.S.sheaf.obj X.S.ringCatSheaf.property T :=
    stacksIsInvertible X.S T
  obtain ⟨E,he,⟨w⟩⟩ := divisor_of_invertible hx T
  have hg := cartier_add hh.1 (multiple_cartier D hd n)
  have ht := multiple_cartier E he n
  have ha := cartier_add hg (cartier_neg ht)
  have := inv_sheaf hx ha
  have := isInvertibleModule_tensorPowModule R.V M (n : ℤ)
  let α := split_iso _ hx ht hg v (specialize_power hx _ he w n hn)
    (on_section _ (sectionAt_fst R.square y) _)
  rw [isRelativelyAmple_congr _ _ _ α,relatively_ample hx _ hπ ha]
  apply degree_test hx hπ ha hh
  intro C hc
  have hle := compare_sections R.square hopen hx M C hh.1 (ample_degree hx hh hc)
    x y hd he u w
  rw [minus_degree hx C ht hg,scaled_degree hx C hd hh.1,degree_multiple hx C he]
  linarith [mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α := ℝ) n)]

structure ScalarDivisors (i : Y.S ⟶ X.S) (hx : IsNormal X.S) (hy : IsNormal Y.S) where
  F : Divisor X →ₗ[ℝ] Divisor Y
  cartier : ∀ D, Cartier D → Cartier (F D)
  iso : ∀ D, Cartier D → Nonempty (pullbackModule i (sheaf hx D) ≅ sheaf hy (F D))

def from_stage (R : LineStage e i L) {H : X.S.Modules} {G : Y.S.Modules}
    (u : pullbackModule i H ≅ G) : pullbackModule R.a (pullbackModule R.p H) ≅ G :=
  (pullbackModuleCompIso R.a R.p H).symm ≪≫ pullbackModuleCongr R.fst H ≪≫ u

set_option maxHeartbeats 1000000 in
theorem upper_degree (hopen : FibreOpen.{u}) (hx : IsNormal X.S)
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
    degree C P ≤ degree C (B.F D) := by
  obtain ⟨H,hh,_⟩ := effectiveAmple hx hπ
  by_contra! h
  have hδ := sub_pos.mpr h
  obtain ⟨m,hm⟩ := exists_nat_gt (degree C (B.F H) / (degree C P - degree C (B.F D)))
  let n := m+1
  have hn : 0 < n := Nat.succ_pos m
  have hlt : degree C (B.F H) < (n:ℝ) * (degree C P - degree C (B.F D)) := by
    apply (div_lt_iff₀ hδ).mp
    exact hm.trans (Nat.cast_lt.mpr (Nat.lt_succ_self m))
  let A := H + n • D
  have ha : Cartier A := cartier_add hh.1 (multiple_cartier _ hd n)
  have := inv_sheaf hx ha
  have := isInvertibleModule_tensorPowModule R.V M (n : ℤ)
  have : IsInvertibleModule R.V (pullbackModule R.p (sheaf hx A)) :=
    Stacks.InvertiblePullback.isInvertibleModule_pullback R.p (sheaf hx A)
  obtain ⟨N,hN,⟨v⟩⟩ := complement_exists (tensorPowModule R.V M (n : ℤ))
    (pullbackModule R.p (sheaf hx A))
  have hg := spread_relative hopen hπ e i j hi hj he hp R N
    (ample_on_sections hopen hx hπ R M N x hd hh u n hn v)
  obtain ⟨α⟩ := B.iso A ha
  have ht := multiple_cartier P hP n
  have hF := B.cartier _ ha
  have hq := cartier_add hF (cartier_neg ht)
  have := inv_sheaf hy hq
  let β := split_iso _ hy ht hF v (specialize_power hy _ hP w n hn) (from_stage R α)
  rw [isRelativelyAmple_congr _ _ _ β,relatively_ample hy _ hp hq] at hg
  have hpos := ample_degree hy hg hc
  rw [minus_degree hy C ht hF,degree_multiple hy C hP,show A = H + n • D from rfl,
    map_add,map_nsmul,scaled_degree hy C (B.cartier _ hd) (B.cartier _ hh.1)] at hpos
  linarith

end BCHM.Session3.Rank
end
