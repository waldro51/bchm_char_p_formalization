module

public import BCHM.Session1.SystemsIndexMissing
import BCHM.Session1.SystemsPrimitive
import BCHM.Session3.ValRegular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-! A bounded polarization of a regular model suffices. The chosen
polarization may be enlarged before applying this criterion. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Bounded.Index
open Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X W T Z : Variety k}
    {a : Modification T X} {b : Modification T W}
    {S P : Divisor T} {K B M : Divisor X} {L H D A : Divisor W}
    {π : X.S ⟶ Z.S} {α : ℝ} {n m r s C : ℕ}

theorem abs_pair (hw : Graphs.Regular W) (hp : IsHProjective W.toSpec)
    (I : IntersectionForm W (n+2)) (hH : AbsNef H)
    (ha : AbsNef (H+A) ∧ AbsNef (H-A)) (hd : AbsNef (H+D) ∧ AbsNef (H-D)) :
    |row hw I H A D| ≤ row hw I H H H := by
  let p := row hw I H
  have hn (U V : Divisor W) (hu : AbsNef U) (hv : AbsNef V) : 0 ≤ p U V :=
    mul_nonneg (Nat.cast_nonneg _) (mixedNef hw.normal hp I
      (Fin.cons V (Fin.cons U (fun _ => H))) (by
        simp only [Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ]
        exact ⟨hv,hu,fun _ => hH⟩))
  have h₁ := hn _ _ ha.1 hd.1
  have h₂ := hn _ _ ha.2 hd.2
  have h₃ := hn _ _ ha.1 hd.2
  have h₄ := hn _ _ ha.2 hd.1
  have hlin (X : Divisor W) : p (H+A) X = p H X + p A X ∧
      p (H-A) X = p H X - p A X := by
    dsimp only [p]
    rw [row_comm _ _ _ (H+A) X,row_comm _ _ _ (H-A) X,map_add,map_sub,
      row_comm _ _ _ X H,row_comm _ _ _ X A]
    exact ⟨rfl,rfl⟩
  rw [map_add,(hlin _).1,(hlin _).1] at h₁
  rw [map_sub,(hlin _).2,(hlin _).2] at h₂
  rw [map_sub,(hlin _).1,(hlin _).1] at h₃
  rw [map_add,(hlin _).2,(hlin _).2] at h₄
  exact abs_le.mpr ⟨by unfold p at *;linarith only [h₁,h₂],
    by unfold p at *;linarith only [h₃,h₄]⟩

/-- Here P is the pullback of a bounded anticanonical section
divisor on X that dominates the chosen polarization upstairs. The
order estimates only use this domination on the common graph. -/
structure Polarization (K : Divisor X) (n C : ℕ) where
  W : Variety k
  T : Variety k
  wreg : Graphs.Regular W
  tnorm : IsNormal T.S
  projective : IsHProjective W.toSpec
  a : Modification T X
  b : Modification T W
  S : Divisor T
  L : Divisor W
  canT : IsCanonical S
  canW : IsCanonical L
  pushX : PushesTo a S K
  pushW : PushesTo b S L
  E : Finset (Prime W)
  exceptional : ExceptionalSet a b E
  count : E.card ≤ C
  H : Divisor W
  ample : AbsAmple H
  nef : AbsNef H
  cartier : Cartier H
  form : IntersectionForm W (n+2)
  degree : form.value (fun _ => H) ≤ C
  controlled : ∀ D ∈ ({H,L} ∪ E.image Prime.divisor : Finset (Divisor W)),
    AbsNef (H+D) ∧ AbsNef (H-D)
  adjoint : ∃ s ∈ complete (L+H) 1, s ≠ 0
  cut : ∀ Q ∈ E, ∃ s ∈ complete (H-Q.divisor) 1, s ≠ 0
  dominates : ∃ (r : ℕ) (M : Divisor X) (P J : Divisor T),
    0 < r ∧ r+1 ≤ C ∧ LinEq M ((r+1) • (-K)) ∧ PushesTo a P M ∧ PullsTo b H J ∧ J ≤ P

def matrixBound (n C : ℕ) (α : ℝ) :=
  max ((n+2).factorial * C) ⌈(C:ℝ)/α⌉₊

set_option maxHeartbeats 1200000 in
theorem of_polarization (hx : IsNormal X.S) (hX : IsHProjective X.toSpec)
    (hz : IsIso Z.toSpec) (hq : QFactorial X) (hk : IsCanonical K)
    {w : Divisor X →ₗ[ℝ] ℝ} (h : PrimitiveDegree π w) (hpos : 0 < w (-K))
    (hα : ∀ V : Divisor X, 0 ≤ V → RationalDiv V → QRel π V (-K) → LC K (α • V))
    (ha : 0 < α) (R : Polarization K n C) :
    w (-K) ≤ bound C (matrixBound n C α) := by
  obtain ⟨W,T,hw,ht,hW,a,b,S,L,hS,hL,hp,hp',E,he,hs,H,hH,hn,hc,I,hi,hc',hh,hE,
    r,M,P,J,hr,hr',he',hm,hj,hle⟩ := R
  obtain ⟨f,hf⟩ := pull_map hw ht b
  have heq : J = f H := Finsupp.ext fun Q => (hj Q).unique (hf H Q) hw.normal
  subst J
  have hbound : row hw I H H H ≤ matrixBound n C α := by
    apply le_trans _ (Nat.cast_le.mpr (le_max_left _ _))
    rw [Nat.cast_mul]
    have eq : Fin.cons H (Fin.cons H (fun _ : Fin n => H)) = fun _ => H := by
      funext i
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun _ => ?_) j) i <;> simp
    change ((n+2).factorial:ℝ) * I.value (Fin.cons H (Fin.cons H (fun _ => H))) ≤ _
    rw [eq]
    exact mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)
  have huv (t : ℝ) (hu : α * t ≤ (r+1:ℕ)) : t ≤ matrixBound n C α :=
    ((le_div_iff₀' ha).mpr (hu.trans (Nat.cast_le.mpr hr'))).trans
      ((Nat.le_ceil ((C:ℝ)/α)).trans (Nat.cast_le.mpr (le_max_right _ _)))
  have hq' (Q : Missing a b) :=
    missing_bounds hx hw ht hk hL hS hp hp' hα ha hr hm he' hf hle hh Q.val Q.property.1
  refine compare hx hw ht hX hW hz hq hp hp' he h hpos hf hs
    (tests hw hW I hH hc (integralCanonical hL) E)
    (fun j => (abs_pair hw hW I hn (hc' _ j.property) (hc' L (by simp))).trans hbound)
    (fun j i => (abs_pair hw hW I hn (hc' _ j.property) (hc' i.val.divisor
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ i.property)))).trans hbound)
    (fun Q => huv _ ((hq' Q).1.trans (Nat.cast_le.mpr (Nat.le_succ _))))
    (fun Q i => huv _ ((hq' Q).2 _ (hE _ i.property)))
end BCHM.Bounded.Index
end
