module

public import BCHM.Session5.MovCompare
public import BCHM.Session5.MovThreshold
import BCHM.Session4.ExPullback
import Mathlib.Tactic.Module

/-! Comparison of a common extracted valuation. The two pullbacks agree
by negativity, using only the nefness of each negative over the other
model and the presence of a single common prime. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV.MovingPlace
open Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y W : Variety k}

lemma dominatesPull (a : Modification W X) (hx : IsNormal X.S) (hw : IsNormal W.S)
    (S : Prime X) (E : Prime W) (he : a.f E.val = S.val)
    (hs : RCartier S.divisor) {G F : Divisor W} (hg : PullsTo a S.divisor G)
    (hf : Nef a.f (-F)) (hpos : 0 ≤ F) (h : 1 ≤ F E) : G ≤ F := by
  have hp := pullbackLinear a _ _ _ _ hg hg (-2)
  rw [show S.divisor + (-2:ℝ) • S.divisor = -S.divisor by module,
    show G + (-2:ℝ) • G = -G by module] at hp
  have hle : -F ≤ -E.divisor := by
    apply neg_le_neg
    intro P
    by_cases hP : P = E
    · rw [hP,Prime.divisor,Finsupp.single_eq_same]
      exact h
    rw [Prime.divisor,Finsupp.single_eq_of_ne hP]
    exact hpos P
  have hn : PushesTo a (-E.divisor) (-S.divisor) := by
    intro P Q hQ
    rw [Finsupp.neg_apply,Finsupp.neg_apply]
    by_cases hP : P = S
    · have hQE := (a.primeOver hx S).unique (show a.f Q.val = S.val by rwa [← hP]) he
      rw [hQE,hP,Prime.divisor,Prime.divisor,Finsupp.single_eq_same,Finsupp.single_eq_same]
    have hQE : Q ≠ E := by
      intro h
      apply hP
      exact Subtype.ext (hQ.symm.trans (h ▸ he))
    rw [Prime.divisor,Prime.divisor,Finsupp.single_eq_of_ne hQE,Finsupp.single_eq_of_ne hP]
  have hS : RCartier (-S.divisor) := by simpa using realSmul hs (-1)
  exact neg_le_neg_iff.mp (boundByPullback a hx hw hS hp hf hle hn)

lemma samePull (a : Modification W X) (b : Modification W Y) (hx : IsNormal X.S)
    (hy : IsNormal Y.S) (hw : IsNormal W.S) (S : Prime X) (T : Prime Y)
    (E : Prime W) (he : a.f E.val = S.val) (he' : b.f E.val = T.val)
    (hs : RCartier S.divisor) (ht : RCartier T.divisor)
    {G F : Divisor W} (hg : PullsTo a S.divisor G) (hf : PullsTo b T.divisor F)
    (hfn : Nef a.f (-F)) (hgn : Nef b.f (-G)) : G = F := by
  refine le_antisymm (dominatesPull a hx hw S E he hs hg hfn
      (effectivePullback b hy hw _ _ ht (primeNonneg T) hf) ?_)
    (dominatesPull b hy hw T E he' ht hf hgn
      (effectivePullback a hx hw _ _ hs (primeNonneg S) hg) ?_)
  · rw [hf.pushesTo hy hw T E he',Prime.divisor,Finsupp.single_eq_same]
  · rw [hg.pushesTo hx hw S E he,Prime.divisor,Finsupp.single_eq_same]

end BCHM.NV.MovingPlace
end

/-! A negative divisor nef on a special fibre remains nef over any
second model identifying the two special fibres on a common resolution. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV.MovingPlace
open Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y W Z V : Variety k}

lemma trivialAway {D : Divisor X} (hD : QCartier D) (g : W.S ⟶ X.S)
    (h : ∀ y, g y ∉ support D) : Restricts g D 0 := by
  obtain ⟨m,hm,hmD⟩ := hD
  have hclosed : IsClosed (support D) :=
    isClosed_biUnion_finset fun _ _ => isClosed_closure
  have ht (y : W.S) : LocalEquation (m • D) (g y) 1 := by
    refine ⟨⟨(support D)ᶜ,hclosed.isOpen_compl⟩,h y,one_ne_zero,fun P hP => ?_⟩
    have hzero : D P = 0 := by
      by_contra he
      exact hP (Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr he,
        subset_closure (Set.mem_singleton _)⟩)
    simp [hzero,ord,Scheme.ord_one]
  refine ⟨1,fun _ => (m:ℝ)⁻¹,fun _ => m • D,fun _ => 0,fun i => ?_,?_,by simp⟩
  · refine ⟨hmD,?_,1,1,ht _,one_ne_zero,fun P => ?_⟩
    · intro x
      exact ⟨⊤,1,trivial,one_ne_zero,fun Q _ => by simp [ord,Scheme.ord_one]⟩
    · refine ⟨1,1,ht _,⟨1,?_,map_one _⟩,one_ne_zero,?_⟩
      · simp
      · simp [ord,Scheme.ord_one]
  · simp [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,inv_mul_cancel₀ (Nat.cast_pos.mpr hm : (0:ℝ) < m).ne']

lemma degreeZeroAway (hx : IsNormal X.S) {D : Divisor X} (hD : QCartier D)
    (C : Curve X) (h : ∀ y, C.f y ∉ support D) : degree C D = 0 := by
  have he := trivialAway hD C.f h
  have hr : RCartier D := by
    obtain ⟨n,c,A,B,h,ha,_⟩ := he
    exact ⟨n,c,A,fun i => (h i).1,ha⟩
  simpa using (degreeRestriction C D hr hx).2 _ he

lemma nefAcross (a : Modification W X) (b : Modification W Y) (hx : IsNormal X.S)
    (hw : IsNormal W.S) (f : X.S ⟶ Z.S) (g : Y.S ⟶ V.S) (z : Z.S) (v : V.S)
    (he : ∀ y, f (a.f y) = z ↔ g (b.f y) = v)
    {D : Divisor X} {G : Divisor W} (hd : QCartier D) (hr : RCartier D)
    (hs : ∀ x ∈ support D, f x = z)
    (hn : ∀ C : Curve X, (∀ x, f (C.f x) = z) → degree C D ≤ 0)
    (hp : PullsTo a D G) : Nef b.f (-G) := by
  have hrc : RCartier (-G) := by
    simpa using realSmul (Session4.pullRCartier a hx hw hr hp) (-1)
  refine (nefCurveCriterion _ b.projective hw _ hrc).mpr fun C hv => ?_
  have hdeg : degree C (-G) = -degree C G := by
    simpa [Session4.degreeZero hw C] using linearDegree hw C 0 G (-1) realZero
      (Session4.pullRCartier a hx hw hr hp)
  rw [hdeg,neg_nonneg]
  by_cases hc : ∃ x y, a.f (C.f x) ≠ a.f (C.f y)
  · rw [Session4.degreePullNonconstant a hx hw C hc hr hp]
    by_cases hh : ∃ x, f (a.f (C.f x)) = z
    · obtain ⟨x,hx⟩ := hh
      refine hn _ (fun y => (he _).mpr ?_)
      exact (congrArg g (hv y x)).trans ((he _).mp hx)
    exact (degreeZeroAway hx hd (Session4.curveImage a C hc) (fun x hx => hh ⟨x,hs _ hx⟩)).le
  have hv' : C.Vertical a.f := fun x y => by_contra fun h => hc ⟨x,y,h⟩
  exact (Session4.degreePullConstant a hx hw C hv' hr hp).le

end BCHM.NV.MovingPlace
end
