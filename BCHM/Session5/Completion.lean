module

public import BCHM.Session5.CompletionCurve
public import BCHM.Session5.CompletionOpen
import BCHM.Session5.Products
import BCHM.Session1.Linear
import BCHM.Session1.BBRestriction
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! Pull the family to the regular model, close its divisor in the
complete product, and subtract its restriction over any closed point.
The latter twist kills the degree on every parameter curve. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NR.Completion
open NV Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X W C : Variety k}

theorem normalize (Q : Product W C) (hs : Regular C) (hd : topologicalKrullDim C.S = 1)
    (hp : IsHProjective C.toSpec) (D : Divisor Q.W) (hc : Cartier D) :
    ∃ A J, RestrictsCartier Q.snd A J ∧ Q.DegreeZero (D + J) := by
  obtain ⟨_,hdg⟩ := constantDegree Q hs hd hp D hc
  obtain ⟨x,hx⟩ := closedPoints_nonempty W.S
  obtain ⟨A,⟨_,_,_,ha⟩,hA⟩ := hdg x hx
  have hca := (restrict_neg ha).2.1
  have hn := normalOfRegular hs
  obtain ⟨J,hJ⟩ := restrictCartier_exists hn Q.snd hca
  refine ⟨-A,J,hJ,fun y hy => ?_⟩
  obtain ⟨E,⟨i,hi,hx',he⟩,hE⟩ := hdg y hy
  have hi' : RestrictsCartier i J (-A) := by
    refine restrictCartierThrough hn hJ ?_
    rw [hi]
    have e : openDiv (𝟙 C.S) (-A) = -A := by ext; rfl
    exact e ▸ openCartier (𝟙 C.S) hca
  refine ⟨E + -A,⟨i,hi,hx',restrict_add he hi'⟩,?_⟩
  rw [← sub_eq_add_neg,Finsupp.sum_sub_index (fun _ _ _ => rfl),hE,hA,sub_self]

omit [IsAlgClosed k] in
theorem openChange {T : Variety k} (Q : Product W C) (R : Product W T)
    (i : T.S ⟶ C.S) [IsOpenImmersion i] (hk : i ≫ C.toSpec = T.toSpec) :
    ∃ v : R.W.S ⟶ Q.W.S, IsOpenImmersion v ∧ v ≫ Q.fst = R.fst ∧ v ≫ Q.snd = R.snd ≫ i := by
  have he : R.fst ≫ W.toSpec = (R.snd ≫ i) ≫ C.toSpec := by
    rw [Category.assoc,hk,R.square.w]
  let v := Q.square.lift _ _ he
  have h₁ : v ≫ Q.fst = R.fst := Q.square.lift_fst _ _ _
  have h₂ : v ≫ Q.snd = R.snd ≫ i := Q.square.lift_snd _ _ _
  have hs : IsPullback v R.snd Q.snd i := by
    refine .of_right ?_ h₂ Q.square
    rw [h₁,hk]
    exact R.square
  exact ⟨v,MorphismProperty.of_isPullback hs.flip inferInstance,h₁,h₂⟩

theorem extendFamilyAlong (a : W.S ⟶ X.S) (ha : a ≫ X.toSpec = W.toSpec)
    (hw : Regular W) (T : Variety k)
    (ht : Regular T) (hd : topologicalKrullDim T.S = 1)
    (P : Product X T) (D : Divisor P.W) (hc : Cartier D) :
    ∃ (C : Variety k) (i : T.S ⟶ C.S) (Q : Product W C) (B : Divisor Q.W)
      (A : Divisor C),
      Regular C ∧ topologicalKrullDim C.S = 1 ∧ IsHProjective C.toSpec ∧
      IsOpenImmersion i ∧ i ≫ C.toSpec = T.toSpec ∧ Cartier A ∧
      Cartier B ∧ Q.DegreeZero B ∧
      ∃ (R : Product W T) (u : R.W.S ⟶ P.W.S) (v : R.W.S ⟶ Q.W.S)
        (G H I : Divisor R.W),
        u ≫ P.fst = R.fst ≫ a ∧ u ≫ P.snd = R.snd ∧
        v ≫ Q.fst = R.fst ∧ v ≫ Q.snd = R.snd ≫ i ∧
        RestrictsCartier u D G ∧ RestrictsCartier v B H ∧
        RestrictsCartier (R.snd ≫ i) A I ∧ LinEq H (G+I) := by
  obtain ⟨C,i,hs,hdc,hpc,hi,hk⟩ := compactCurve ht hd
  have hnw := normalOfRegular hw
  obtain ⟨Q⟩ := Product.exists_product hnw (normalOfRegular hs)
  obtain ⟨R⟩ := Product.exists_product hnw (normalOfRegular ht)
  have he : (R.fst ≫ a) ≫ X.toSpec = R.snd ≫ T.toSpec := by
    rw [Category.assoc,ha,R.square.w]
  let u := P.square.lift _ _ he
  obtain ⟨v,hv,hv₁,hv₂⟩ := openChange Q R i hk
  obtain ⟨G,hG⟩ := restrictCartier_exists P.normal u hc
  obtain ⟨F,hF⟩ := extendCartier v Q.normal (productRegular Q hw hs) hG.2.1
  obtain ⟨A,J,hJ,hz⟩ := normalize Q hs hdc hpc F hF.1
  have hnc := normalOfRegular hs
  obtain ⟨I,hI⟩ := restrictCartier_exists hnc (R.snd ≫ i) hJ.1
  have hj : RestrictsCartier v J I := restrictCartierThrough hnc hJ (by rw [hv₂]; exact hI)
  have h := restrict_add hF hj
  exact ⟨C,i,Q,F + J,A,hs,hdc,hpc,hi,hk,hJ.1,h.1,hz,R,u,v,G,G + I,I,
    P.square.lift_fst _ _ _,P.square.lift_snd _ _ _,hv₁,hv₂,hG,h,hI,
    1,one_ne_zero,fun _ => by simp [ord,Scheme.ord_one]⟩

end BCHM.NR.Completion
end
