module

public import BCHM.Session5.DropClasses
public import BCHM.Session5.MovBases
public import BCHM.Session5.Raise
public import BCHM.Session5.SteinBase
import BCHM.Session5.DescendTwists
import BCHM.Session3.Crossings
import Mathlib.Tactic.Abel

/-! On the original graph of a proper quotient the pushforward of
an exceptional correction is vertical. Bound it by a base twist
before comparing nef models by negativity. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV
open Session1
variable {k : Type u} [Field k] {X Y U V T : Variety k}
variable {π : X.S ⟶ U.S} {D A : Divisor X}

structure FibreBound (π : X.S ⟶ U.S) (D : Divisor X) where
  Y : Variety k
  normal : IsNormal Y.S
  a : Modification X Y
  f : Y.S ⟶ U.S
  contraction : Contraction f
  comm : a.f ≫ f = π
  M : Divisor Y
  cartier : RCartier M
  le : ∀ P : Prime Y, ∀ E : Prime X, a.f E.val = P.val → D E ≤ M P
  O : U.S.Opens
  nonempty : (O : Set U.S).Nonempty
  zero : ∀ C : Curve Y, C.Vertical f → f (C.f (genericPoint C.T.S)) ∈ O → degree C M = 0

theorem upstairsRelation (a : Modification Y X) (hx : IsNormal X.S) (hy : IsNormal Y.S)
    {F G : Divisor Y} (hF : PullsTo a D F) (hG : PullsTo a A G) (he : RelLinEq π D A) :
    RelLinEq (a.f ≫ π) F G := by
  obtain ⟨r,c,L,hL,he⟩ := he
  choose J hJ hp using fun i => Session5.upTwist a hx hy (hL i)
  have hr : RCartier (D-A) := ⟨r,c,L,fun i => (hL i).1,he⟩
  refine ⟨r,c,J,hJ,equalPulls (a := a) hx hy hr ?_ ?_⟩
  · simpa only [neg_one_smul,← sub_eq_add_neg] using pullbackLinear a _ _ _ _ hF hG (-1)
  · rw [he]
    exact Session5.sumPull _ c hp

theorem verticalUpper (hx : IsNormal X.S) (O : U.S.Opens) (ho : π (genericPoint X.S) ∈ O)
    (h : ∀ P : Prime X, π P.val ∈ O → D P ≤ 0) :
    ∃ E, RCartier E ∧ RelLinEq π E 0 ∧ D ≤ E := by
  obtain ⟨L,hl,he⟩ := Session5.clearVertical (D := -D) hx O ho
    (fun P hp => by rw [Finsupp.neg_apply]; exact neg_nonneg.mpr (h P hp))
  have h' : RelLinEq π (D+L) 0 := he.symm.congrDiff (by abel)
  refine ⟨D+L,?_,h',le_add_of_nonneg_right hl⟩
  obtain ⟨r,c,F,hF,he⟩ := h'
  exact ⟨r,c,F,fun i => (hF i).1,by rwa [sub_zero] at he⟩

theorem pushBound (a : Modification X Y) (hy : IsNormal Y.S) (hx : IsNormal X.S)
    (D : Divisor X) :
    ∃ E, RCartier E ∧ ∀ P : Prime Y, ∀ F : Prime X, a.f F.val = P.val → D F ≤ E P := by
  obtain ⟨J,hJ,_⟩ := pushforwardUnique a hy hx D
  let O : Y.S.Opens := ⟨(support J)ᶜ,(Session3.supportClosed J).isOpen_compl⟩
  obtain ⟨E,he,_,hle⟩ := verticalUpper (π := 𝟙 Y.S) (D := J) hy O (Session3.genericOutside J)
    (fun P hp => le_of_eq (Finsupp.notMem_support_iff.mp (fun hm => hp
      (Set.mem_iUnion₂.mpr ⟨P,hm,subset_closure (Set.mem_singleton _)⟩))))
  exact ⟨E,he,fun P F h => (hJ P F h).trans_le (hle P)⟩

variable [IsAlgClosed k]

theorem FibreBound.linear (B : FibreBound π D) (hx : IsNormal X.S)
    (he : RelLinEq π A D) : Nonempty (FibreBound π A) := by
  rw [← B.comm] at he
  obtain ⟨G,hG,hp⟩ := Session5.downDifference B.a B.normal hx (π := B.f) he
  have hn := numericalOfLinear _ B.contraction.1 B.normal _ _ hG
  rw [NumEq,sub_zero] at hn
  refine ⟨⟨B.Y,B.normal,B.a,B.f,B.contraction,B.comm,B.M+G,realAdd B.cartier hn.1,
    fun P F h => ?_,B.O,B.nonempty,fun C hv hc => ?_⟩⟩
  · rw [Finsupp.add_apply,← hp P F h,Finsupp.sub_apply,add_comm]
    exact (sub_add_cancel (A F) (D F)).symm.trans_le (add_le_add le_rfl (B.le P F h))
  · have h := linearDegree B.normal C B.M G 1 B.cartier hn.1
    rwa [one_smul,B.zero C hv hc,hn.2 C hv,mul_zero,add_zero] at h

theorem raisedBound (Q : MapGraph π) (hq : Contraction Q.b) (ho : ProperOverOpen Q)
    (hx : IsNormal X.S) (ht : IsNormal T.S)
    (a : Modification T X) (b : Modification T Q.W) (hab : b.f ≫ Q.a.f = a.f)
    (hd : RCartier D) (he : RelLinEq π D A)
    {N : Divisor Q.W} (hN : PullsTo Q.a A N) (hn : RCartier N) (hz : TrivialOnOpen Q.b N)
    {L F : Divisor T} (hl : PullsTo a D L) (hf : ∀ E ∈ F.support, Exceptional a E) :
    Nonempty (FibreBound (b.f ≫ Q.b) (L+F)) := by
  obtain ⟨J,hJ,hj,_⟩ := pullbackExists hx Q.normal Q.a D hd
  have hpush : PushesTo b L J := equalImages hx Q.normal ht hab hd hJ hl
  have hrel := upstairsRelation Q.a hx Q.normal hJ hN he
  have hnum := numericalOfLinear _ (projectiveCompose hq.1 Q.projective) Q.normal J N
    (by rw [Q.compatible]; exact hrel)
  obtain ⟨O,hO,V,hV,hi⟩ := ho
  have hη : Q.b (genericPoint Q.W.S) ∈ O := by
    obtain ⟨v,hv⟩ := Set.ne_empty_iff_nonempty.mp
      (show (O : Set Q.Y.S) ≠ ∅ from fun h => hO (Opens.ext h))
    obtain ⟨x,rfl⟩ := hq.2.2.1 v
    exact ((genericPoint_specializes x).map Q.b.continuous).mem_open O.isOpen hv
  obtain ⟨K,hK,_⟩ := pushforwardUnique b Q.normal ht F
  have hv (P : Prime Q.W) (hp : Q.b P.val ∈ O) : K P ≤ 0 := by
    obtain ⟨E,hE⟩ := liftPrime b Q.normal P
    rw [← hK P E hE]
    apply le_of_eq
    refine Finsupp.notMem_support_iff.mp (fun hm => hf E hm ?_)
    rw [← hab,Scheme.Hom.comp_apply,hE]
    have h : P.val ∈ Q.b ⁻¹ᵁ O := hp
    rw [hV] at h
    exact overIsoPrime Q.a P ⟨V,h,hi⟩
  obtain ⟨G,hg,hlin,hkg⟩ := verticalUpper Q.normal O hη hv
  have hG := numericalOfLinear _ hq.1 Q.normal _ _ hlin
  rw [NumEq,sub_zero] at hG
  obtain ⟨W,hW,hw⟩ := hz
  refine ⟨⟨Q.W,Q.normal,b,Q.b,hq,rfl,J+G,realAdd hj hg,fun P E h => ?_,W,
    Set.ne_empty_iff_nonempty.mp (fun e => hW (Opens.ext e)),fun C hC hc => ?_⟩⟩
  · rw [Finsupp.add_apply,Finsupp.add_apply,hpush P E h,hK P E h]
    exact add_le_add le_rfl (hkg P)
  · have e : degree C J = degree C N := degree_eq Q.normal hj hn hnum
      (fun x y => congrArg Q.ρ (hC x y))
    have h := linearDegree Q.normal C J G 1 hj hg
    rwa [one_smul,e,zeroOnDegree Q.normal C (hw C hC hc),hG.2 C hC,mul_zero,add_zero] at h

end BCHM.NV
end
