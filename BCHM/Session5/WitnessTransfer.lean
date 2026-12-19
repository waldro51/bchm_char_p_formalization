module

public import BCHM.Session5.WitnessData
import BCHM.Divisors
import BCHM.Session5.DesContraction
import BCHM.Session5.MovMoveOnly
import BCHM.Session5.MovCompare

/-! Descend the modified crepant divisor to the moving model. The open
used to compare coefficients is chosen before any extra resolutions. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV.FreeLimit
open MovingPlace
variable {k : Type u} [Field k] {X Y U Z : Variety k}
  {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S} {P : LimitProblem π ζ}
  {S : MovingSequence P} {Q : MapGraph π} (D : FreeLimit S Q) (i : ℕ)

private def away (B : Divisor X) : X.S.Opens :=
  ⟨(support B)ᶜ,(Session3.supportClosed B).isOpen_compl⟩

private lemma transferOpen (B I : Divisor X) (K' : Divisor (S.T i).φ.Y) :
    ∃ O : (S.T i).φ.Y.S.Opens, Nonempty O ∧
    ∀ (Y : Variety k) (d : Modification Y D.W) (u : Modification Y (S.T i).φ.W)
      (a : Modification Y X) (b : Modification Y (S.T i).φ.Y),
      d.f ≫ D.a.f = a.f → u.f ≫ (S.T i).φ.a.f = a.f → u.f ≫ (S.T i).φ.b.f = b.f →
      ∀ y : Y.S, b.f y ∈ O →
        a.f y ∉ support (P.K+B) ∧ a.f y ∉ support I ∧ a.f y ∉ support P.D ∧
        d.f y ∉ support D.E ∧ b.f y ∉ support K' ∧ b.f y ∉ support (S.T i).D := by
  let φ := (S.T i).φ
  have : Nonempty (away D.E) := ⟨⟨genericPoint D.W.S,Session3.genericOutside D.E⟩⟩
  obtain ⟨V,⟨v⟩,hv⟩ := compatibleOpen D.a (away D.E)
  let U := away (P.K+B) ⊓ away I ⊓ away P.D ⊓ V
  have hu : genericPoint X.S ∈ U :=
    ⟨⟨⟨Session3.genericOutside _,Session3.genericOutside _⟩,Session3.genericOutside _⟩,
      (genericPoint_specializes v.val).mem_open V.isOpen v.property⟩
  obtain ⟨x,hx⟩ := Resolution.surjective φ.a (genericPoint X.S)
  have : Nonempty (φ.a.f ⁻¹ᵁ U) := ⟨⟨x,show φ.a.f x ∈ U by rwa [hx]⟩⟩
  obtain ⟨O,⟨o⟩,ho⟩ := compatibleOpen φ.b (φ.a.f ⁻¹ᵁ U)
  refine ⟨O ⊓ away K' ⊓ away (S.T i).D,
    ⟨⟨genericPoint φ.Y.S,⟨(genericPoint_specializes o.val).mem_open O.isOpen o.property,
      Session3.genericOutside _⟩,Session3.genericOutside _⟩⟩,?_⟩
  intro Y d u a b hd ha hb y hy
  have hh : a.f y ∈ U := by
    rw [← ha]
    apply ho
    exact show (u.f ≫ φ.b.f) y ∈ O by rw [show u.f ≫ φ.b.f = b.f from hb]; exact hy.1.1
  refine ⟨hh.1.1.1,hh.1.1.2,hh.1.2,hv ?_,hy.1.2,hy.2⟩
  change (d.f ≫ D.a.f) y ∈ V
  rw [hd]
  exact hh.2

/-- At a prime surviving on the target both moving errors and the fixed
exceptional correction vanish. -/
private lemma surviving (d : Modification Y D.W) (u : Modification Y (S.T i).φ.W)
    (a : Modification Y X) (b : Modification Y (S.T i).φ.Y)
    (hd : d.f ≫ D.a.f = a.f) (hu : u.f ≫ (S.T i).φ.a.f = a.f)
    (hub : u.f ≫ (S.T i).φ.b.f = b.f)
    {K' : Divisor (S.T i).φ.Y} (hk : TransformsTo (S.T i).φ P.K K')
    {B I : Divisor X} {α : ℝ} (hα : α • I ≤ B)
    {m : ℝ} {T A E L Γ H N Δ : Divisor Y}
    (ht : PullsTo a P.D T) (ha : PullsTo b (S.T i).D A) (he : PullsTo d D.E E)
    (hl : PushesTo a L P.K) (hΓ : PullsTo a (P.K+B) (L+Γ)) (hh : PullsTo a I H)
    (hn : 0 ≤ N) (hΔ : Δ = Γ-α • H+N-m • E-(m+1) • (T-A)) :
    PushesTo b L K' ∧ ∀ (R : Prime (S.T i).φ.Y) (F : Prime Y), b.f F.val = R.val → 0 ≤ Δ F := by
  let φ := (S.T i).φ
  have hentry (R : Prime φ.Y) (F : Prime Y) (hf : b.f F.val = R.val) :
      ∃ J : Prime X, a.f F.val = J.val ∧ K' R = P.K J ∧ (S.T i).D R = P.D J := by
    have h : φ.b.f (u.f F.val) = R.val :=
      (congrArg (fun f : Y.S ⟶ φ.Y.S => f F.val) hub).trans hf
    have h₁ : Order.coheight (φ.b.f (u.f F.val)) = 1 := by rw [h,R.property]
    let G : Prime φ.W := ⟨u.f F.val,Resolution.coheight_one φ.b φ.normal _ h₁⟩
    let J : Prime X := ⟨_,φ.noExtraction G h₁⟩
    exact ⟨J,congrArg (fun f : Y.S ⟶ X.S => f F.val) hu.symm,hk G J R rfl h,
      (S.T i).td G J R rfl h⟩
  constructor
  · intro R F hf
    obtain ⟨J,hj,hk',_⟩ := hentry R F hf
    exact (hl J F hj).trans hk'.symm
  intro R F hf
  obtain ⟨J,hj,_,hD⟩ := hentry R F hf
  have hD' : T F = A F := by
    rw [pullPush a P.normal ht J F hj,pullPush b φ.normal ha R F hf,hD]
  have h₁ : D.a.f (d.f F.val) = J.val :=
    (congrArg (fun f : Y.S ⟶ X.S => f F.val) hd).trans hj
  have h₂ : Order.coheight (D.a.f (d.f F.val)) = 1 := by rw [h₁,J.property]
  let C : Prime D.W := ⟨_,Resolution.coheight_one D.a P.normal _ h₂⟩
  have hE : E F = 0 := by
    rw [pullPush d (normalOfRegular D.regW) he C F rfl]
    exact Finsupp.notMem_support_iff.mp (fun h => D.exceptional C h h₂)
  have hg := pullPush a P.normal hΓ J F hj
  rw [Finsupp.add_apply,Finsupp.add_apply,hl J F hj] at hg
  rw [hΔ]
  simp only [Finsupp.sub_apply,Finsupp.add_apply,Finsupp.smul_apply,hE,smul_zero,
    hD',sub_self,sub_zero,add_left_cancel hg,pullPush a P.normal hh J F hj]
  exact add_nonneg (sub_nonneg.mpr (hα J)) (hn F)

/-- On each moving model choose one canonical divisor and one dense open.
For every higher graph the adjusted crepant boundary descends effectively,
and its pullback agrees with the added divisor on that open. -/
theorem transfer [IsAlgClosed k] (B I : Divisor X) (α : ℝ) (hα : α • I ≤ B) :
    ∃ (O : (S.T i).φ.Y.S.Opens) (K' : Divisor (S.T i).φ.Y),
      Nonempty O ∧ KltPair K' 0 ∧
      ∀ (Y : Variety k) (d : Modification Y D.W) (u : Modification Y (S.T i).φ.W)
        (a : Modification Y X) (b : Modification Y (S.T i).φ.Y),
        IsNormal Y.S → d.f ≫ D.a.f = a.f → u.f ≫ (S.T i).φ.a.f = a.f →
        u.f ≫ (S.T i).φ.b.f = b.f →
        ∀ (m : ℝ) (T A E L Γ H N Δ : Divisor Y),
          PullsTo a P.D T → PullsTo b (S.T i).D A → PullsTo d D.E E →
          PushesTo a L P.K → PullsTo a (P.K+B) (L+Γ) → PullsTo a I H → 0 ≤ N →
          Δ = Γ-α • H+N-m • E-(m+1) • (T-A) →
          RelLinEq (a.f ≫ π) (L+Δ) ((m+1) • A) →
          ∃ B', 0 ≤ B' ∧ RCartier B' ∧ PushesTo b L K' ∧ PullsTo b (K'+B') (L+Δ) ∧
            ∀ M, PullsTo b B' M → ∀ F : Prime Y, b.f F.val ∈ O → N F ≤ M F := by
  let φ := (S.T i).φ
  obtain ⟨hq,K',C,hK,hk,_,hc,hklt,_⟩ := (S.T i).model
  have hpair : SubPair K' 0 := ⟨φ.normal,hK,realCartierOfFactorial hq _⟩
  obtain ⟨O,ho,hO⟩ := D.transferOpen i B I K'
  refine ⟨O,K',ho,⟨hpair,le_rfl,kltLe hpair hklt hc⟩,?_⟩
  intro Y d u a b hy hd hu hub m T A E L Γ H N Δ ht ha he hl hΓ hh hn hΔ hr
  obtain ⟨hp,hpos⟩ := D.surviving i d u a b hd hu hub hk hα ht ha he hl hΓ hh hn hΔ
  obtain ⟨B',hb,_⟩ := pushforwardUnique b φ.normal hy Δ
  have heff : 0 ≤ B' := by
    intro R
    obtain ⟨F,hf⟩ := liftPrime b φ.normal R
    exact (hpos R F hf).trans_eq (hb R F hf)
  have hpush : PushesTo b (L+Δ) (K'+B') := by
    intro R F hf
    rw [Finsupp.add_apply,Finsupp.add_apply,hp R F hf,hb R F hf]
  have ha' : PullsTo b ((m+1) • (S.T i).D) ((m+1) • A) := by
    simpa only [zero_add] using pullbackLinear b _ _ _ _ (pullsZero b) ha (m+1)
  rw [← refinementOverBase φ a b u ⟨hu,hub⟩] at hr
  have hcrep := (crepantDescent b φ.normal hy ha' hpush hr).1
  refine ⟨B',heff,realCartierOfFactorial hq _,hp,hcrep,?_⟩
  intro M hm F hf
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hO Y d u a b hd hu hub F.val hf
  have hg := (hΓ F).unique (pullAway a F h₁) P.normal
  have hH := (hh F).unique (pullAway a F h₂) P.normal
  have hT := (ht F).unique (pullAway a F h₃) P.normal
  have hE := (he F).unique (pullAway d F h₄) (normalOfRegular D.regW)
  have hA := (ha F).unique (pullAway b F h₆) φ.normal
  have hm' : PullbackCoeff b (K'+B') F (M F) := by
    simpa only [one_smul,one_mul,zero_add] using (pullAway b F h₅).add_smul (hm F) 1
  have hM := (hcrep F).unique hm' φ.normal
  rw [Finsupp.add_apply] at hg
  rw [← hM,hΔ]
  simp only [Finsupp.sub_apply,Finsupp.add_apply,Finsupp.smul_apply,hT,hA,hE,hH,smul_zero,
    sub_zero,← add_assoc,hg,zero_add,le_refl]

end BCHM.NV.FreeLimit
end
