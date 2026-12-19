module

public import BCHM.Session5.DesRank
public import BCHM.Quotient
import Mathlib.Tactic.Linarith

/-! Fixed errors on a fixed model. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {X Y W V U Z : Variety k}
variable {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S}
variable {P : LimitProblem π ζ} (S : MovingSequence P)

lemma pullsIdentity (hx : IsNormal X.S) {D : Divisor X} (hd : RCartier D) :
    PullsTo (Modification.identity X) D D := by
  obtain ⟨G, hg, _, hp⟩ := pullbackExists hx hx (Modification.identity X) D hd
  have he : G = D := Finsupp.ext fun F => hp F F rfl
  exact he ▸ hg

lemma traceBase (i : ℕ) :
    ∃ A : Divisor X, MovingTrace S i (Modification.identity X) A ∧
      ∀ Q : Prime X, 0 < (P.D + S.t i • P.H - A) Q ↔
        ∃ E : Prime (S.T i).φ.W, (S.T i).φ.a.f E.val = Q.val ∧ Exceptional (S.T i).φ.b E := by
  let T := S.T i
  let φ := T.φ
  let D := T.D + S.t i • T.H
  let J := P.D + S.t i • P.H
  have hd : RCartier D := T.neg.1.1
  have hj := realCartierOfFactorial P.qfact J
  obtain ⟨B, hb, _, _⟩ := pullbackExists φ.normal φ.normalW φ.b D hd
  obtain ⟨A, ha, _⟩ := pushforwardUnique φ.a P.normal φ.normalW B
  refine ⟨A, ⟨φ.W, φ.a, Modification.identity φ.W, B, φ.normalW, ?_, ?_, ha⟩, ?_⟩
  · change φ.a.f ≫ 𝟙 X.S = 𝟙 φ.W.S ≫ φ.a.f
    simp
  · change ProperRestriction (𝟙 φ.W.S ≫ φ.b.f) D B
    rw [Category.id_comp]
    exact pullProper φ.b φ.normal φ.normalW hd hb
  intro Q
  obtain ⟨E, he⟩ := liftPrime φ.a P.normal Q
  rw [strictPrime (φ := φ) P.normal E Q he, Finsupp.sub_apply, ← ha Q E he]
  have hsrc (d : ℝ) (h : PullbackCoeff φ.a J E d) : d = J Q := by
    obtain ⟨L, hl, _, hp⟩ := pullbackExists P.normal φ.normalW φ.a J hj
    exact ((pullbackCoeffUnique P.normal φ.normalW φ.a E J hj).unique h (hl E)).trans (hp Q E he)
  have htgt (d : ℝ) (h : PullbackCoeff φ.b D E d) : d = B E :=
    (pullbackCoeffUnique φ.normal φ.normalW φ.b E D hd).unique h (hb E)
  rw [sub_pos]
  constructor
  · intro h hn
    obtain ⟨d, e, h₁, h₂, _, h₃⟩ := T.neg.1.2 E
    exact h.ne ((htgt e h₂).symm.trans ((h₃ hn).trans (hsrc d h₁)))
  · intro hn
    obtain ⟨d, e, h₁, h₂, h₃⟩ := T.neg.2 E (by rw [he, Q.property]) hn
    exact (htgt e h₂).symm.trans_lt (h₃.trans_eq (hsrc d h₁))

lemma effectiveTrace (i : ℕ) (a : Modification W X) (hw : IsNormal W.S)
    {D H : Divisor W} (hd : PullsTo a P.D D) (hh : PullsTo a P.H H) :
    ∃ A : Divisor W, MovingTrace S i a A ∧ A ≤ D + S.t i • H := by
  let T := S.T i
  let φ := T.φ
  let J := P.D + S.t i • P.H
  let M := T.D + S.t i • T.H
  have hj := realCartierOfFactorial P.qfact J
  have hm : RCartier M := T.neg.1.1
  obtain ⟨L, hl, hL, _⟩ := pullbackExists P.normal φ.normalW φ.a J hj
  obtain ⟨B, hb, hB, _⟩ := pullbackExists φ.normal φ.normalW φ.b M hm
  have hpos : 0 ≤ L - B := by
    apply sub_nonneg.mpr
    intro F
    obtain ⟨d, e, h₁, h₂, h₃, _⟩ := T.neg.1.2 F
    exact ((pullbackCoeffUnique φ.normal φ.normalW φ.b F M hm).unique (hb F) h₂).trans_le
      (h₃.trans_eq ((pullbackCoeffUnique P.normal φ.normalW φ.a F J hj).unique h₁ (hl F)))
  obtain ⟨R, b, u, hr, hu⟩ := commonModel P.normal a φ.a
  obtain ⟨L', hl', _, _⟩ := pullbackExists φ.normalW hr u L hL
  obtain ⟨B', hb', _, _⟩ := pullbackExists φ.normalW hr u B hB
  have hle : B' ≤ L' := by
    apply sub_nonneg.mp
    apply effectivePullback u φ.normalW hr _ _ (Session1.realSub hL hB) hpos
    simpa only [sub_eq_add_neg, neg_one_smul] using pullbackLinear u _ _ _ _ hl' hb' (-1)
  obtain ⟨A, ha, _⟩ := pushforwardUnique b hw hr B'
  have hcomp := pullbackComposite φ.a u (chainMod u φ.a) rfl P.normal φ.normalW hr J L L' hj hl hl'
  have hpush := equalImages (b := b) P.normal hw hr hu hj
    (pullbackLinear a _ _ _ _ hd hh (S.t i)) hcomp
  refine ⟨A, ⟨R, b, u, B', hr, hu, ?_, ha⟩, ?_⟩
  · exact pullProper (chainMod u φ.b) φ.normal hr hm
      (pullbackComposite φ.b u (chainMod u φ.b) rfl φ.normal φ.normalW hr M B B' hm hb hb')
  intro Q
  obtain ⟨E, he⟩ := liftPrime b hw Q
  exact (ha Q E he).symm.trans_le ((hle E).trans_eq (hpush Q E he))

lemma tracePull (i : ℕ) (a : Modification W X) (hw : IsNormal W.S)
    {A : Divisor W} (ht : MovingTrace S i a A) (b : Modification Y W) (hy : IsNormal Y.S)
    (u : Modification Y (S.T i).φ.W) (h : u.f ≫ (S.T i).φ.a.f = b.f ≫ a.f)
    {G : Divisor Y} (hg : PullsTo (chainMod u (S.T i).φ.b) ((S.T i).D + S.t i • (S.T i).H) G) :
    PushesTo b G A := by
  refine movingTracePush a b (chainMod b a) hw hy rfl ht ?_
  exact ⟨Y, Modification.identity Y, u, G, hy,
    (Category.id_comp _).trans h.symm,
    pullProper _ (S.T i).φ.normal hy (S.T i).neg.1.1 hg,
    fun Q E he => congrArg G (Subtype.ext he)⟩

lemma orderedErrors [IsAlgClosed k] (i j : ℕ) (hij : i < j) (a : Modification W X)
    (hw : IsNormal W.S) {D H A B : Divisor W} (hh : PullsTo a P.H H)
    (hi : MovingTrace S i a A) (hj : MovingTrace S j a B) :
    D + S.t i • H - A ≤ D + S.t j • H - B := by
  let T := S.T i
  let R := S.T j
  obtain ⟨M, u, v, hm, h⟩ := commonModel P.normal R.φ.a T.φ.a
  obtain ⟨Y, b, q, hy, he⟩ := commonModel P.normal a (chainMod u R.φ.a)
  let U := chainMod q u
  let V := chainMod q v
  let α := chainMod b a
  let β := chainMod U R.φ.b
  let γ := chainMod V T.φ.b
  have hu : U.f ≫ R.φ.a.f = α.f := (Category.assoc _ _ _).trans he.symm
  have hv : V.f ≫ T.φ.a.f = α.f := by
    change (q.f ≫ v.f) ≫ T.φ.a.f = _
    rw [Category.assoc, ← h]
    exact he.symm
  obtain ⟨H₀, hH₀, _, _⟩ := pullbackExists P.normal hy α P.H (realCartierOfFactorial P.qfact _)
  obtain ⟨Ds, hDs, _, _⟩ := pullbackExists R.φ.normal hy β R.D (realCartierOfFactorial R.model.1 _)
  obtain ⟨Hs, hHs, _, _⟩ := pullbackExists R.φ.normal hy β R.H (realCartierOfFactorial R.model.1 _)
  obtain ⟨Dt, hDt, _, _⟩ := pullbackExists T.φ.normal hy γ T.D (realCartierOfFactorial T.model.1 _)
  obtain ⟨Ht, hHt, _, _⟩ := pullbackExists T.φ.normal hy γ T.H (realCartierOfFactorial T.model.1 _)
  have hlt := S.decreasing hij
  obtain ⟨hle, _, hbound, _, _⟩ := movingInequalities P R T hlt α β γ hy U V
    ⟨hu, rfl⟩ ⟨hv, rfl⟩ H₀ Ds Dt Hs Ht hH₀ ⟨hDs, hHs⟩ ⟨hDt, hHt⟩
  have hpush := equalImages (b := b) P.normal hw hy rfl (realCartierOfFactorial P.qfact _) hh hH₀
  have hs := tracePull S j a hw hj b hy U hu (pullbackLinear β _ _ _ _ hDs hHs (S.t j))
  have ht := tracePull S i a hw hi b hy V hv (pullbackLinear γ _ _ _ _ hDt hHt (S.t i))
  intro Q
  obtain ⟨E, hE⟩ := liftPrime b hw Q
  rw [Finsupp.sub_apply, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.add_apply,
    ← hs Q E hE, ← ht Q E hE, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
    ← hpush Q E hE]
  have hineq := hbound E
  rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hineq
  linarith only [hineq, mul_le_mul_of_nonneg_left (hle E) (sub_nonneg.mpr hlt.le)]

end BCHM.NV
end
end
