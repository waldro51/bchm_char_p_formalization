module

public import BCHM.Session2.ResolutionFan
import BCHM.Session1.ProjectiveAmple
import BCHM.Session1.CurveBounds
import BCHM.Session1.Linear
import BCHM.Session4.ExPullback
import BCHM.Session5.Vertices
import BCHM.Session3.AmpleModels
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Numerical comparison on a wall. Both signs of a numerically
trivial divisor descend. This gives factoriality of the other model
and carries any anti-ample integral class to an ample class. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallPair
open Session1 FanDescent
variable {k : Type u} [Field k] {X Y V W : Variety k}
    {m : ℕ} {F : Fan m} {T : FanModel F W} {i : Fin m}

structure Source (a : Modification X V) (E : Prime X) : Prop where
  normal : IsNormal X.S
  base : IsNormal V.S
  fac : QFactorial X
  small : Small a
  ray : IsIso a.f ∨ RankOne a.f
  negative : Ample a.f (-E.divisor)
  generate : ∀ L : Divisor X, QCartier L →
    (∀ C : Curve X, C.Vertical a.f → degree C L = 0) → SemiampleQ a.f L

namespace Source

variable {a : Modification X V} {E : Prime X} (A : Source a E)
  {b : Modification Y V} (hy : IsNormal Y.S) (hb : Small b)

private theorem rational {D : Divisor X} (h : IntegralDiv D) : RationalDiv D := by
  intro P
  obtain ⟨n,hn⟩ := h P
  exact ⟨n,by simp [hn]⟩

variable [IsAlgClosed k]

include A in
theorem generateBoth {L : Divisor X} (hr : RationalDiv L)
    (hl : ∀ C : Curve X, C.Vertical a.f → degree C L = 0) :
    SemiampleQ a.f L ∧ SemiampleQ a.f (-L) := by
  have hr' : RationalDiv (-L) := by
    intro P
    obtain ⟨n,hn⟩ := hr P
    exact ⟨-n,by simp [hn]⟩
  refine ⟨A.generate _ (Session5.qcOfRat A.fac hr) hl,
    A.generate _ (Session5.qcOfRat A.fac hr') ?_⟩
  intro C hc
  simpa [hl C hc] using degree_smul A.normal C (realCartierOfFactorial A.fac L) (-1)

include A hy hb in
theorem descend {L : Divisor X} {M : Divisor Y}
    (hm : ∀ P Q, a.f (P : Prime X).val = b.f (Q : Prime Y).val → L P = M Q)
    (hr : RationalDiv L) (hl : ∀ C : Curve X, C.Vertical a.f → degree C L = 0) :
    QCartier M ∧ Nef b.f M := by
  obtain ⟨hp,hn⟩ := A.generateBoth hr hl
  refine ⟨descentOver a b A.base A.normal hy hb L M hm hp hn,?_⟩
  obtain ⟨R,hR,_⟩ := pushforwardUnique a A.base A.normal L
  obtain ⟨d,hd,hc⟩ := descentOver a (.identity V) A.base A.normal A.base
    (fun P => P.property) L R (fun P Q h => hR Q P h) hp hn
  have hrc : RCartier R := by
    have := realSmul (realCartier hc) (d : ℝ)⁻¹
    rwa [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,inv_mul_cancel₀ (by positivity : (d:ℝ) ≠ 0),
      one_smul] at this
  obtain ⟨M',hm',hc',hp'⟩ := pullbackExists A.base hy b R hrc
  have he : M = M' := by
    ext Q
    obtain ⟨P,hP,_⟩ := a.primeOver A.base ⟨_,hb Q⟩
    rw [← hm P Q hP,hR ⟨_,hb Q⟩ P hP,hp' ⟨_,hb Q⟩ Q rfl]
  rw [he]
  exact (nefCurveCriterion _ b.projective hy _ hc').mpr fun C hc =>
    (Session4.degreePullConstant b A.base hy C hc hrc hm').ge

include A in
theorem ratio (L : Divisor X) (hl : IntegralDiv L) :
    ∃ q : ℚ, (Ample a.f (-L) → 0 < (q : ℝ)) ∧
      ∀ C : Curve X, C.Vertical a.f → degree C (L - (q : ℝ) • E.divisor) = 0 := by
  by_cases hc : ∃ C : Curve X, C.Vertical a.f
  · obtain ⟨C,hc⟩ := hc
    have hr : RankOne a.f := by
      rcases A.ray with hi|hr
      · obtain ⟨x,y,hxy⟩ := C.nonconstant
        exact (hxy (a.f.isOpenEmbedding.injective (hc x y))).elim
      exact hr
    obtain ⟨q,hq⟩ := proportionalOver a A.normal A.fac E A.negative hr L hl
    refine ⟨q,fun hL => ?_,hq⟩
    have hneg (D : Divisor X) (hD : Ample a.f (-D)) : degree C D < 0 := by
      obtain ⟨H,hH,_⟩ := effectiveAmple A.normal a.projective
      have hne : C.cls ≠ 0 := by
        intro h
        have hh := congrFun h H
        simp [Curve.cls,realCartier hH.1] at hh
        exact (ample_degree A.normal hH hc).ne hh.symm
      have hpos := ample_positive a.f a.projective A.normal hD C.cls (curve_mem hc) hne
      have hr := realCartierOfFactorial A.fac
      have h : 0 < degree C (-D) := by simpa [Curve.cls,hr] using hpos
      have hh := degree_smul A.normal C (hr D) (-1)
      simpa using (show 0 < (-1 : ℝ) * degree C D by rw [← hh]; simpa using h)
    have h := hq C hc
    have rc := realCartierOfFactorial A.fac
    rw [sub_eq_add_neg,← neg_smul,linearDegree A.normal C _ _ _ (rc _) (rc _)] at h
    by_contra! hn
    linarith only [h,hneg L hL,mul_nonneg_of_nonpos_of_nonpos hn (hneg _ A.negative).le]
  exact ⟨1,by simp,fun C hv => (hc ⟨C,hv⟩).elim⟩

include A hy hb in
theorem compare (G : Divisor Y) (hg : ∀ (P : Prime X) (Q : Prime Y),
    a.f P.val = b.f Q.val → E.divisor P = G Q)
    (L : Divisor X) (hl : IntegralDiv L) (M : Divisor Y)
    (hm : ∀ (P : Prime X) (Q : Prime Y), a.f P.val = b.f Q.val → L P = M Q) :
    ∃ q : ℚ, (Ample a.f (-L) → 0 < (q : ℝ)) ∧ QCartier (M - (q : ℝ) • G) ∧
      Nef b.f (M - (q : ℝ) • G) := by
  obtain ⟨q,hq,h⟩ := A.ratio L hl
  refine ⟨q,hq,A.descend hy hb (L := L - (q : ℝ) • E.divisor)
    (fun P Q he => by simp [hm P Q he,hg P Q he]) ?_ h⟩
  intro P
  obtain ⟨u,hu⟩ := rational hl P
  obtain ⟨v,hv⟩ := rational (primeIntegral E) P
  exact ⟨u-q*v,by simp [hu,hv]⟩

include A hy hb in
theorem factorial (G : Divisor Y) (hg : ∀ (P : Prime X) (Q : Prime Y),
    a.f P.val = b.f Q.val → E.divisor P = G Q) (ha : Ample b.f G) : QFactorial Y := by
  have hG : IntegralDiv G := by
    intro Q
    obtain ⟨P,he,_⟩ := a.primeOver A.base ⟨_,hb Q⟩
    rw [← hg P Q he]
    exact primeIntegral E P
  obtain ⟨d,hd,hc⟩ := Session3.Models.ampleMultiple (rational hG) ha
  intro M hm
  obtain ⟨H,hH,_⟩ := pushforwardUnique b A.base hy M
  let j (P : Prime X) : Prime V := ⟨_,A.small P⟩
  have hj : Function.Injective j := by
    intro P P' he
    exact (a.primeOver A.base (j P')).unique (congrArg Subtype.val he) rfl
  let L := H.comapDomain j hj.injOn
  have hl (P : Prime X) (Q : Prime Y) (h : a.f P.val = b.f Q.val) : L P = M Q :=
    (hH (j P) Q h.symm).symm
  have hi : IntegralDiv L := by
    intro P
    obtain ⟨Q,he,_⟩ := b.primeOver A.base (j P)
    rw [hl P Q he.symm]
    exact hm Q
  obtain ⟨q,_,hq,_⟩ := A.compare hy hb G hg L hi M hl
  exact combineCartier M G q hq ⟨d,hd,hc.1⟩

include A hy hb in
theorem ample (G : Divisor Y) (hg : ∀ (P : Prime X) (Q : Prime Y),
    a.f P.val = b.f Q.val → E.divisor P = G Q) (ha : Ample b.f G)
    (L : Divisor X) (hl : IntegralDiv L) (hL : Ample a.f (-L)) (M : Divisor Y)
    (hm : ∀ (P : Prime X) (Q : Prime Y), a.f P.val = b.f Q.val → L P = M Q) :
    Ample b.f M := by
  obtain ⟨q,hq,_,hn⟩ := A.compare hy hb G hg L hl M hm
  have h := ampleAddNef b.f b.projective hy _ _ (FanDescent.scaled b ha _ (hq hL)) hn
  convert h using 1
  abel

end Source
end BCHM.Comparison.WallPair
end
