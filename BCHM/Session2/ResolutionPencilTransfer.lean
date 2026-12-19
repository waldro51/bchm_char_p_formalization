module

import BCHM.Session3.OpenModel
public import BCHM.Session2.ResolutionWall
import BCHM.Session2.Shifts
import BCHM.Session3.AmpleModels
import BCHM.Session3.SmallModel
import BCHM.Session3.FlipOpen
import BCHM.Session3.FlipPositivity
import BCHM.Session4.ExPullback
import BCHM.Session4.DirAmple
import BCHM.Session5.Principal
import BCHM.Session5.Relative
import BCHM.Session5.Vertices
import BCHM.Bridge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport

/-! Transport local finite generation through a positive rational
change of weight. Work on one affine base open and compare the two
strict transforms on the small ample model of the first weight. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Comparison.PencilReturn
open Session4 Session1 Session3
variable {k : Type u} [Field k] {X Y Z W : Variety k}

theorem relDiv {π : X.S ⟶ W.S} {M : Divisor X} {n : ℕ} (hn : 0 < n)
    (h : RelLinEq π (n • M) 0) : RelLinEq π M 0 := by
  have he := h.smul (n : ℝ)⁻¹
  rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,inv_mul_cancel₀ (by positivity : (n : ℝ) ≠ 0),
    one_smul,smul_zero] at he
  exact he

theorem ampleOfRelation [IsAlgClosed k] (a : Modification X W)
    (hx : IsNormal X.S) {A G : Divisor X} (ha : Ample a.f A) {c : ℝ} (hc : 0 < c)
    (he : RelLinEq a.f G (c • A)) : Ample a.f G := by
  have ha' : Ample a.f (c • A) := by
    obtain ⟨n,q,L,h,rfl⟩ := ha
    exact ⟨n,fun i => c * q i,L,fun i => ⟨mul_pos hc (h i).1,(h i).2⟩,
      by simp only [Finset.smul_sum,smul_smul]⟩
  have hn := numericalOfLinear a.f a.projective hx _ _
    (show RelLinEq a.f (G - c • A) 0 from he.congrDiff (sub_zero _))
  have hr : RCartier (G - c • A) := by simpa using hn.1
  have hnef := (nefCurveCriterion a.f a.projective hx _ hr).mpr fun C h =>
    le_of_eq (by simpa using (hn.2 C h).symm)
  simpa using ampleAddNef a.f a.projective hx _ _ ha' hnef

theorem pullRelation (a : Modification Y X) (hx : IsNormal X.S)
    {D : Divisor X} {M : Divisor Y} (h : QPrincipal D) (hp : PullsTo a D M) :
    QPrincipal M := by
  obtain ⟨n,f,hn,hf⟩ := h
  have h' : PullsTo a (n • D) (n • M) := by
    simpa only [Nat.cast_smul_eq_nsmul] using pullsSmul a hp (n : ℝ)
  exact ⟨n,a.pull f,hn,(map_ne_zero _).mpr hf.1, fun P =>
    (h' P).unique (EquationOn.pullCoeff (V := ⊤) ⟨hf.1,fun Q _ => hf.2 Q⟩ a P trivial) hx⟩


theorem qpAdd {D E : Divisor X} (h : QPrincipal D) (g : QPrincipal E) :
    QPrincipal (D+E) := by
  obtain ⟨n,s,hn,hs⟩ := h
  obtain ⟨m,t,hm,ht⟩ := g
  refine ⟨n*m,s^m*t^n,Nat.mul_pos hn hm,?_⟩
  rw [smul_add,mul_smul,mul_smul,smul_comm n m D]
  exact principalMul (principalPow hs _) (principalPow ht _)

theorem qpRat {D : Divisor X} (h : QPrincipal D) (c : ℚ) :
    QPrincipal ((c : ℝ) • D) := by
  obtain ⟨n,s,hn,hs⟩ := h
  have hc : (c : ℝ) * c.den = c.num := by
    have h' : (c : ℝ) = (c.num : ℝ) / c.den :=
      by simpa using congrArg (fun x : ℚ => (x : ℝ)) (Rat.num_div_den c).symm
    exact (eq_div_iff (Nat.cast_ne_zero.mpr c.den_nz)).mp h'
  refine ⟨c.den*n,s^c.num,Nat.mul_pos c.den_pos hn,?_⟩
  rw [mul_smul,smul_comm n (c : ℝ),← Nat.cast_smul_eq_nsmul ℝ c.den,
    smul_smul,mul_comm, hc,Int.cast_smul_eq_zsmul]
  exact principalZPow hs _

theorem qpRel {D : Divisor X} (h : QPrincipal D) (π : X.S ⟶ W.S) : RelLinEq π D 0 := by
  obtain ⟨n,t,hn,ht⟩ := h
  exact relDiv hn (RelLinEq.ofTwist (Session5.principalTwist ht π))

theorem traceOpen (a : Modification X W) (hw : IsNormal W.S)
    (b : Modification Y Z) (hb : Small b) (hz : IsNormal Z.S)
    (j : Z.S ⟶ W.S) [IsOpenImmersion j] (D : Divisor X) (hd : IntegralDiv D) :
    ∃ G : Divisor Y, IntegralDiv G ∧ ∀ P : Prime X, ∀ Q : Prime Y,
        a.f P.val = j (b.f Q.val) → D P = G Q := by
  let v (Q : Prime Y) : Prime W := Open.prime j ⟨_,hb Q⟩
  choose p hp using fun Q => (a.primeOver hw (v Q)).exists
  have hi : Function.Injective p := by
    intro Q Q' e
    have he : v Q = v Q' := Subtype.ext
      ((hp Q).symm.trans ((congrArg (fun P : Prime X => a.f P.val) e).trans (hp Q')))
    exact (b.primeOver hz ⟨_,hb Q'⟩).unique
      (congrArg Subtype.val ((Open.prime j).injective he)) rfl
  refine ⟨D.comapDomain p hi.injOn,fun Q => hd (p Q),fun P Q h => ?_⟩
  rw [(a.primeOver hw (v Q)).unique h (hp Q)]
  rfl

theorem affineModel [IsAlgClosed k] (a : Modification X W) (hw : IsNormal W.S) (ha : Small a)
    (D : Divisor X) (hd : IntegralDiv D) {U : Set W.S} (h : LocalFG a.f D U)
    (j : Z.S ⟶ W.S) [IsOpenImmersion j] [IsAffine Z.S] (hz : IsNormal Z.S)
    (hU : Set.range j ⊆ U) :
    ∃ (Y : Variety k) (b : Modification Y Z) (G : Divisor Y),
      IsNormal Y.S ∧ Small b ∧ Ample b.f G ∧ IntegralDiv G ∧
      ∀ P : Prime X, ∀ Q : Prime Y, a.f P.val = j (b.f Q.val) → D P = G Q := by
  have hi : Small (Modification.identity Z) := fun P => P.property
  obtain ⟨H,hH,hcoef⟩ := traceOpen a hw _ hi hz j D hd
  have hfg : FinitelyGeneratedOver (X := Z) (U := Z) (𝟙 Z.S) H := by
    intro V hV
    have : Nonempty ((Modification.identity Z).f ⁻¹ᵁ V.val) := hV
    exact WallGeneration.restrict a hw ha _ hz hi j D H hcoef U h V
      (fun x _ => hU ⟨x,rfl⟩)
  obtain ⟨Y,b,G,hy,hb,hp,hG⟩ := Models.small_of_generation hz H hH 1 one_pos
    (by rwa [one_smul])
  refine ⟨Y,b,G,hy,hb,hG,fun Q => ?_,fun P Q he => ?_⟩
  · rw [hp ⟨_,hb Q⟩ Q rfl]
    exact hH _
  · rw [hp ⟨_,hb Q⟩ Q rfl]
    exact hcoef P _ he

theorem transferFG [IsAlgClosed k] (a : Modification X W) (hw : IsNormal W.S)
    (hx : IsNormal X.S) (ha : Small a) (D H : Divisor X) (hd : IntegralDiv D)
    (hh : IntegralDiv H) (c : ℚ) (hc : 0 < c) (he : QPrincipal (H - (c : ℝ) • D))
    {U : Set W.S} (h : LocalFG a.f D U) : LocalFG a.f H U := by
  intro O hO ho
  obtain ⟨x,hx'⟩ := Classical.choice hO
  have h' : (O.val : Set W.S).Nonempty := ⟨a.f x,hx'⟩
  let Z := Open.openPart W O.val h'
  let j : Z.S ⟶ W.S := O.val.ι
  have hInt : IsIntegral Z.S := Z.integral
  have := Open.dominant j
  have hz : IsNormal Z.S := Open.normalOpenPart W hw _
  have : IsAffine Z.S := O.property
  obtain ⟨Y,b,G,hy,hb,hG,_,hg⟩ := affineModel a hw ha D hd h j hz
    (by rw [show Set.range j = _ from O.val.range_ι];exact ho)
  obtain ⟨A,hA,hq⟩ := traceOpen a hw b hb hz j H hh
  have hrel : QPrincipal (A - (c : ℝ) • G) := by
    obtain ⟨n,s,hn,hs⟩ := he
    let t := dominantFunctionFieldMap j (a.pull.symm s)
    have ht : t ≠ 0 := (map_ne_zero _).mpr ((map_ne_zero _).mpr hs.1)
    refine ⟨n,b.pull t,hn,(map_ne_zero _).mpr ht,fun Q => ?_⟩
    let V : Prime Z := ⟨_,hb Q⟩
    let L := Open.prime j V
    obtain ⟨P,hP⟩ := (a.primeOver hw L).exists
    have hOrd : ord Q (b.pull t) = ord P s := by
      rw [b.ord_pull hz hy Q V rfl,← a.pull.apply_symm_apply s,
        a.ord_pull hw hx P L hP]
      exact ord_dominantFunctionFieldMap_of_isOpenImmersion j (a.pull.symm s) V.val
    rw [hOrd,← hs.2,Finsupp.nsmul_apply,Finsupp.nsmul_apply,Finsupp.sub_apply,
      Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.smul_apply,hq P Q hP,hg P Q hP]
  have ham := ampleOfRelation b hy hG (c := (c : ℝ)) (by exact_mod_cast hc)
    ((qpRel hrel b.f).congrDiff (G := (c : ℝ) • G) (F := A) (sub_zero _).symm)
  have hrat : RationalDiv A := by
    intro Q
    obtain ⟨m,hm⟩ := hA Q
    exact ⟨m,by simp [hm]⟩
  obtain ⟨m,hm,hm'⟩ := Models.ampleMultiple hrat ham
  obtain ⟨r,hr,hr'⟩ := Directed.ample_multiple hy _ hm'
  have hfg := semiampleAlgebra b.projective hy A ⟨r*m,Nat.mul_pos hr hm,by rwa [mul_smul]⟩
  exact WallGeneration.ofOpen a hw ha b hz hb j H A hq hfg O
    (fun y hy => show y ∈ Set.range j by rw [show Set.range j = _ from O.val.range_ι];exact hy)

end BCHM.Comparison.PencilReturn
end
end
