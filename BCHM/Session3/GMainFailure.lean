module
public import BCHM.Session3.ZeroShift
public import BCHM.GraphsSpread
import BCHM.Session3.GraphRaySigns
import BCHM.Session5.Vertices
import BCHM.Session4.ExPullback
import BCHM.Session2.Lower
import BCHM.Session3.ExtraBase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import StacksFrontier.AlgebraicGeometry.HProjective.Basic

/-! A failed rational dlt contraction with a negative floor has only
isolated failures, assuming the assertion over larger smooth bases. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Graphs.Discard
open Session3 Session3.Zero Session3.Glue Session5 Session4 Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y W V : Variety k}
    {a : Modification X W} {K B : Divisor X}

theorem flip_open (a : Modification X W) (b : Modification Y V)
    (i : Y.S ⟶ X.S) (j : V.S ⟶ W.S) [IsOpenImmersion i] [IsOpenImmersion j]
    (hj : j ≫ W.toSpec = V.toSpec) (he : i ≫ a.f = b.f ≫ j)
    (hx : IsNormal X.S) (hw : IsNormal W.S) (hf : QFactorial X)
    (hr : RationalDiv (K+B)) (h : ∀ v, ¬FailsAt a K B (j v)) :
    FlipExists b (Open.divisor i K) (Open.divisor i B) := by
  obtain ⟨m,hm,hM⟩ := qcOfRat hf hr
  obtain ⟨D,hD,hp⟩ := Resolution.push_integral a hw _ hM
  have hv := normal j hw
  have hy := normal i hx
  have loc := local_of_flips a hx hw hm hp j hj h
  have hg := global_model hv (fun P => hD (Open.prime j P)) loc
  have hK := (Open.proper i (G := Open.divisor i K)).mpr
    ⟨realCartierOfFactorial hf K,fun _ => rfl⟩
  have hB := (Open.proper i (G := Open.divisor i B)).mpr
    ⟨realCartierOfFactorial hf B,fun _ => rfl⟩
  have hp' := restrict_push a b i j he hp hK hB
  refine flip_of_model b hy hv ?_ (scaleModel hg (inv_pos.mpr (Nat.cast_pos.mpr hm)))
  intro P Q hQ
  rw [Finsupp.smul_apply,smul_eq_mul,← hp' P Q hQ,
    Finsupp.nsmul_apply,nsmul_eq_mul,inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hm.ne')]

/-- Transferring an ample model of a second negative adjoint across a
numerically trivial shift, after trivializing the descended line bundle. -/
theorem transfer_failure (a : Modification X W)
    (hx : IsNormal X.S) (hw : IsNormal W.S) (hf : QFactorial X)
    (hr : RationalDiv (K+B)) {E : Divisor X} (hs : RationalDiv (K+E))
    {q : ℝ} (hq : 0 < q) (hu : Descends a.f ((K+B)-q • (K+E)))
    {x : W.S} (h : FailsAt a K B x) : FailsAt a K E x := by
  intro O hO hflip
  obtain ⟨U,hU,hu⟩ := principal_open x hu
  let V := Open.openPart W (U ⊓ O) ⟨x,hU,hO⟩
  let j : V.S ⟶ W.S := (U ⊓ O).ι
  have : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (U ⊓ O).ι)
  obtain ⟨Y,b,i,hi,hi',hy,he,him⟩ := base_open a hx j rfl
  have hK := (Open.proper i (G := Open.divisor i K)).mpr
    ⟨realCartierOfFactorial hf K,fun _ => rfl⟩
  have hB := (Open.proper i (G := Open.divisor i B)).mpr
    ⟨realCartierOfFactorial hf B,fun _ => rfl⟩
  refine h j.opensRange ⟨⟨x,hU,hO⟩,rfl⟩
    ⟨Y,V,i,j,b,_,_,hi,inferInstance,hi',rfl,he,him,rfl,hK,hB,?_⟩
  have hflip' : FlipExists b (Open.divisor i K) (Open.divisor i E) :=
    flip_open a b i j rfl he hx hw hf hs (fun v h => h O v.property.2 hflip)
  have hv := normal j hw
  have hp : Comparison.QPrincipal (Open.divisor i K + Open.divisor i B -
      q • (Open.divisor i K + Open.divisor i E)) := by
    rw [show Open.divisor i K + Open.divisor i B -
      q • (Open.divisor i K + Open.divisor i E) =
      Open.divisor i (K+B-q • (K+E)) by ext; rfl]
    apply hu Y i
    rw [him]
    rintro w ⟨v,hv⟩
    change a.f w ∈ U
    rw [← hv]
    exact v.property.1
  obtain ⟨m,hm,hM⟩ := qcOfRat hf hr
  obtain ⟨D,hD,hpD⟩ := Resolution.push_integral a hw _ hM
  have hpD' := restrict_push a b i j he hpD hK hB
  have hs' : RationalDiv (Open.divisor i K + Open.divisor i E) :=
    fun P => hs (Open.prime i P)
  obtain ⟨n,hn,hN⟩ := qcOfRat (Open.factorial i hf) hs'
  obtain ⟨L,_,hpL⟩ := Resolution.push_integral b hv _ hN
  let F := (n:ℝ)⁻¹ • L
  have hF : PushesTo b (Open.divisor i K + Open.divisor i E) F := by
    intro P Q hQ
    unfold F
    rw [Finsupp.smul_apply,smul_eq_mul,← hpL P Q hQ,
      Finsupp.nsmul_apply,nsmul_eq_mul,inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn.ne')]
  have hmodel : Glue.Model F := scaleModel (model_of_flip b hy hn hpL hflip')
    (inv_pos.mpr (Nat.cast_pos.mpr hn))
  have hshift := shift_base b hy hv hpD' hF hp
  have hmodel' := recover hv (fun P => hD (Open.prime j P)) hmodel
    (mul_pos (Nat.cast_pos.mpr hm) hq) hshift
  refine flip_of_model b hy hv ?_ (scaleModel hmodel' (inv_pos.mpr (Nat.cast_pos.mpr hm)))
  intro P Q hQ
  rw [Finsupp.smul_apply,smul_eq_mul,← hpD' P Q hQ,
    Finsupp.nsmul_apply,nsmul_eq_mul,inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hm.ne')]

private theorem lower_one (K B : Divisor X) (h : Dlt K B) (hf : QFactorial X) (hb : RationalDiv B)
    (C : Curve X) (hn : degree C (K+B) < 0) (S : Prime X)
    (hs : B S = 1) :
    ∃ G : Divisor X, RationalDiv G ∧ 0 ≤ G ∧ G S = 0 ∧ (∀ R, G R < 1) ∧
      0 ≤ S.divisor + G ∧ S.divisor + G ≤ B ∧
      degree C (K+(S.divisor+G)) < 0 := by
  let A := S.divisor
  let F := B - A
  have hF (R : Prime X) : 0 ≤ F R ∧ F R ≤ 1 := by
    by_cases e : S = R
    · subst R; simp [F,A,Prime.divisor,hs]
    simpa [F,A,Prime.divisor,e] using And.intro (h.1.1 R) (h.1.2.bound R)
  have hA : 0 ≤ A := by
    intro R
    by_cases e : S = R <;> simp [A,Prime.divisor,e]
  have h0 : 0 ≤ F := fun R => (hF R).1
  let d := degree C F
  have hd : 0 < |d| + 1 := by positivity
  obtain ⟨t,ht,ht'⟩ := exists_rat_btwn
    (lt_min zero_lt_one (div_pos (neg_pos.mpr hn) hd))
  obtain ⟨ht1,ht2⟩ := lt_min_iff.mp ht'
  have he : (0 : ℝ) ≤ ↑(1 - t : ℚ) := by push_cast; linarith
  let G := ((1-t : ℚ) : ℝ) • F
  have hG : 0 ≤ G := smul_nonneg he h0
  have hrat : RationalDiv F := rat_sub hb (rat_prime S)
  refine ⟨G,rat_scale hrat _,hG,by simp [G,F,A,Prime.divisor,hs],
    fun R => ?_,add_nonneg hA hG,?_,?_⟩
  · unfold G
    rw [Finsupp.smul_apply,smul_eq_mul]
    exact (mul_le_of_le_one_right he (hF R).2).trans_lt (by push_cast; linarith)
  · have hle : G ≤ F := by
      intro R
      change ((↑(1 - t : ℚ) : ℝ) • F) R ≤ _
      rw [Finsupp.smul_apply,smul_eq_mul]
      exact mul_le_of_le_one_left (hF R).1 (by push_cast; linarith)
    exact (add_le_add_right hle A).trans_eq (show A + F = B by unfold F; abel)
  · have hx := h.1.2.1.1
    have rc := realCartierOfFactorial hf
    have heq : K+(S.divisor+G) = (K+B)-(t:ℝ) • F := by
      change K+(A+G) = _
      simp only [G,Rat.cast_sub,Rat.cast_one,sub_smul,one_smul]
      unfold F
      abel
    rw [heq,degreeSub hx C (rc _) (rc _),degree_smul hx C (rc _)]
    have hsmall := (lt_div_iff₀ hd).mp ht2
    have hbound := mul_le_mul_of_nonneg_left (neg_le_abs d) ht.le
    change degree C (K+B) - t * d < 0
    linarith


/-- A single prime suffices when applying induction over larger smooth bases. -/
theorem one_failure (a : Modification X W) (h : Dlt K B)
    (hf : QFactorial X) (hb : RationalDiv B) (hc : Contraction a.f)
    (ha : Small a) (hr : RankOne a.f) (hn : Ample a.f (-(K+B)))
    (S : Prime X) (hs : B S = 1) (hS : Ample a.f (-S.divisor))
    {α : CurveClass X} (hcurves : ∀ C : Curve X, C.Vertical a.f → OnRay α C.cls)
    (hdesc : ∀ D : Divisor X, QCartier D → NumEq a.f D 0 → Descends a.f D) :
    ∃ E : Divisor X, NegativeFloor a K S E ∧ ∀ x, FailsAt a K B x → FailsAt a K (S.divisor+E) x := by
  have hx := h.1.2.1.1
  have hw := hc.2.1
  have rc := realCartierOfFactorial hf
  obtain ⟨C,hv,hneg,hzero⟩ := negative_test a hx hf hr
  have hD := hneg _ hn
  obtain ⟨E,hE,_,he,ht,h0,hle,hD'⟩ := lower_one K B h hf hb C hD S hs
  have hplt := Comparison.Floors.plt hf h _ h0 hle S (by
    intro P hP
    simpa [Prime.divisor,hP.symm] using ht P)
  have hneg' : Ample a.f (-(K + S.divisor + E)) := by
    apply ample_on_ray a hx hf hcurves
    obtain ⟨r,hr0,hcl⟩ := hcurves C hv
    have hpos : 0 < degree C (-(K + S.divisor + E)) := by
      rw [degreeNeg hx C (rc _),neg_pos,add_assoc]
      exact hD'
    have heq : degree C (-(K + S.divisor + E)) = r * α (-(K + S.divisor + E)) := by
      simpa [Curve.cls,rc] using congrFun hcl (-(K + S.divisor + E))
    exact pos_of_mul_pos_right (heq ▸ hpos) hr0
  refine ⟨E,⟨hf,hplt,hE,he,ht,ha,hc,hr,hS,hneg'⟩,?_⟩
  have hK := ratOfCanonical h.1.2.1.2.1
  have hA := ratAdd hK hb
  have hA' := ratAdd hK (ratAdd (rat_prime S) hE)
  obtain ⟨r,hr⟩ := ratDegree hx hf hA C
  obtain ⟨s,hs⟩ := ratDegree hx hf hA' C
  have hr' : r < 0 := by exact_mod_cast (show (r : ℝ) < 0 by rwa [← hr])
  have hs' : s < 0 := by exact_mod_cast (show (s : ℝ) < 0 by rwa [← hs])
  have hrat := rat_sub hA (rat_scale hA' (r/s))
  have hd := hdesc _ (qcOfRat hf hrat) (hzero _ (by
    rw [degreeSub hx C (rc _) (rc _),degree_smul hx C (rc _),Rat.cast_div,← hr,← hs,
      div_mul_cancel₀ _ hD'.ne,sub_self]))
  exact fun _ h => transfer_failure a hx hw hf hA hA'
    (Rat.cast_pos.mpr (div_pos_of_neg_of_neg hr' hs')) hd h

/-- The induction hypothesis with zero-dimensional smooth base applies at
each failure of the rational pair, even if its floor has several components. -/
theorem isolated {p n : ℕ} [CharP k p] (hp : p.Prime) (hd : InRange p X)
    (hn : topologicalKrullDim X.S = n) (hi : LargerBases k n 0)
    (a : Modification X W) (h : Dlt K B)
    (hf : QFactorial X) (hb : RationalDiv B) (hc : Contraction a.f)
    (ha : Small a) (hr : RankOne a.f) (hneg : Ample a.f (-(K+B)))
    (S : Prime X) (hs : B S = 1) (hS : Ample a.f (-S.divisor))
    {α : CurveClass X} (hcurves : ∀ C : Curve X, C.Vertical a.f → OnRay α C.cls)
    (hdesc : ∀ D : Divisor X, QCartier D → NumEq a.f D 0 → Descends a.f D)
    (x : W.S) :
    ∃ V : W.S.Opens, x ∈ V ∧ ∀ y ∈ V, FailsAt a K B y → x ⤳ y := by
  obtain ⟨E,hE,hfail⟩ := one_failure a h hf hb hc ha hr hneg S hs hS hcurves hdesc
  let U : Variety k := ⟨Spec (.of k),𝟙 _,IsHProjective.isHQuasiProjective
    ⟨0,(projectiveSpaceOver.zeroIsoBase _).inv,inferInstance,
      projectiveSpaceOver.zeroIsoBase_inv_comp_over _⟩⟩
  have hreg : Regular U := ExtraBase.regular_spec (.of k)
  have hdim : topologicalKrullDim U.S = (↑(0:ℕ) : WithBot ℕ∞) := by
    rw [Nat.cast_zero]
    change topologicalKrullDim (Spec (.of k)) = 0
    refine le_antisymm (topologicalKrullDim_zero_of_discreteTopology _) ?_
    let Y := Spec (.of k)
    have : Nonempty (IrreducibleCloseds Y) :=
      ⟨⟨Set.univ,IrreducibleSpace.isIrreducible_univ _,isClosed_univ⟩⟩
    exact Order.krullDim_nonneg
  have hdom : DenseRange W.toSpec := by
    apply Function.Surjective.denseRange
    exact fun _ => ⟨genericPoint W.S,Subsingleton.elim _ _⟩
  obtain ⟨_,hcl⟩ := finiteFailures hp hd a S K E hE (U := U) W.toSpec
    (Category.comp_id _) hreg hdom n 0 hn hdim hi
  apply Open.neighbourhood (U := U) W.toSpec _ (failureClosed a K B) x (Subsingleton.elim _ _)
  intro z hz he hzx
  exact (hcl z ⟨he,hfail z hz⟩ x hzx.mem_closure (Subsingleton.elim _ _)).symm

end BCHM.Graphs.Discard
end
