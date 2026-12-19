module

public import BCHM.Intersection
public import BCHM.Session3.ValRegular
public import BCHM.Session1.AmpleTwist
import BCHM.Session1.BBNoFixed
import BCHM.Session1.BrunnSeries
import BCHM.Session1.BoundedGeneration
import BCHM.Session1.Pencil
import BCHM.Session1.Small
import BCHM.Session1.JetLength
import BCHM.Numerical
import BCHM.Divisors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A projection formula with one arbitrary Cartier divisor upstairs.
For a very ample pencil A and ample B = D + A, the second difference
of sections compares twice B to B+A and the pushforward of D.
Twist all three by large multiples of the base polarization and take
the first coefficient. The two pencils cancel.
-/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Stacks.HProjective
open scoped Classical Topology
universe u
namespace BCHM.Bounded.Index
open Session1
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] [IsAlgClosed k] {T W Z : Variety k}
    {b : Modification T W} {π : W.S ⟶ Z.S} {τ : T.S ⟶ Z.S}
    {H M : Divisor W} {J D A : Divisor T} {n : ℕ}

private theorem hzero_push (ht : IsNormal T.S) (hw : IsNormal W.S)
    (hz : IsIso Z.toSpec) (hπ : ProjectiveOver π) (hd : PushesTo b D M) :
    hZero D ≤ hZero M := by
  let e : W.F ≃ₐ[k] T.F := AlgEquiv.ofCommutes b.pull b.pull_constants
  have : Module.Finite k (sections M 1) :=
    Module.Finite.of_fg (sections_finite hw hz hπ _ _)
  have he : (sections D 1).map e.symm.toLinearEquiv.toLinearMap ≤ sections M 1 := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨w,rfl⟩ := e.surjective z
    change e.symm (e w) ∈ _
    rw [e.symm_apply_apply]
    by_cases hw0 : w = 0
    · rw [hw0];exact zero_mem _
    have h0 := (map_ne_zero_iff b.pull b.pull.injective).mpr hw0
    refine Submodule.subset_span ((unroundedSectionTest _ _ _ _ hw0).mpr fun E _ => ?_)
    obtain ⟨P,hP,_⟩ := b.primeOver hw E
    rw [← hd E P hP, ← b.ord_pull hw ht P E hP]
    exact (unroundedSectionTest _ _ _ _ h0).mp (section_span_mem ht _ _ hz) P trivial
  have h := Submodule.finrank_mono he
  rw [LinearEquiv.finrank_map_eq] at h
  exact h

private theorem pencil_inequality (ht : IsNormal T.S) (hw : IsNormal W.S)
    (hz : IsIso Z.toSpec) (hπ : ProjectiveOver π) (hτ : ProjectiveOver τ)
    (hd : PushesTo b D M) (ha : Session1.Top.Pencil A)
    (I : IntersectionForm W (n+1)) (L : IntersectionForm T (n+1))
    (hm : IntegralAmple π M) (h₁ : IntegralAmple τ (D+A)) (h₂ : IntegralAmple τ (D+A+A)) :
    2 * L.value (fun _ => D+A) ≤ L.value (fun _ => D+A+A) + I.value (fun _ => M) := by
  have h (m : ℕ) : 2*hZero (m • (D+A)) ≤ hZero (m • (D+A+A)) + hZero (m • M) := by
    have h := Session1.Top.pencil_second_difference ht hz hτ (m • (D+A)) (ha.multiple m)
    rw [← smul_add m (D+A) A,← smul_sub m (D+A) A,add_sub_cancel_right] at h
    refine h.trans (Nat.add_le_add_left (hzero_push (b := b) ht hw hz hπ ?_) _)
    exact fun E P hP => by rw [Finsupp.smul_apply,Finsupp.smul_apply,hd E P hP]
  have h₀ := (L.normalized _ h₁.1 ⟨Z,τ,hz,hτ,h₁.2⟩).const_mul 2
  have h₃ := (L.normalized _ h₂.1 ⟨Z,τ,hz,hτ,h₂.2⟩).add
    (I.normalized _ hm.1 ⟨Z,π,hz,hπ,hm.2⟩)
  apply le_of_tendsto_of_tendsto h₀ h₃
  filter_upwards with m
  rw [← mul_div_assoc,← add_div,mul_left_comm,← mul_add]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast h m)
    (Nat.cast_nonneg _)) (by positivity)


omit [IsAlgClosed k] in
private theorem first_limit (I : IntersectionForm W (n+1))
    (hh : RCartier H) (hm : RCartier M) :
    Tendsto (fun m : ℕ =>
      (I.value (fun _ => M + m • H) - (m:ℝ)^(n+1)*I.value (fun _ => H)) / (m:ℝ)^n)
      atTop (𝓝 (((n:ℝ)+1) * I.value (Fin.cons M (fun _ => H)))) := by
  have hi : Brunn.Form I.value := ⟨I.linear,I.symmetric⟩
  obtain ⟨f,hf,he⟩ := hi.first hh hm
  apply (hf.comp (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).congr'
  filter_upwards [eventually_gt_atTop 0] with m h
  have h₀ : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.ne'
  have hM := realAdd hh (realSmul hm (m:ℝ)⁻¹)
  have he' : M + m • H = (m:ℝ) • (H + (m:ℝ)⁻¹ • M) := by
    rw [smul_add,smul_smul,mul_inv_cancel₀ h₀,one_smul,Nat.cast_smul_eq_nsmul,add_comm]
  change f (m:ℝ)⁻¹ = _
  have hs := hi.linear.smul (fun _ => H + (m:ℝ)⁻¹ • M) (fun _ => hM) (m:ℝ)
  have he'' := he (m:ℝ)⁻¹
  unfold Brunn.diag at he''
  rw [he',hs,he'',pow_succ]
  field_simp
  ring

omit [IsAlgClosed k] in
private theorem slope_le (I : IntersectionForm W (n+1)) (L : IntersectionForm T (n+1))
    (hh : RCartier H) (hm : RCartier M) (hj : RCartier J) (hd : RCartier D)
    (ha : RCartier A)
    (hdeg : I.value (fun _ => H) ≤ L.value (fun _ => J))
    (he : ∀ᶠ m : ℕ in atTop, 2 * L.value (fun _ => D+A + m • J) ≤
      L.value (fun _ => D+A+A + m • J) + I.value (fun _ => M + m • H)) :
    L.value (Fin.cons D (fun _ => J)) ≤ I.value (Fin.cons M (fun _ => H)) := by
  have hb := realAdd hd ha
  have h := (first_limit L hj hb).const_mul 2
  have h' := (first_limit L hj (realAdd hb ha)).add (first_limit I hh hm)
  have hle : 2 * (((n:ℝ)+1) * L.value (Fin.cons (D+A) (fun _ => J))) ≤
      ((n:ℝ)+1) * L.value (Fin.cons (D+A+A) (fun _ => J)) +
      ((n:ℝ)+1) * I.value (Fin.cons M (fun _ => H)) := by
    apply le_of_tendsto_of_tendsto h h'
    filter_upwards [he] with m hm'
    rw [← mul_div_assoc,← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith only [hm',mul_le_mul_of_nonneg_left hdeg
      (show 0 ≤ (m:ℝ)^(n+1) by positivity)]
  have hlin (B : Divisor T) (hc : RCartier B) :
      L.value (Fin.cons (B+A) (fun _ => J)) =
        L.value (Fin.cons B (fun _ => J)) + L.value (Fin.cons A (fun _ => J)) := by
    have e (V : Divisor T) : Function.update (fun _ : Fin (n+1) => J) 0 V =
        Fin.cons V (fun _ => J) := by
      funext j
      refine Fin.cases ?_ (fun i => ?_) j <;> simp
    simpa only [one_smul,one_mul,e] using L.linear _ 0 B A 1 (fun _ => hj) hc ha
  rw [hlin (D+A) hb,hlin D hd] at hle
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < (n:ℝ)+1 by positivity)).mp
  linarith


theorem pull_nef (hw : IsNormal W.S) (ht : IsNormal T.S)
    (hz : IsIso Z.toSpec) (π : W.S ⟶ Z.S) (hh : AbsNef H) (hj : PullsTo b H J) :
    AbsNef J := by
  obtain ⟨J',hj',hr,hc⟩ := pull_representative b hw hh.1
  have he : J' = J := Finsupp.ext fun Q => (hj' Q).unique (hj Q) hw
  subst J'
  have : Subsingleton Z.S := Z.toSpec.homeomorph.injective.subsingleton
  refine ⟨hc,fun C => ?_⟩
  have hv : C.Vertical (b.f ≫ π) := fun _ _ => Subsingleton.elim _ _
  obtain ⟨α,hα,hp⟩ := push_curve_class hw ht b.projective C hv
  have hn := cone_nonneg hh.1 (fun C _ => hh.2 C) hα
  rw [← hp H J hr,Curve.cls,if_pos hc] at hn
  exact hn

theorem top_pull (hw : IsNormal W.S) (hW : IsHProjective W.toSpec)
    (ht : IsNormal T.S) (hT : IsHProjective T.toSpec)
    (I : IntersectionForm W n) (L : IntersectionForm T n)
    (hh : RCartier H) (hj : PullsTo b H J) :
    L.value (fun _ => J) = I.value (fun _ => H) := by
  obtain ⟨J',hj',hr,_⟩ := pull_representative b hw hh
  have he : J' = J := Finsupp.ext fun Q => (hj' Q).unique (hj Q) hw
  subst J'
  let e := b.pull.toRingHom
  letI := e.toAlgebra
  have hfin : Module.Finite W.F T.F :=
    Module.Finite.of_surjective (Algebra.linearMap W.F T.F) b.pull.surjective
  have heq : Module.finrank W.F T.F = 1 :=
    Module.finrank_of_bijective_algebraMap (R := W.F) (S := T.F) b.pull.bijective
  exact (genericallyFiniteTopDegree hw hW I L ht hT b.f b.projective.2 e b.generic hfin
    (fun _ => H) (fun _ => J) (fun _ => hr)).trans (by rw [heq,Nat.cast_one,one_mul])


private theorem add_nef_integral (ht : IsNormal T.S) (hτ : ProjectiveOver τ)
    (ha : IntegralAmple τ D) (hc : Cartier J) (hn : AbsNef J) (m : ℕ) :
    IntegralAmple τ (D + m • J) := by
  have hm := Generation.cartier_nat hc m
  refine ⟨cartier_add ha.1 hm,ampleAddNef _ hτ ht _ _ ha.2
    ((nefCurveCriterion _ hτ ht _ (realCartier hm)).mpr ?_)⟩
  intro C _
  have h := linearDegree ht C 0 J (m:ℝ) realZero hn.1
  rw [zero_add,degree_zero ht,zero_add,Nat.cast_smul_eq_nsmul] at h
  rw [h]
  exact mul_nonneg (Nat.cast_nonneg _) (hn.2 C)

theorem mixed_push_le (ht : IsNormal T.S) (hw : IsNormal W.S)
    (hz : IsIso Z.toSpec) (hπ : ProjectiveOver π) (hτ : ProjectiveOver τ)
    (hh : IntegralAmple π H) (hj : PullsTo b H J) (hc : Cartier J)
    (hn : AbsNef J) (hd : PushesTo b D M) (hcD : Cartier D) (hcM : Cartier M)
    (I : IntersectionForm W (n+1)) (L : IntersectionForm T (n+1))
    (hdeg : I.value (fun _ => H) ≤ L.value (fun _ => J)) :
    L.value (Fin.cons D (fun _ => J)) ≤ I.value (Fin.cons M (fun _ => H)) := by
  obtain ⟨A,ha,hp⟩ := Session1.Top.choose_pencil ht hz hτ
  obtain ⟨c,hc',hf⟩ := ((eventually_gt_atTop 0).and (ample_twists ht hz ha hcD)).exists
  have hA := ha.multiple hc'
  apply slope_le I L (realCartier hh.1) (realCartier hcM) hn.1 (realCartier hcD)
    (realCartier hA.1) hdeg
  filter_upwards [ample_twists hw hz hh hcM] with m hm
  rw [add_right_comm (D+c • A) (c • A) (m • J),add_right_comm D (c • A) (m • J)]
  apply pencil_inequality (b := b) (D := D+m • J) ht hw hz hπ hτ _ (hp.multiple c) I L hm
  · rw [add_right_comm D]
    exact add_nef_integral ht hτ hf hc hn m
  · rw [add_right_comm D,add_right_comm (D+c • A)]
    exact add_nef_integral ht hτ (hf.add hA) hc hn m
  intro E P hP
  rw [Finsupp.add_apply,Finsupp.add_apply,Finsupp.smul_apply,Finsupp.smul_apply,
    hd E P hP,hj.pushesTo hw ht E P hP]


omit [IsAlgClosed k] in
def slice (h : Graphs.Regular W) (I : IntersectionForm W (n+1)) (H : Divisor W) :
    Divisor W →ₗ[ℝ] ℝ := by
  let f := fun C => I.value (Fin.cons C (fun _ => H))
  have hlin (A B : Divisor W) (t : ℝ) : f (A + t • B) = f A + t*f B := by
    have e (V : Divisor W) : Function.update (fun _ : Fin (n+1) => H) 0 V =
        Fin.cons V (fun _ => H) := by
      funext j
      refine Fin.cases ?_ (fun i => ?_) j <;> simp
    simpa only [e] using I.linear (fun _ => H) 0 A B t (fun _ => h.realCartier _)
      (h.realCartier _) (h.realCartier _)
  have hf : f 0 = 0 := by simpa using (hlin 0 0 1).symm
  exact ⟨⟨f,fun A B => by simpa using hlin A B 1⟩,
    fun t A => by simpa [hf] using hlin 0 A t⟩

theorem mixed_push (ht : Graphs.Regular T) (hw : Graphs.Regular W)
    (hW : IsHProjective W.toSpec) (hT : IsHProjective T.toSpec)
    (hh : AbsAmple H) (hcH : Cartier H) (hne : AbsNef H)
    (hj : PullsTo b H J) (hc : Cartier J)
    (hd : PushesTo b D M) (hcD : Cartier D) (hcM : Cartier M)
    (I : IntersectionForm W (n+1)) (L : IntersectionForm T (n+1)) :
    slice ht L J D = slice hw I H M := by
  obtain ⟨Z,π,hz,hπ,ha⟩ := hh
  have hτ : ProjectiveOver (X := T) (U := Z) (b.f ≫ π) :=
    ⟨IsProjectiveMorphism.comp b.projective.1 hπ.1,by rw [Category.assoc,hπ.2,b.projective.2]⟩
  have hN := pull_nef hw.normal ht.normal hz π hne hj
  have hdeg := (top_pull hw.normal hW ht.normal hT I L hne.1 hj).ge
  apply le_antisymm (mixed_push_le ht.normal hw.normal hz hπ hτ ⟨hcH,ha⟩ hj hc hN hd
    hcD hcM I L hdeg)
  have hn : PushesTo b (-D) (-M) := fun R Q h => by simp [hd R Q h]
  apply neg_le_neg_iff.mp
  change -slice ht L J D ≤ -slice hw I H M
  rw [← map_neg,← map_neg]
  exact mixed_push_le ht.normal hw.normal hz hπ hτ ⟨hcH,ha⟩ hj hc hN hn
    (cartier_neg hcD) (cartier_neg hcM) I L hdeg

end BCHM.Bounded.Index
end
