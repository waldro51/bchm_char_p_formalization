module

public import BCHM.Session5.PencilFibre
public import BCHM.Session5.PencilMixed
public import BCHM.Session5.PencilCoordinates
public import BCHM.Session5.PencilComparison

/-! Estimate one rational summand and then recombine the summands. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NR.Projection
open Bounded Session1 NV NV.Increment
variable {k : Type u} [Field k] [IsAlgClosed k] {W T Y U : Variety k} {n : ℕ}
  {ρ : Y.S ⟶ U.S} {f : T.S ⟶ Y.S} {D : Divisor T} {H : Divisor W}
attribute [local instance] Variety.scalars

theorem estimate (hw : IsNormal W.S) (ht : IsNormal T.S) (hp : IsHProjective T.toSpec)
    (hy : IsNormal Y.S) (I : IntersectionForm T (n+1)) (a : Modification T W)
    (hh : VeryAmple H) (hD : PullsTo a H D) (C : Curve W)
    {A : Divisor C.T} (ha : Restricts C.f H A)
    (hf : ∀ A : Divisor T, Module.Finite k (Submodule.span k (complete A 1)))
    (hv : ∀ A : Divisor T, AbsNef A → Normalized I A)
    {g : C.T.S ⟶ Y.S} (hfg : f (genericPoint T.S) ⤳ g (genericPoint C.T.S))
    (h₁ : ∀ x y, ρ (f x) = ρ (f y)) (h₂ : ∀ x y, ρ (g x) = ρ (g y))
    (he : ρ (f (genericPoint T.S)) = ρ (g (genericPoint C.T.S)))
    (tr : ∀ {u : Y.F} {y : T.F} {r : C.T.F}, RestrictsFunction f u y →
      RestrictsFunction g u r → ∃ z, a.pull z = y ∧ RestrictsFunction C.f z r)
    {L : Divisor Y} (hl : SemiampleQ ρ L) :
    ∃ (m : ℕ) (J : Divisor T) (B : Divisor C.T), 0 < m ∧
      RestrictsCartier f (m • L) J ∧ RestrictsCartier g (m • L) B ∧
      0 ≤ total C.T B ∧ total C.T B ≤ q I J D * total C.T A := by
  obtain ⟨m,J,B,u,y,r,hm,hJ,hB,hfree,hu,hr,h₀,hys,hr',hb,hpole⟩ :=
    pencilOnFibre hy hl hfg h₁ h₂ he
  refine ⟨m,J,B,hm,hJ,hB,totalNonneg hb,?_⟩
  obtain ⟨E,hE⟩ := restrictCartier_exists hw C.f hh.1
  have hdeg := (degreeRestriction C H (realCartier hh.1) hw).2
  have heq : total C.T E = total C.T A := (hdeg E (single hE)).symm.trans (hdeg A ha)
  have hn : 0 ≤ total C.T A := ((testingNef hw hh).2 C).trans_eq (hdeg A ha)
  have hd := pullFrame hw ht a hh.1 hD
  have hd' := pullNef hw ht a hh hd
  have hj := freeNef ht hJ.2.1 hfree
  by_cases h : B = 0
  · rw [h,map_zero]
    refine mul_nonneg ?_ hn
    apply mixedNef ht hp
    simp [Fin.forall_fin_succ,hj,hd']
  obtain ⟨z,hz,hzr⟩ := tr hu hr
  rw [← hz] at hys
  obtain ⟨d,hq,t,ht',hs,hs'⟩ := onCurve hw ht C.normal hf I a hh hd hj.1 (hv D hd')
    (Eventually.of_forall fun M => hv _ (addMultipleNef ht hd' hj M)) C.overK hE
    z (hasPole a C.overK hzr hr' hpole h) h₀ hys r hzr
  have htB := comparePole C hr' hpole d ht' hs hs'
  rw [heq] at htB
  exact htB.trans (mul_le_mul_of_nonneg_right hq hn)

theorem combine (ht : IsNormal T.S) (hp : IsHProjective T.toSpec)
    (hy : IsNormal Y.S) (I : IntersectionForm T (n+1)) (hd : AbsNef D)
    (hk : f ≫ Y.toSpec = T.toSpec) {V : Variety k} {g : V.S ⟶ Y.S}
    {L : Divisor Y} {P : Divisor T} (hP : Restricts f L P) (b : ℝ)
    {m : ℕ} (c : Fin m → ℝ) (M : Fin m → Divisor Y)
    (hc : ∀ i, 0 < c i) (hl : L = ∑ i, c i • M i)
    (h : ∀ i, ∃ (d : ℕ) (J : Divisor T) (B : Divisor V), 0 < d ∧
      RestrictsCartier f (d • M i) J ∧ RestrictsCartier g (d • M i) B ∧
      0 ≤ total V B ∧ total V B ≤ q I J D * b) :
    ∃ A : Divisor V, Restricts g L A ∧ 0 ≤ total V A ∧ total V A ≤ q I P D * b := by
  choose d J B hd' hJ hB hn hb using h
  let r := fun i => c i / (d i : ℝ)
  have hr (i) : 0 < r i := div_pos (hc i) (by exact_mod_cast hd' i)
  let F := fun i => d i • M i
  have he : L = ∑ i, r i • F i := by
    refine hl.trans (Finset.sum_congr rfl fun i _ => ?_)
    have hdi : (d i : ℝ) ≠ 0 := by exact_mod_cast (hd' i).ne'
    unfold r F
    rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,div_mul_cancel₀ _ hdi]
  have hF : Restricts f L (∑ i, r i • J i) := ⟨m,r,F,J,hJ,he,rfl⟩
  refine ⟨∑ i, r i • B i,⟨m,r,F,B,hB,he,rfl⟩,?_⟩
  rw [map_sum,qSame ht hp I hy hk hP hF hd,
    qSum I hd.1 Finset.univ r J (fun i => realCartier (hJ i).2.1),Finset.sum_mul]
  simp only [map_smul,smul_eq_mul]
  refine ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (hr i).le (hn i)),?_⟩
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb i) (hr i).le

end BCHM.NR.Projection
end
