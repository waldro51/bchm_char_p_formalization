module

public import BCHM.Intersection
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith

/-! A quantitative version of the isotropic index test. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NR
open Session1
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}

private theorem pairSurface (I : IntersectionForm X 2) (H F A B : Divisor X) :
    I.pair H A B = I.pair F A B := by
  unfold IntersectionForm.pair
  apply congrArg I.value
  simp [funext_iff, Fin.forall_fin_succ]

private theorem pairZero (I : IntersectionForm X 2) {F : Divisor X} (hf : RCartier F) :
    I.pair F 0 F = 0 := by
  have h := I.pair_linear hf realZero realZero hf 1
  simpa using h.symm

private theorem pairScaled (I : IntersectionForm X 2) {F A : Divisor X}
    (hf : RCartier F) (ha : RCartier A) (c : ℝ) :
    I.pair F (c • A) F = c * I.pair F A F := by
  simpa [pairZero I hf] using I.pair_linear hf realZero ha hf c

private theorem pairSum (I : IntersectionForm X 2) {F : Divisor X}
    (hf : RCartier F) {ι : Type*} (s : Finset ι) (A : ι → Divisor X)
    (ha : ∀ i, RCartier (A i)) :
    I.pair F (∑ i ∈ s, A i) F = ∑ i ∈ s, I.pair F (A i) F := by
  induction s using Finset.induction_on with
  | empty => simp [pairZero I hf]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,← ih]
    simpa using I.pair_linear hf (ha i) (realSum s A ha) hf 1

variable [alg : IsAlgClosed k] (hn : IsNormal X.S) (hp : IsHProjective X.toSpec)
include alg hn hp

private theorem pairNumEq (hπ : IsIso U.toSpec) (I : IntersectionForm X 2)
    {F A B : Divisor X} (hf : AbsNef F) (ha : RCartier A) (hb : RCartier B)
    (h : NumEq π A B) : I.pair F A F = I.pair F B F := by
  have : Subsingleton U.S := U.toSpec.homeomorph.injective.subsingleton
  have h₁ (R : Curve X) : degree R (A - B) = 0 := h.2 R (fun _ _ => Subsingleton.elim _ _)
  have h₂ : AbsNef (A-B) := ⟨h.1, fun R => (h₁ R).ge⟩
  have h₃ : AbsNef ((-1 : ℝ) • (A-B)) := by
    refine ⟨realSmul h.1 _,fun R => ?_⟩
    rw [degree_smul hn R h.1,h₁,mul_zero]
  have hp' (D : Divisor X) (hd : AbsNef D) : 0 ≤ I.pair F D F := by
    apply mixedNef hn hp
    simp [Fin.forall_fin_succ,hd,hf]
  have hle := hp' _ h₃
  rw [pairScaled I hf.1 h.1,neg_one_mul] at hle
  have he := le_antisymm (neg_nonneg.mp hle) (hp' _ h₂)
  have he' := I.pair_linear hf.1 ha hb hf.1 (-1)
  rw [neg_one_smul,← sub_eq_add_neg,he,neg_one_mul,← sub_eq_add_neg] at he'
  exact sub_eq_zero.mp he'.symm

private theorem surfaceTest (I : IntersectionForm X 2) {F H A : Divisor X}
    (ha : AbsAmple H) (hh : Cartier H) (hH : AbsNef H)
    (hf : AbsNef F) (hff : I.pair F F F = 0) (C : Curve X) (hc : 0 < degree C F)
    (hnA : AbsNef A) (ht : I.pair F A F + degree C A = 0) : AbsTrivial A := by
  have h₁ : 0 ≤ I.pair F A F := by
    apply mixedNef hn hp
    simp [Fin.forall_fin_succ,hnA,hf]
  have h₂ : 0 < I.pair H F H := by
    refine lt_of_le_of_ne ?_ ?_
    · apply mixedNef hn hp
      simp [Fin.forall_fin_succ,hf,hH]
    · intro he
      have he' : I.value (Fin.cons F (fun _ : Fin 1 => H)) = 0 := by
        have hm : (Fin.cons H (fun _ : Fin 0 => H) : Fin 1 → Divisor X) = fun _ => H := by
          funext i
          exact Fin.cases (by simp) (fun j => Fin.elim0 j) i
        simpa only [IntersectionForm.pair,hm] using he.symm
      exact hc.ne' ((nefMixedZero hn hp I H F ha hf he').2 C)
  have h₃ := hnA.2 C
  exact fibreAndMultisection hn hp I H A F ha hh hnA hf.1 h₂
    ((pairSurface I H F F F).trans hff)
    ((pairSurface I H F A F).trans (by linarith)) C hc (by linarith)

/-- The two nonnegative linear functionals dominate every fixed curve
degree on the entire nef cone, by compactness on the unit sphere. -/
theorem surfaceBound (hπ : IsIso U.toSpec) (b : CartierCoordinates π)
    (I : IntersectionForm X 2) {F H : Divisor X} (ha : AbsAmple H) (hh : Cartier H)
    (hH : AbsNef H) (hf : AbsNef F) (hff : I.pair F F F = 0)
    (C : Curve X) (hc : 0 < degree C F) (D : Curve X) :
    ∃ K : ℝ, ∀ A : Divisor X, AbsNef A →
      degree D A ≤ K * (I.pair F A F + degree C A) := by
  have : Subsingleton U.S := U.toSpec.homeomorph.injective.subsingleton
  let R (v : Fin b.rank → ℝ) := ∑ i, v i • b.basis i
  have hb (i) := realCartier (b.cartier i)
  have hr (v) : RCartier (R v) := realSum _ _ (fun i => realSmul (hb i) _)
  have hcoord (v) : b.coord (R v) = v := by
    funext j
    simp [R,map_sum,Finset.sum_apply,b.independent]
  have hdeg (E : Curve X) : Continuous (fun v => degree E (R v)) := by
    have he (v) : degree E (R v) = ∑ i, v i * degree E (b.basis i) := by
      unfold R
      rw [degree_sum hn E _ _ (fun i => realSmul (hb i) (v i))]
      exact Finset.sum_congr rfl fun i _ => degree_smul hn E (hb i) _
    simp_rw [he]
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const
  let g (v) := I.pair F (R v) F + degree C (R v)
  have hg : Continuous g := by
    refine Continuous.add ?_ (hdeg C)
    have he (v) : I.pair F (R v) F = ∑ i, v i * I.pair F (b.basis i) F := by
      unfold R
      rw [pairSum I hf.1 _ _ (fun i => realSmul (hb i) (v i))]
      exact Finset.sum_congr rfl fun i _ => pairScaled I hf.1 (hb i) _
    change Continuous (fun v => I.pair F (R v) F)
    simp_rw [he]
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const
  let S := Metric.sphere (0 : Fin b.rank → ℝ) 1 ∩ {v | ∀ E : Curve X, 0 ≤ degree E (R v)}
  have hS : IsCompact S := (isCompact_sphere _ _).inter_right
    (by
      rw [Set.setOf_forall]
      exact isClosed_iInter fun E => isClosed_le continuous_const (hdeg E))
  have hpos (v) (hv : v ∈ S) : 0 < g v := by
    have hn' : AbsNef (R v) := ⟨hr _,hv.2⟩
    have h₀ : 0 ≤ I.pair F (R v) F := by
      apply mixedNef hn hp
      simp [Fin.forall_fin_succ,hf,hn']
    refine lt_of_le_of_ne (add_nonneg h₀ (hn'.2 C)) fun he => ?_
    have ht := surfaceTest hn hp I ha hh hH hf hff C hc hn' he.symm
    have hn0 : NumEq π (R v) 0 := by
      rw [NumEq,sub_zero]
      exact ⟨ht.1, fun E _ => ht.2 E⟩
    have h₁ := (b.detects _ _ (hr v) realZero).mp hn0
    rw [hcoord,map_zero] at h₁
    have h₂ := hv.1
    simp [Metric.mem_sphere,h₁] at h₂
  obtain ⟨K,hK⟩ : ∃ K : ℝ, ∀ v ∈ S, degree D (R v) ≤ K * g v := by
    by_cases h : S.Nonempty
    · obtain ⟨w,_,hw⟩ := hS.exists_isMaxOn h
        ((hdeg D).continuousOn.div hg.continuousOn (fun v hv => (hpos v hv).ne'))
      exact ⟨_, fun v hv => (div_le_iff₀ (hpos v hv)).mp (hw hv)⟩
    exact ⟨0,fun v hv => (h ⟨v,hv⟩).elim⟩
  refine ⟨K,fun A hnA => ?_⟩
  have ht (B : Divisor X) (hB : AbsNef B) (hv : b.coord B ∈ S) :
      degree D B ≤ K * (I.pair F B F + degree C B) := by
    have he : NumEq π B (R (b.coord B)) := b.expression B hB.1
    have hd (E : Curve X) := degree_eq hn hB.1 (hr _) he
      (C := E) (fun _ _ => Subsingleton.elim _ _)
    rw [hd D,hd C,pairNumEq hn hp hπ I hf hB.1 (hr _) he]
    exact hK _ hv
  by_cases hz : b.coord A = 0
  · have he := (b.detects A 0 hnA.1 realZero).mpr (hz.trans (map_zero _).symm)
    have hd (E : Curve X) := degree_eq hn hnA.1 realZero he
      (C := E) (fun _ _ => Subsingleton.elim _ _)
    rw [hd D,hd C,pairNumEq hn hp hπ I hf hnA.1 realZero he,pairZero I hf.1,
      degree_zero hn,degree_zero hn,zero_add,mul_zero]
  let t := ‖b.coord A‖⁻¹
  have htp : 0 < t := inv_pos.mpr (norm_pos_iff.mpr hz)
  have hta : AbsNef (t • A) := by
    refine ⟨realSmul hnA.1 t, fun E => ?_⟩
    rw [degree_smul hn E hnA.1]
    exact mul_nonneg htp.le (hnA.2 E)
  have hv : b.coord (t • A) ∈ S := by
    constructor
    · rw [Metric.mem_sphere,dist_zero_right,map_smul,norm_smul,Real.norm_eq_abs,
        abs_of_pos htp]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)
    intro E
    rw [← degree_eq hn hta.1 (hr _) (b.expression _ hta.1) (C := E)
      (fun _ _ => Subsingleton.elim _ _)]
    exact hta.2 E
  have h' := ht _ hta hv
  rw [degree_smul hn D hnA.1,degree_smul hn C hnA.1,pairScaled I hf.1 hnA.1,
    ← mul_add,mul_left_comm K] at h'
  exact le_of_mul_le_mul_left h' htp

end BCHM.NR
