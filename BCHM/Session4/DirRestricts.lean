module

public import BCHM.Session1.RealDegree
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import BCHM.Session1.BBRestriction
import BCHM.Session1.Linear
import BCHM.Session5.Twists
import BCHM.Session1.FrameRelations
import BCHM.Session2.ResolutionStalk
import Mathlib.Tactic.Abel

/-! Composition and descent of real restrictions on normalized strata.
The rational frame in a real presentation can be adjusted by a real
principal divisor. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Directed
open Session1
variable {k : Type u} [Field k] {X Y W : Variety k} {f : Y.S ⟶ X.S} {g : W.S ⟶ Y.S}
    {D : Divisor X} {G : Divisor Y} {H : Divisor W}

private theorem principal_restricts_zero {s : Y.F} (h : Principal G s) (f : Y.S ⟶ X.S) :
    RestrictsCartier f 0 G := by
  refine ⟨(restrict_zero f).1,(fun _ => ⟨⊤,s,trivial,h.1,fun P _ => h.2 P⟩),1,s,
    ⟨⊤,trivial,one_ne_zero,by simp [ord]⟩,h.1,fun P =>
    ⟨1,1,⟨⊤,trivial,one_ne_zero,by simp [ord]⟩,?_,one_ne_zero,by rw [mul_one,h.2]⟩⟩
  exact ⟨1,by simp,by simp⟩

private theorem switch_zero {Z : Variety k} (hx : IsNormal X.S)
    (h : Restricts f 0 G) (g : Y.S ⟶ Z.S) : Restricts g 0 G := by
  obtain ⟨n,c,A,B,hres,ha,rfl⟩ := h
  let b := Module.Free.chooseBasis ℚ ℝ
  let T := Finset.univ.biUnion fun i => (b.repr (c i)).support
  have he (i : Fin n) : c i = ∑ j ∈ T, (b.coord j (c i) : ℝ) * b j := by
    have ht : b.repr (c i) ∈ Finsupp.supported ℚ ℚ (T : Set _) :=
      (Finsupp.mem_supported _ _).mpr fun j hj =>
        Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hj⟩
    simpa only [Module.Basis.coord_apply,Rat.smul_def,Module.Basis.linearCombination_repr]
      using (Finsupp.linearCombination_apply_of_mem_supported ℚ (v := b) ht)
  have hr (l : ℝ →ₗ[ℚ] ℚ) : Restricts g 0 (∑ i, (l (c i) : ℝ) • B i) := by
    obtain ⟨m,z,hm,hz⟩ := clear_values c l
    have hzero : ∑ i, z i • A i = 0 := by
      ext P
      have h0 : ∑ i, c i * A i P = 0 := by
        simpa only [Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul,
          Finsupp.zero_apply] using congrArg (fun D : Divisor X => D P) ha.symm
      have ht := clear_eval hz (fun i => A i P) (fun i => coeff_integer (hres i).1 P)
      rw [h0,map_zero,mul_zero,Rat.cast_zero] at ht
      simpa only [Finsupp.finsetSum_apply,Finsupp.smul_apply,Finsupp.zero_apply] using ht.symm
    have hr := restrict_sum Finset.univ (fun i => z i • A i) (fun i => z i • B i)
      (fun i => restrict_int (hres i) (z i))
    rw [hzero] at hr
    obtain ⟨t,ht⟩ := restrict_principal hx hr
    refine ⟨1,fun _ => (m : ℝ)⁻¹,fun _ => 0,fun _ => ∑ i, z i • B i,
      fun _ => principal_restricts_zero ht g,by simp,?_⟩
    rw [Fin.sum_univ_one,Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      have he : (m : ℝ) * (l (c i) : ℝ) = z i := by exact_mod_cast hz i
      rw [← Int.cast_smul_eq_zsmul ℝ,smul_smul,← he,inv_mul_cancel_left₀ (by exact_mod_cast hm)]
  have h : (∑ i, c i • B i) =
      ∑ j ∈ T, b j • (∑ i, (b.coord j (c i) : ℝ) • B i) := by
    simp only [Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm (s := T)]
    exact Finset.sum_congr rfl fun i _ => by
      conv_lhs => rw [he i,Finset.sum_smul]
      exact Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  rw [h]
  clear h he
  induction T using Finset.induction_on with
  | empty => exact ⟨0,0,0,0,fun i => i.elim0,by simp,by simp⟩
  | @insert j T hj ih =>
    rw [Finset.sum_insert hj,add_comm]
    simpa only [smul_zero,add_zero] using restrictLinear ih (hr (b.coord j)) (b j)

theorem compose_restrictions (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (h : Restricts f D G) (h' : Restricts g G H) : Restricts (g ≫ f) D H := by
  obtain ⟨n,c,A,B,hAB,rfl,rfl⟩ := h
  choose C hC using fun i => restrictCartier_exists hx (g ≫ f) (hAB i).1
  let L := ∑ i, c i • C i
  have hr : Restricts g (∑ i, c i • B i) L :=
    ⟨n,c,B,C,fun i => restrictCartierThrough hx (hAB i) (hC i),rfl,rfl⟩
  have hzero : Restricts g 0 (H-L) := by
    simpa only [neg_one_smul,← sub_eq_add_neg,sub_self] using restrictLinear h' hr (-1)
  have hc : Restricts (g ≫ f) (∑ i, c i • A i) L := ⟨n,c,A,C,hC,rfl,rfl⟩
  simpa only [one_smul,add_zero,show L+(H-L) = H by abel] using
    restrictLinear hc (switch_zero hy hzero (g ≫ f)) 1

theorem normalized_restriction {Z : Variety k} (a : Modification X Y)
    {f : Y.S ⟶ Z.S} {D : Divisor X} {L : Divisor Y} {H : Divisor Z}
    (hr : RestrictsCartier f H L)
    (h : RestrictsCartier a.f L D) : ∃ M, RestrictsCartier f H M ∧ PullsTo a M D := by
  obtain ⟨hL,_,t,s,⟨_,_,ht,_⟩,hs,hE⟩ := h
  let u := a.pull.symm s / t
  have hu : u ≠ 0 := div_ne_zero ((map_ne_zero_iff _ a.pull.symm.injective).mpr hs) ht
  obtain ⟨M,hM,_⟩ := principalExists u hu
  have heq : EquationOn M ⊤ u := ⟨hu,fun P _ => hM.2 P⟩
  refine ⟨L+M,?_,fun E => ?_⟩
  · simpa only [add_zero] using restrict_add hr (principal_restricts_zero hM f)
  obtain ⟨v,b,hv,⟨r,hr,hr'⟩,_,he⟩ := hE E
  have hb : a.pull (v / t) = b := by
    rw [← hr,← a.pull_stalk]
    change X.S.presheaf.stalkSpecializes (specializes_refl (genericPoint X.S)) _ = b
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    exact hr'
  obtain ⟨V,hV,hf⟩ := frame_mul hv (show LocalEquation M _ u from ⟨⊤,trivial,heq⟩)
  have hh : a.pull (v * u) = s*b := by
    rw [show v * u = a.pull.symm s * (v / t) by rw [← mul_div_assoc,mul_comm v,mul_div_assoc],
      map_mul,a.pull.apply_symm_apply,hb]
  rw [he,← hh]
  exact hf.pullCoeff a E hV

theorem descend_restriction (hx : IsNormal X.S) (a : Modification W Y)
    (h : Restricts (a.f ≫ f) D H) : ∃ G, Restricts f D G ∧ PullsTo a G H := by
  obtain ⟨n,c,A,B,hAB,hD,rfl⟩ := h
  choose C hC using fun i => restrictCartier_exists hx f (hAB i).1
  choose M hM hP using fun i => normalized_restriction a (hC i)
    (restrictCartierThrough hx (hC i) (hAB i))
  exact ⟨_,⟨n,c,A,M,hM,hD,rfl⟩,Session5.sumPull _ _ hP⟩

end BCHM.Directed
end
