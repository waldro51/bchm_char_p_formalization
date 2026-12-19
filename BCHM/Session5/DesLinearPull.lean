module

public import BCHM.Session5.DesExceptionSign
public import BCHM.Session1.BBRestriction
import BCHM.Session1.FrameRelations
import BCHM.Session1.RealDegree
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.FieldSimp

/-! Transitivity of restriction of real Cartier divisors. For a real
relation, each rational coordinate gives an integral relation after
clearing denominators. Recombining these integral relations proves the
statement for any given presentations of the two restrictions. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.Increment
open Session1
variable {k : Type u} [Field k] {X Y Z : Variety k} {f : Y.S ⟶ X.S}
  {g : Z.S ⟶ Y.S} {D : Divisor X} {A : Divisor Y} {B : Divisor Z}

lemma cartierRes (h : RestrictsCartier f D A) : Restricts f D A :=
  ⟨1,fun _ => 1,fun _ => D,fun _ => A,fun _ => h,by simp,by simp⟩

lemma realRes (h : Restricts f D A) : RCartier D ∧ RCartier A := by
  obtain ⟨r,c,U,V,h,e₁,e₂⟩ := h
  exact ⟨⟨r,c,U,fun i => (h i).1,e₁⟩,⟨r,c,V,fun i => (h i).2.1,e₂⟩⟩

lemma zeroThrough (hx : IsNormal X.S) (h : Restricts (g ≫ f) 0 B) : Restricts g 0 B := by
  obtain ⟨n,c,U,V,h,he,rfl⟩ := h
  let b := Module.Free.chooseBasis ℚ ℝ
  let s := Finset.univ.biUnion fun i => (b.repr (c i)).support
  have hr (i : Fin n) : ∑ j ∈ s, ((b.coord j (c i) : ℚ) : ℝ) * b j = c i := by
    have hb := b.linearCombination_repr (c i)
    rw [Finsupp.linearCombination_apply,Finsupp.sum] at hb
    refine Eq.trans ?_ hb
    rw [← Finset.sum_subset (s₁ := (b.repr (c i)).support) (s₂ := s)
      (fun j hj => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hj⟩)
      (fun j _ hj => by rw [show b.coord j (c i) = 0 from Finsupp.notMem_support_iff.mp hj,Rat.cast_zero,zero_mul])]
    exact Finset.sum_congr rfl fun j _ => by rw [Rat.smul_def];rfl
  choose m z hm hz using fun j => clear_values c (b.coord j)
  have hf (j) : ∑ i, z j i • U i = 0 := by
    ext P
    have h₀ : ∑ i, c i * U i P = 0 := by
      simpa only [Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul,Finsupp.zero_apply]
        using congrArg (fun D : Divisor X => D P) he.symm
    have ht := clear_eval (hz j) (fun i => U i P) (fun i => coeff_integer (h i).1 P)
    rw [h₀,map_zero,mul_zero,Rat.cast_zero] at ht
    simpa only [Finsupp.finsetSum_apply,Finsupp.smul_apply,Finsupp.zero_apply] using ht.symm
  let E := fun j => ∑ i, z j i • V i
  have hE (j) : Restricts g 0 (E j) := by
    have hv := restrict_sum Finset.univ (fun i => z j i • U i) (fun i => z j i • V i)
      (fun i => restrict_int (h i) (z j i))
    rw [hf j] at hv
    exact cartierRes (restrictCartierThrough hx (restrict_zero f) hv)
  have heq : ∑ j ∈ s, (b j / m j) • E j = ∑ i, c i • V i := by
    simp only [E,Finset.smul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    conv_rhs => rw [← hr i,Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro j _
    have h' : (m j : ℝ) * (b.coord j (c i) : ℝ) = (z j i : ℝ) := by exact_mod_cast hz j i
    rw [← Int.cast_smul_eq_zsmul ℝ,smul_smul,← h']
    congr 1
    have : (m j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hm j)
    field_simp
  rw [← heq]
  clear heq
  induction s using Finset.induction_on with
  | empty => simpa using cartierRes (restrict_zero g)
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj,add_comm]
    simpa only [smul_zero,add_zero] using restrictLinear ih (hE j) (b j / m j)

lemma through (hx : IsNormal X.S) (h : Restricts f D A) (h' : Restricts (g ≫ f) D B) :
    Restricts g A B := by
  obtain ⟨n,c,U,V,h,rfl,rfl⟩ := h
  choose W hW using fun i => restrictCartier_exists hx (g ≫ f) (h i).1
  have h₁ : Restricts (g ≫ f) (∑ i, c i • U i) (∑ i, c i • W i) :=
    ⟨n,c,U,W,hW,rfl,rfl⟩
  have h₂ : Restricts g (∑ i, c i • V i) (∑ i, c i • W i) :=
    ⟨n,c,V,W,fun i => restrictCartierThrough hx (h i) (hW i),rfl,rfl⟩
  have h₃ := restrictLinear h' h₁ (-1)
  rw [neg_one_smul,add_neg_cancel,neg_one_smul] at h₃
  have h₄ := restrictLinear h₂ (zeroThrough hx h₃) 1
  rw [one_smul,add_zero,one_smul,add_left_comm,add_neg_cancel,add_zero] at h₄
  exact h₄

lemma takeRes (hx : IsNormal X.S) (f : Y.S ⟶ X.S) (hD : RCartier D) :
    ∃ A, Restricts f D A := by
  obtain ⟨r,c,U,hU,rfl⟩ := hD
  choose V hV using fun i => restrictCartier_exists hx f (hU i)
  exact ⟨_,r,c,U,V,hV,rfl,rfl⟩

lemma fieldPull (hx : IsNormal X.S) (hk : f ≫ X.toSpec = Y.toSpec)
    (hd : FieldTrivial D) (h : Restricts f D A) : FieldTrivial A := by
  refine ⟨(realRes h).2,fun C => ?_⟩
  by_cases he : ∃ x y, (C.f ≫ f) x ≠ (C.f ≫ f) y
  · let C' : Curve X := ⟨C.T,C.normal,C.dim,C.proper,C.f ≫ f,
      by rw [Category.assoc,hk,C.overK],he⟩
    obtain ⟨E,hE,he⟩ := hd.2 C'
    exact ⟨E,through hx h (g := C.f) hE,he⟩
  push Not at he
  exact ⟨0,through hx h (restrictsConstant he hd.1),by simp⟩

end BCHM.NV.Increment
end
