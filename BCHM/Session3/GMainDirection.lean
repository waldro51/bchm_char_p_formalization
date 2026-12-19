module
public import BCHM.Types.Graphs
import BCHM.Numerical
import BCHM.Session3.AmpleModels
import Mathlib.Tactic.Linarith

/-! A rational direction supported on the fractional boundary. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical
universe u
namespace BCHM.Graphs
open Session3.Models
variable {k : Type u} [Field k] {X W : Variety k}

private theorem positive_support {A : Divisor X} (h : 0 ≤ A) :
    ∀ x ∈ A.support.image (fun P => A P), 0 < x := by
  intro x hx
  obtain ⟨P,hp,rfl⟩ := Finset.mem_image.mp hx
  exact lt_of_le_of_ne (h P) (Finsupp.mem_support_iff.mp hp).symm

private theorem mapped_nonnegative (φ : ℝ →ₗ[ℚ] ℚ) (A : Divisor X)
    (h : ∀ x ∈ A.support.image (fun P => A P), 0 < φ x) : 0 ≤ mapped φ A := by
  intro P
  rw [Finsupp.zero_apply,mappedApply]
  by_cases hp : A P = 0
  · simp [hp]
  · exact_mod_cast (h _ (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.mpr hp))).le

/-- Integralize all the ample expansion coefficients at once, preserving
nonnegativity of both the ample part and its complement in the fraction. -/
theorem fractional_cartier_direction (π : X.S ⟶ W.S)
    (B : Divisor X) (hb : RationalDiv B) (ha : AmpleFraction π B) :
    ∃ C : Divisor X, AmpleCartier π C ∧ 0 ≤ C ∧
      ∃ δ : ℝ, 0 < δ ∧ δ • C ≤ Fraction B := by
  obtain ⟨A,hA,⟨n,c,D,hD,he⟩,hle⟩ := ha
  let G := Fraction B - A
  let R := insert 1 (Finset.univ.image c)
  let S := R ∪ (A.support.image (fun P => A P) ∪ G.support.image (fun P => G P))
  have hs : ∀ x ∈ S, 0 < x := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_insert.mp hx with rfl|hx
      · exact one_pos
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact (hD i).1
    · rcases Finset.mem_union.mp hx with hx|hx
      · exact positive_support hA x hx
      · exact positive_support (sub_nonneg.mpr hle) x hx
  obtain ⟨φ,hp,hi⟩ := integerWeights S R hs
  have hp' (x) (h : x ∈ R) := hp x (Finset.mem_union_left _ h)
  obtain ⟨m,hm,hφ⟩ := positiveIndex φ (hp' _ (Finset.mem_insert_self ..)) (hi _ (Finset.mem_insert_self ..))
  have hc (i : Fin (n+1)) : c i ∈ R :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem c (Finset.mem_univ _))
  choose l hl hl' using fun i => positiveIndex φ (hp' _ (hc i)) (hi _ (hc i))
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  refine ⟨mapped φ A,?_,mapped_nonnegative φ A (fun x hx =>
    hp x (Finset.mem_union_right _ (Finset.mem_union_left _ hx))),_,inv_pos.mpr hm',?_⟩
  · rw [he,map_sum]
    refine sumAmpleCartier _ _ (fun i => ?_) Finset.univ_nonempty
    rw [mappedCartier φ (hD i).2.1 (show φ (c i) = ((l i : ℤ) : ℚ) by simpa using hl' i),
      natCast_zsmul]
    exact natAmpleCartier (hD i).2 (hl i)
  · have hf : RationalDiv (Fraction B) := by
      intro P
      rw [Fraction,Finsupp.filter_apply]
      split_ifs
      · exact hb P
      · exact ⟨0,by simp⟩
    have hg := mapped_nonnegative φ G (fun x hx =>
      hp x (Finset.mem_union_right _ (Finset.mem_union_right _ hx)))
    rw [show G = Fraction B - A from rfl,map_sub,mappedRational φ hf hφ,
      ← Nat.cast_smul_eq_nsmul ℝ,sub_nonneg] at hg
    simpa only [inv_smul_smul₀ hm'.ne'] using
      smul_le_smul_of_nonneg_left hg (inv_pos.mpr hm').le

theorem fractional_scaling_start [IsAlgClosed k] (a : Modification X W) (hx : IsNormal X.S)
    (K B : Divisor X) (hq : RCartier (K+B)) (hb : RationalDiv B) (ha : AmpleFraction a.f B) :
    ∃ (C : Divisor X) (v : ℝ), AmpleCartier a.f C ∧ 0 ≤ C ∧
      (∃ δ : ℝ, 0 < δ ∧ δ • C ≤ Fraction B) ∧ 0 < v ∧ Nef a.f (K+B+v • C) := by
  obtain ⟨C,hC,hc,hδ⟩ := fractional_cartier_direction a.f B hb ha
  obtain ⟨v,hv,hu⟩ := Session1.coneBound a.f a.projective hx (Session1.ampleOfCartier hC) (K+B)
  have hr := Session1.realCartier hC.1
  refine ⟨C,v,hC,hc,hδ,hv, (nefCurveCriterion _ a.projective hx _
    (Session1.realAdd hq (Session1.realSmul hr v))).mpr fun Z hZ => ?_⟩
  have h := (neg_le_abs _).trans (hu Z.cls (Session1.curve_mem hZ))
  rw [linearDegree hx _ _ _ _ hq hr]
  simpa [Curve.cls,hq,hr] using neg_le_iff_add_nonneg'.mp h

end BCHM.Graphs
end
