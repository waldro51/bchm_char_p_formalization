module

public import BCHM.Session1.ProjectiveAmple
public import BCHM.Session4.ExPullback
import BCHM.Session1.CurveBounds
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4
open Session1
variable {k : Type u} [Field k] {X Y U W : Variety k} {π : X.S ⟶ U.S}

variable [IsAlgClosed k]

private theorem antiNegative (hx : IsNormal X.S) {D : Divisor X} (hd : RCartier D)
    (ha : Ample π (-D)) (C : Curve X) (hc : C.Vertical π) : degree C D < 0 := by
  obtain ⟨r, c, A, hA, he⟩ := ha
  have hn : 0 < degree C (-D) := by
    rw [he, degree_sum hx C _ _ (fun i => realSmul (realCartier (hA i).2.1) _)]
    have hlin (i) : degree C (c i • A i) = c i * degree C (A i) :=
      degree_smul hx C (realCartier (hA i).2.1) _
    simp_rw [hlin]
    exact Finset.sum_pos (fun i _ => mul_pos (hA i).1 (ample_degree hx (hA i).2 hc))
      Finset.univ_nonempty
  rwa [degreeNeg hx C hd,neg_pos] at hn

private theorem evalSmul (hx : IsNormal X.S) {D : Divisor X} (hd : RCartier D) (t : ℝ)
    {α : CurveClass X} (hα : α ∈ Cone π) : α (t • D) = t * α D := by
  have hzero : α 0 = 0 := by
    simpa using (cone_linear hx (realZero (X := X)) realZero 1 hα).symm
  simpa only [zero_add, hzero] using cone_linear hx realZero hd t hα

private theorem rankLine (hx : IsNormal X.S) (hr : RankOne π)
    {D : Divisor X} (hd : RCartier D) (ha : Ample π (-D)) :
    (∃ C : Curve X, C.Vertical π) ∧
    ∀ M, RCartier M → ∃ t : ℝ, NumEq π M (t • D) := by
  obtain ⟨H,hH,hne,h⟩ := hr
  have hex : ∃ C : Curve X, C.Vertical π := by
    by_contra! hn
    exact hne (by rw [NumEq,sub_zero]; exact ⟨hH,fun C hc => (hn C hc).elim⟩)
  refine ⟨hex,fun M hm => ?_⟩
  obtain ⟨C,hc⟩ := hex
  obtain ⟨s,hs⟩ := h D hd
  obtain ⟨u,hu⟩ := h M hm
  have hs' : s ≠ 0 := by
    have hh := degree_eq hx hd (realSmul hH s) hs hc
    rw [degree_smul hx C hH] at hh
    intro hz
    rw [hz,zero_mul] at hh
    exact (antiNegative hx hd ha _ hc).ne hh
  refine ⟨u/s,realSub hm (realSmul hd _),fun T ht => ?_⟩
  rw [degreeSub hx _ hm (realSmul hd _),degree_smul hx _ hd,
    degree_eq hx hd (realSmul hH s) hs ht,degree_eq hx hm (realSmul hH u) hu ht,
    degree_smul hx _ hH,degree_smul hx _ hH,← mul_assoc,div_mul_cancel₀ _ hs',sub_self]

theorem preservedRay (hπ : ProjectiveOver π) (hx : IsNormal X.S) (hf : QFactorial X)
    (hr : RankOne π) (φ : BirationalContraction π) (hs : SmallMap φ) (hy : QFactorial φ.Y)
    {D G : Divisor X} {J L : Divisor φ.Y}
    (ha : Ample π (-D)) (hb : Ample π (-G)) (hd : TransformsTo φ D J) (hg : TransformsTo φ G L)
    (hn : Nef φ.ρ J) : Ample φ.ρ L := by
  have hD := realCartierOfFactorial hf D
  have hG := realCartierOfFactorial hf G
  have hL := realCartierOfFactorial hy L
  obtain ⟨⟨C,hc⟩,hm⟩ := rankLine hx hr hD ha
  have hnum {M : Divisor X} {T : Divisor φ.Y} (ht : TransformsTo φ M T) :
      ∃ t : ℝ, NumEq π M (t • D) ∧ NumEq φ.ρ T (t • J) := by
    obtain ⟨t,he⟩ := hm M (realCartierOfFactorial hf M)
    have ht' : TransformsTo φ (t • D) (t • J) := fun E P Q hP hQ => by
      rw [Finsupp.smul_apply,Finsupp.smul_apply,hd E P Q hP hQ]
    exact ⟨t,he,(smallNumerical π hπ hx φ hs hf hy _ _ _ _ ht ht').1.mp he⟩
  obtain ⟨u,hu,hu'⟩ := hnum hg
  have hu0 : 0 < u := by
    have hm' := antiNegative hx hG hb _ hc
    rw [degree_eq hx hG (realSmul hD _) hu hc,degree_smul hx C hD] at hm'
    exact pos_of_mul_neg_left hm' (antiNegative hx hD ha _ hc).le
  obtain ⟨A,hA,_⟩ := effectiveAmple φ.normal φ.projective
  let ψ : BirationalContraction φ.ρ :=
    ⟨X,hx,π,hπ,φ.W,φ.normalW,φ.b,φ.a,φ.overBase.symm,hs⟩
  obtain ⟨M,hM,_⟩ := transformUnique φ.normal ψ A
  have hM' : TransformsTo φ M A := fun E P Q hp hq => (hM E Q P hq hp).symm
  obtain ⟨t,_,ht⟩ := hnum hM'
  refine (ampleConeCriterion _ φ.projective φ.normal _ hL).mpr fun α hα hne => ?_
  have hJ : 0 < α J := by
    have hpos := (ampleConeCriterion _ φ.projective φ.normal _ (realCartier hA.1)).mp
      (ampleOfCartier hA) α hα hne
    rw [cone_eq (realCartier hA.1) (realSmul hn.1 _)
      (fun _ hv => degree_eq φ.normal (realCartier hA.1) (realSmul hn.1 _) ht hv) hα,
      evalSmul φ.normal hn.1 t hα] at hpos
    refine lt_of_le_of_ne (cone_nonneg hn.1
      ((nefCurveCriterion _ φ.projective φ.normal _ hn.1).mp hn) hα) (fun hz => ?_)
    simp [← hz] at hpos
  rw [cone_eq hL (realSmul hn.1 _) (fun _ hv =>
    degree_eq φ.normal hL (realSmul hn.1 _) hu' hv) hα,evalSmul φ.normal hn.1 u hα]
  exact mul_pos hu0 hJ

end BCHM.Session4
end
end
