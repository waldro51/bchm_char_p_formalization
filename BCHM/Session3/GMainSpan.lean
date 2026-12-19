module
public import BCHM.Session3.GMainPointTrace
import BCHM.Session3.GMainTransforms
import BCHM.Session3.AmpleModels
import BCHM.Session1.ProjectiveAmple
import BCHM.Session4.DirAmple
import BCHM.GraphsSteps
import BCHM.Bridge
import BCHM.Numerical
import Mathlib.Tactic.Linarith

/-! The floor spans the numerical space after successive base restrictions
and contractions. Consequently a nef endpoint yields an ample integral
divisor with the same support as its charged adjoint. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
open Session1 Session3 Session3.Models
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y W V : Variety k}
    {a : Modification X W} {z : W.S} {K B C E L : Divisor X}

def FloorSpan (a : Modification X W) (B : Divisor X) : Prop :=
  ∀ D : Divisor X, ∃ A, NumEq a.f D A ∧ ∀ P, A P ≠ 0 → B P = 1

theorem FloorSpan.of_primes (hf : QFactorial X) {r : ℕ} {e : Fin r → Prime X}
    (h : Spanning a e) (hb : ∀ i, B (e i) = 1) : FloorSpan a B := by
  intro D
  obtain ⟨t,ht⟩ := h D (realCartierOfFactorial hf _)
  refine ⟨_,ht,fun P hP => ?_⟩
  by_contra hn
  apply hP
  rw [Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun i _ => by
    have hne : e i ≠ P := by rintro he; exact hn (he ▸ hb i)
    simp [Prime.divisor,hne]

theorem FloorSpan.restrict (h : FloorSpan a B) (b : Modification Y V)
    (i : Y.S ⟶ X.S) (j : V.S ⟶ W.S) [IsOpenImmersion i] [IsOpenImmersion j]
    (hi : i ≫ X.toSpec = Y.toSpec) (he : i ≫ a.f = b.f ≫ j)
    (hx : IsNormal X.S) (hy : IsNormal Y.S) (hf : QFactorial Y) :
    FloorSpan b (Open.divisor i B) := by
  intro D
  let A := D.embDomain (Open.prime i)
  obtain ⟨G,hG,hb⟩ := h A
  refine ⟨Open.divisor i G,⟨realCartierOfFactorial hf _,fun Z hv => ?_⟩,
    fun P => hb (Open.prime i P)⟩
  have e : D - Open.divisor i G = Open.divisor i (A-G) := by
    ext P
    simp only [A,Open.coeff,Finsupp.sub_apply,Finsupp.embDomain_apply_self]
  rw [e,Discard.degree_open hx hy i hi Z _ hG.1]
  exact hG.2 _ (Discard.vertical i hi j he hv)

theorem FloorSpan.transform (h : FloorSpan a B)
    {π : X.S ⟶ V.S} (φ : BirationalContraction π) (hx : IsNormal X.S)
    (b : Modification φ.Y W) (he : φ.a.f ≫ a.f = φ.b.f ≫ b.f)
    (hf : QFactorial φ.Y) {B' : Divisor φ.Y}
    (hb : TransformsTo φ B B') : FloorSpan b B' := by
  let ψ : BirationalContraction a.f :=
    ⟨φ.Y,φ.normal,b.f,b.projective,φ.W,φ.normalW,φ.a,φ.b,he,φ.noExtraction⟩
  obtain ⟨j,_,ht⟩ := surviving_primes_over hx ψ
  intro D
  let M := D.embDomain j
  have hm : TransformsTo ψ M D := (ht _ _).mpr fun Q =>
    (Finsupp.embDomain_apply_self _ _ _).symm
  obtain ⟨A,hA,hfl⟩ := h M
  obtain ⟨G,hG,_⟩ := transformUnique hx ψ A
  refine ⟨G,numerical_transform a.f hx hf hm hG hA,fun P hP => ?_⟩
  rw [(ht _ _).mp hG] at hP
  exact ((ht _ _).mp hb P).trans (hfl _ hP)

/-- Clear denominators only after choosing an ample expansion. A single
linear functional makes all expansion coefficients integral and positive
and preserves the exact support. -/
theorem ample_same_support (a : Modification X W) {D : Divisor X}
    (ha : Ample a.f D) (hp : 0 ≤ D) :
    ∃ A : Divisor X, AmpleCartier a.f A ∧ 0 ≤ A ∧ ∀ P, A P = 0 ↔ D P = 0 := by
  obtain ⟨n,c,J,hJ,he⟩ := ha
  let R := Finset.univ.image c
  let S := R ∪ D.support.image (fun P => D P)
  have hs : ∀ x ∈ S, 0 < x := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact (hJ i).1
    obtain ⟨P,h,rfl⟩ := Finset.mem_image.mp hx
    exact lt_of_le_of_ne (hp P) (Finsupp.mem_support_iff.mp h).symm
  obtain ⟨φ,hφ,hi⟩ := integerWeights S R hs
  have hc (i : Fin (n+1)) : c i ∈ R := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  choose l hl hl' using fun i =>
    positiveIndex φ (hφ _ (Finset.mem_union_left _ (hc i))) (hi _ (hc i))
  have pos (P) (hP : D P ≠ 0) : 0 < mapped φ D P := by
    rw [mappedApply]
    exact_mod_cast hφ _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.mpr hP)))
  have zero (P) (hP : D P = 0) : mapped φ D P = 0 := by simp [mappedApply,hP]
  refine ⟨mapped φ D,?_,fun P => ?_,fun P => ⟨fun h => ?_,zero P⟩⟩
  · rw [he,map_sum]
    refine sumAmpleCartier _ _ (fun i => ?_) Finset.univ_nonempty
    rw [mappedCartier φ (hJ i).2.1 (show φ (c i) = ((l i : ℤ) : ℚ) by simpa using hl' i),
      natCast_zsmul]
    exact natAmpleCartier (hJ i).2 (hl i)
  · by_cases hP : D P = 0
    · exact (zero P hP).symm.le
    exact (pos P hP).le
  · exact by_contra fun hP => (pos P hP).ne' h

theorem PointTrace.nef_finite (t : PointTrace a z K B C E L)
    (h : FloorSpan a B) (hx : IsNormal X.S) (hf : QFactorial X)
    (hw : IsNormal W.S) (ha : IsAffine W.S) (hn : Nef a.f (K+B)) :
    FiniteType X {f | ∀ P : Prime X, B P ≠ 1 → 0 ≤ ord P f} := by
  have rc := realCartierOfFactorial hf
  have hnum := (t.form hx hf).num
  have he : Nef a.f E := by
    apply (nefCurveCriterion _ a.projective hx _ (rc _)).mpr
    intro Z hv
    rw [← degree_eq hx (rc _) (rc _) hnum hv]
    exact (nefCurveCriterion _ a.projective hx _ (rc _)).mp hn Z hv
  obtain ⟨D,hD,_⟩ := Session1.effectiveAmple hx a.projective
  obtain ⟨A,hA,hfl⟩ := h D
  obtain ⟨r,hr,hpos,hzero⟩ := positive_perturbation E A
    (fun P hP => (t.floor P).mpr (hfl P hP))
  have hA' : Ample a.f ((r:ℝ) • A) := by
    apply (ampleConeCriterion _ a.projective hx _ (rc _)).mpr
    intro α hα hne
    have hzero : α 0 = 0 := by
      have hz := cone_linear hx (rc 0) (rc 0) 1 hα
      simp only [smul_zero,zero_add,one_mul] at hz
      linarith
    have hscale : α ((r:ℝ) • A) = (r:ℝ) * α A := by
      simpa only [zero_add,hzero] using cone_linear hx (rc 0) (rc A) (r:ℝ) hα
    rw [hscale]
    apply mul_pos (by exact_mod_cast hr)
    rw [← cone_eq (rc _) (rc _) (fun _ h => degree_eq hx (rc _) (rc _) hA h) hα]
    exact ample_positive _ a.projective hx (ampleOfCartier hD) α hα hne
  have ha' : Ample a.f (E+(r:ℝ) • A) := by
    rw [add_comm]
    exact ampleAddNef _ a.projective hx _ _ hA' he
  have hp (P) : 0 ≤ (E+(r:ℝ) • A) P ∧ ((E+(r:ℝ) • A) P = 0 ↔ B P ≠ 1) := by
    by_cases hP : 0 < E P
    · exact ⟨(hpos P hP).le,iff_of_false (hpos P hP).ne' (not_not.mpr ((t.floor P).mp hP))⟩
    have hE := le_antisymm (not_lt.mp hP) (t.effective P)
    exact ⟨(hzero P hE).symm.le,iff_of_true (hzero P hE) (mt (t.floor P).mpr hP)⟩
  obtain ⟨G,hG,hg,hI⟩ := ample_same_support a ha' (fun P => (hp P).1)
  have hi : IntegralDiv G := by
    intro P
    obtain ⟨V,t,hm,_,ho⟩ := hG.1 P.val
    exact ⟨_,ho P hm⟩
  have hfg := semiampleAlgebra a.projective hx _ (Directed.ample_multiple hx G hG)
  have hfin := evaluateAtOne a hx ha hw G hg hi hfg
  have hz (P) : G P = 0 ↔ B P ≠ 1 := (hI P).trans (hp P).2
  simpa only [hz] using hfin

end BCHM.Graphs
end
