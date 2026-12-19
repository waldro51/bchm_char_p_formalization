module

public import BCHM.Session2.LocalOrders
public import BCHM.Session2.DilutionRegular
import BCHM.Numerical
import BCHM.Session1.Linear
import BCHM.Divisors
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Bounded perturbations of increasing multiples of a fixed ample
divisor. The same estimate works for a finite set of Cartier directions,
or for a fixed support on a regular variety. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison
open Session1
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}

theorem boundedMargin [IsAlgClosed k] {ι : Type*} (s : Finset ι)
    (hx : IsNormal X.S) (hπ : ProjectiveOver π)
    (P : Divisor X) (ha : Ample π P)
    (m : ℕ → ℕ) (hm : StrictMono m) (J : ℕ → Divisor X) (hc : ∀ i, Cartier (J i))
    (L : ι → Divisor X) (hl : ∀ j, RCartier (L j))
    (u : ℕ → ι → ℝ) (b : ι → ℝ)
    (hb : ∃ N : ℕ, ∀ i ≥ N, (∀ j ∈ s, |u i j| ≤ b j) ∧
      m i • P - J i = ∑ j ∈ s, u i j • L j) : AmpleMargin π J := by
  obtain ⟨N,hN⟩ := hb
  have hp := ampleReal ha
  obtain ⟨_,_,A,hA,_⟩ := id ha
  have h := (hA 0).2
  have h₀ := realCartier h.1
  obtain ⟨c,hc₀,hc'⟩ := coneBound π hπ hx ha (A 0)
  choose d hd hbd using fun j => coneBound π hπ hx ha (L j)
  refine ⟨_,h,fun a => ?_⟩
  obtain ⟨M,hM⟩ := exists_nat_gt ((∑ j ∈ s, b j * d j) + a * c)
  refine ⟨max N M,fun i hi => ?_⟩
  obtain ⟨hu,he⟩ := hN i (le_of_max_le_left hi)
  have hm' : (∑ j ∈ s, b j * d j) + a * c ≤ (m i : ℝ) :=
    hM.le.trans (Nat.cast_le.mpr ((le_of_max_le_right hi).trans (hm.id_le i)))
  have hj := realCartier (hc i)
  rw [← Nat.cast_smul_eq_nsmul ℝ,sub_eq_add_neg,← neg_smul]
  apply (nefCurveCriterion π hπ hx _ (realAdd hj (realSmul h₀ (-a)))).mpr
  intro C hC
  have hf := hc' _ (curve_mem hC)
  simp only [Curve.cls,ite_eq_left h₀,ite_eq_left hp] at hf
  have hnn : 0 ≤ degree C P := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hf) hc₀
  have hbound : degree C (m i • P - J i) ≤ (∑ j ∈ s, b j * d j) * degree C P := by
    rw [he, degree_sum hx C _ _ (fun j => realSmul (hl j) (u i j)),Finset.sum_mul]
    refine Finset.sum_le_sum fun j hjs => ?_
    have hdeg := hbd j _ (curve_mem hC)
    simp only [Curve.cls,ite_eq_left (hl j),ite_eq_left hp] at hdeg
    rw [degree_smul hx C (hl j),mul_assoc]
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul (hu j hjs) hdeg (abs_nonneg _) ((abs_nonneg _).trans (hu j hjs)))
  rw [← Nat.cast_smul_eq_nsmul ℝ,sub_eq_add_neg,← neg_one_smul ℝ (J i),
    linearDegree hx C _ _ _ (realSmul hp _) hj,degree_smul hx C hp] at hbound
  rw [linearDegree hx C _ _ _ hj h₀]
  linarith only [hbound,mul_le_mul_of_nonneg_right hm' hnn,
    mul_le_mul_of_nonneg_left (abs_le.mp hf).2 (Nat.cast_nonneg (α := ℝ) a)]

theorem supportedMargin [IsAlgClosed k] (hx : IsNormal X.S)
    (hr : ∀ x : X.S, IsRegularLocalRing (X.S.presheaf.stalk x)) (hπ : ProjectiveOver π)
    (P : Divisor X) (ha : Ample π P) (m : ℕ → ℕ) (hm : StrictMono m)
    (J : ℕ → Divisor X) (hc : ∀ i, Cartier (J i))
    (B : Divisor X) (b : ℝ) (hb : ∀ i, -(b • B) ≤ m i • P - J i ∧ m i • P - J i ≤ b • B) :
    AmpleMargin π J := by
  refine boundedMargin B.support hx hπ P ha m hm J hc Prime.divisor
    (fun E => realCartier (Dilution.primeCartierOnRegular hx hr E))
    (fun i E => (m i • P - J i) E) (fun E => (b • B) E) ⟨0,fun i _ => ?_⟩
  let D := m i • P - J i
  have h (E : Prime X) : |D E| ≤ (b • B) E := abs_le.mpr ⟨(hb i).1 E,(hb i).2 E⟩
  refine ⟨fun E _ => h E,?_⟩
  ext E
  change D E = (∑ Q ∈ B.support, D Q • Q.divisor) E
  simp only [Finset.sum_apply', Finsupp.smul_apply, Prime.divisor,
    smul_eq_mul,Finsupp.single_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq']
  split
  · rfl
  · rename_i he
    have h0 := h E
    simpa [Finsupp.notMem_support_iff.mp he] using h0

theorem topIdealSection {D : Divisor X} {s : X.F} (h : s ∈ Sections D) :
    s ∈ IdealSections ⊤ D := by
  intro x
  obtain ⟨U,hU,hx,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  refine ⟨1, fun _ => 1, fun _ => s, fun _ => ⟨?_,h x⟩,by simp⟩
  exact ⟨⟨U,hU⟩,hx,1,by simp,by simp⟩

theorem localOfProduct (hx : IsNormal X.S) {x : X.S} {I : X.S.IdealSheafData}
    {D : Divisor X} {s : X.F} (h : ProductAt I D x s) : Local D x s := by
  obtain ⟨r,a,b,hab,rfl⟩ := h
  suffices ∀ t : Finset (Fin r), Local D x (∑ i ∈ t, a i * b i) from this _
  intro t
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .inl rfl
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    have hr : Local 0 x (a i) := by
      obtain ⟨V,hv,f,_,he⟩ := (hab i).1
      rw [← he]
      exact .inr fun P hP => by
        rw [Finsupp.zero_apply,add_zero]
        exact (Modification.identity X).pull_germ_nonneg P hP (X.S.presheaf.germ _ _ hv f)
    have hn : Local D x (-(a i*b i)) := by
      have h' : Local D x (a i*b i) := by simpa using localMul hr (hab i).2
      simpa [Local,ord] using h'
    simpa only [sub_neg_eq_add,add_comm] using localSub hx ih hn

/-- At a stalk, if a section trivializing the invertible sheaf is in
the span of global sections, at least one summand generates there.
The unit calculation is the one in Session1.BoundedPairing. -/
theorem generatedOfProduct (hx : IsNormal X.S) {D : Divisor X}
    (hc : Cartier D) (hg : GeneratedProduct ⊤ D) : Generated π D := by
  refine ⟨hc,fun V x _ => ?_⟩
  obtain ⟨W,t,hw,ht,he⟩ := hc x
  have ht' : LocalEquation D x t := ⟨W,hw,ht,he⟩
  have ht0 : Local D x t⁻¹ := .inr fun P hp => by
    simp [ord,he P (hp.mem_open W.isOpen hw)]
  have h : ProductAt ⊤ D x t⁻¹ := by
    obtain ⟨U,hU,hu,_⟩ := exists_isAffineOpen_mem_and_subset hw
    exact ⟨1,fun _ => 1,fun _ => t⁻¹,fun _ =>
      ⟨⟨⟨U,hU⟩,hu,1,by simp,by simp⟩,ht0⟩,by simp⟩
  obtain ⟨r,a,b,hab,hs⟩ := hg x _ h
  choose z hz using fun i => (hab i).1
  choose u hu using fun i => regFromEquation hx (localOfProduct hx ((hab i).2 x)) t ht'
  let R := X.S.presheaf.stalk x
  have heq : ∑ i, z i * u i = 1 := by
    apply IsFractionRing.injective R X.S.functionField
    rw [map_sum,map_one]
    calc
      _ = (∑ i, a i * b i) * t := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by rw [map_mul,hz,hu,mul_assoc]
      _ = 1 := by rw [← hs,inv_mul_cancel₀ ht]
  have hex : ∃ i, IsUnit (u i) := by
    by_contra! hn
    have hmem : ∑ i, z i*u i ∈ IsLocalRing.maximalIdeal R :=
      Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hn i)
    rw [heq] at hmem
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr hmem)
  obtain ⟨i,hi⟩ := hex
  refine ⟨b i,sectionOn.mpr (fun y _ => by
    rw [one_smul]; exact localOfProduct hx ((hab i).2 y)),?_⟩
  have hb : b i ≠ 0 := fun h0 => (Scheme.algebraMap_functionField_ne_zero hi.ne_zero)
    (by rw [hu,h0,zero_mul])
  obtain ⟨U,hU,f,hf⟩ := X.S.presheaf.exists_germ_eq (u i)
  have : Nonempty U := ⟨⟨x,hU⟩⟩
  have hf' : X.S.germToFunctionField U f = b i * t := by
    rw [← X.S.algebraMap_germ_eq_germToFunctionField hU,hf,hu]
  refine ⟨hb,W ⊓ X.S.basicOpen f,⟨hw,(X.S.mem_basicOpen _ _ hU).mpr (hf.symm ▸ hi)⟩,fun P hP => ?_⟩
  obtain ⟨hv,hu'⟩ := (X.S.mem_basicOpen'' f P.val).mp hP.2
  have ho := Scheme.ord_algebraMap_eq_zero_of_isUnit hu'
  rw [X.S.algebraMap_germ_eq_germToFunctionField hv,hf',Scheme.ord_mul hb ht] at ho
  rw [he P hP.1,Nat.cast_one,one_mul]
  unfold ord
  exact_mod_cast ho

end BCHM.Comparison
end
