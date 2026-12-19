module

public import BCHM.Session1.SystemsIndexComparison
public import BCHM.Session1.Volume
import BCHM.Session1.AmpleTwist
import BCHM.Session1.Polarization
import BCHM.Session1.CurveBounds
import BCHM.Session1.SystemsPrimitive
import BCHM.Session3.ValRegular
import BCHM.Numerical
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
/-! Integral functionals and the index theorem. Polarizing integral
degrees after a large ample twist gives an integral row after
multiplication by the dimension factorial. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.Bounded.Index
open Session1

private theorem leading_integer (P : Polynomial ℚ)
    (hp : ∀ᶠ m : ℕ in atTop, ∃ z : ℤ, P.eval (m:ℚ) = z) :
    ∃ z : ℤ, (P.natDegree.factorial : ℝ) * P.leadingCoeff = z := by
  have h (n : ℕ) : ∀ᶠ m : ℕ in atTop,
      ∃ z : ℤ, (fwdDiff (1:ℚ))^[n] P.eval (m:ℚ) = z := by
    induction n with
    | zero => exact hp
    | succ n ih =>
      filter_upwards [ih,(tendsto_add_atTop_nat 1).eventually ih] with m hm hm'
      obtain ⟨z,hz⟩ := hm
      obtain ⟨u,hu⟩ := hm'
      refine ⟨u-z,?_⟩
      rw [Function.iterate_succ_apply',fwdDiff,← Nat.cast_one (R := ℚ),← Nat.cast_add]
      exact_mod_cast (congrArg₂ (fun x y : ℚ => x-y) hu hz)
  obtain ⟨m,z,hz⟩ := (h P.natDegree).exists
  rw [Polynomial.fwdDiff_iter_degree_eq_factorial,Pi.smul_apply,Pi.natCast_apply,smul_eq_mul,
    mul_comm] at hz
  exact ⟨z,by exact_mod_cast hz⟩

variable {k : Type u} [Field k] [IsAlgClosed k] {W Z : Variety k} {n : ℕ}
    {π : W.S ⟶ Z.S} {H D A : Divisor W}

theorem diagonal_integer (hw : IsNormal W.S) (hp : IsHProjective W.toSpec)
    (I : IntersectionForm W n) (ha : AbsAmple D) (hd : Cartier D) :
    ∃ z : ℤ, I.value (fun _ => D) = z := by
  obtain ⟨P,he,_,hp'⟩ := ampleHilbertGrowth hw hp n I.dimension _ hd ha
  obtain ⟨z,hz⟩ := leading_integer P (hp'.mono fun m hm =>
    ⟨(hZero (m • D):ℤ),by rw [hm,Int.cast_natCast]⟩)
  have hl := (polynomial_limit P).const_mul (P.natDegree.factorial:ℝ)
  rw [hz,he] at hl
  refine ⟨z,tendsto_nhds_unique (I.normalized D hd ha) (hl.congr' ?_)⟩
  filter_upwards [hp'] with m hm
  rw [hm,Rat.cast_natCast,mul_div_assoc]

private theorem diff_integer {E : Type*} [AddCommSemigroup E] {S : E → Prop}
    {f : E → ℝ} (ha : ∀ a b, S a → S b → S (a+b))
    (hf : ∀ x, S x → ∃ z : ℤ, f x = z)
    {D : Fin n → E} (hD : ∀ i, S (D i)) {x : E} (hx : S x) :
    ∃ z : ℤ, Polar.diff f D x = z := by
  induction n generalizing x with
  | zero => exact hf _ hx
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih (fun i => hD i.succ) (ha _ _ hx (hD 0))
    obtain ⟨u,hu⟩ := ih (fun i => hD i.succ) hx
    exact ⟨z-u,by rw [Polar.diff,hz,hu,Int.cast_sub]⟩

theorem mixed_integer (hw : IsNormal W.S) (hp : IsHProjective W.toSpec)
    (hz : IsIso Z.toSpec) (hπ : ProjectiveOver π)
    (I : IntersectionForm W n) (hh : IntegralAmple π H)
    (G : Fin n → Divisor W) (hg : ∀ i, IntegralAmple π (G i)) :
    ∃ z : ℤ, (n.factorial:ℝ) * I.value G = z := by
  have add : ∀ D E, IntegralAmple π D → IntegralAmple π E → IntegralAmple π (D+E) :=
    fun _ _ => IntegralAmple.add
  have sep : Polar.Separate (IntegralAmple π) I.value := by
    intro A ha i D E hd he
    simpa only [one_smul,one_mul] using
      I.linear A i D E 1 (fun j => realCartier (ha j).1) (realCartier hd.1) (realCartier he.1)
  have he := Polar.diff_diagonal add sep hg hh
  rw [Polar.symSum_eq (I.symmetric G)] at he
  rw [← he]
  exact diff_integer add (fun A ha => diagonal_integer hw hp I ⟨Z,π,hz,hπ,ha.2⟩ ha.1) hg hh

omit [IsAlgClosed k] in
private theorem add_pair (hw : Graphs.Regular W) (I : IntersectionForm W (n+2))
    (H D A G : Divisor W) : I.pair H (D+A) G = I.pair H D G + I.pair H A G := by
  simpa only [one_smul,one_mul] using
    I.pair_linear (hw.realCartier H) (hw.realCartier D) (hw.realCartier A) (hw.realCartier G) 1

def row (hw : Graphs.Regular W) (I : IntersectionForm W (n+2)) (H A : Divisor W) :
    Divisor W →ₗ[ℝ] ℝ where
  toFun D := ((n+2).factorial:ℝ) * I.pair H D A
  map_add' D F := by rw [add_pair hw,mul_add]
  map_smul' t D := by
    have hz : I.pair H 0 A = 0 := by
      have h := add_pair hw I H 0 0 A
      rw [add_zero] at h
      exact (left_eq_add.mp h)
    have h := I.pair_linear (hw.realCartier H) (hw.realCartier 0)
      (hw.realCartier D) (hw.realCartier A) t
    rw [zero_add,hz,zero_add] at h
    simp only [h,RingHom.id_apply,smul_eq_mul,mul_left_comm]

omit [IsAlgClosed k] in
theorem row_comm (hw : Graphs.Regular W) (I : IntersectionForm W (n+2))
    (H A D : Divisor W) : row hw I H A D = row hw I H D A :=
  congrArg _ (I.pair_comm H D A)

private theorem integer_of_twist (hw : Graphs.Regular W)
    (hz : IsIso Z.toSpec) (hh : IntegralAmple π H)
    (F : Divisor W →ₗ[ℝ] ℝ) (h : ∀ G, IntegralAmple π G → ∃ z : ℤ, F G = z)
    (hc : Cartier D) : ∃ z : ℤ, F D = z := by
  obtain ⟨m,hm,ha⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (ample_twists hw.normal hz hh hc)).exists
  obtain ⟨z,hz⟩ := h _ ha
  obtain ⟨y,hy⟩ := h _ (hh.multiple hm)
  rw [map_add,hy] at hz
  exact ⟨z-y, by rw [Int.cast_sub];exact eq_sub_of_add_eq hz⟩

theorem row_integer (hw : Graphs.Regular W) (hp : IsHProjective W.toSpec)
    (I : IntersectionForm W (n+2)) (ha : AbsAmple H) (hc : Cartier H)
    (hA : Cartier A) (hD : IntegralDiv D) : ∃ z : ℤ, row hw I H A D = z := by
  obtain ⟨Z,π,hz,hπ,h⟩ := ha
  have hh : IntegralAmple π H := ⟨hc,h⟩
  refine integer_of_twist hw hz hh _ (fun F hf => ?_) (hw.integralCartier D hD)
  rw [row_comm]
  refine integer_of_twist hw hz hh _ (fun G hg => ?_) hA
  exact mixed_integer hw.normal hp hz hπ I hh
    (Fin.cons G (Fin.cons F (fun _ => H))) (by
      simp only [Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ]
      exact ⟨hg,hf,fun _ => hh⟩)

private theorem nefOfAmple (hw : IsNormal W.S) (hz : IsIso Z.toSpec)
    (hπ : ProjectiveOver π) (h : IntegralAmple π H) : AbsNef H := by
  refine ⟨realCartier h.1,fun C => ?_⟩
  have hv : C.Vertical π := fun _ _ => Z.toSpec.homeomorph.injective (Subsingleton.elim _ _)
  by_cases he : C.cls = 0
  · exact (show degree C H = 0 by simpa [Curve.cls,realCartier h.1] using congrFun he H).ge
  simpa [Curve.cls,realCartier h.1] using
    (ample_positive π hπ hw h.2 C.cls (curve_mem hv) he).le

theorem row_trivial (hw : Graphs.Regular W) (hp : IsHProjective W.toSpec)
    (I : IntersectionForm W (n+2)) (ha : AbsAmple H) (hc : Cartier H)
    (hA : Cartier A) (hd : AbsTrivial D) : row hw I H A D = 0 := by
  obtain ⟨Z,π,hz,hπ,h⟩ := ha
  have hh : IntegralAmple π H := ⟨hc,h⟩
  have hn : AbsNef D := ⟨hd.1,fun C => (hd.2 C).ge⟩
  have hm : AbsNef ((-1:ℝ) • D) := by
    refine ⟨realSmul hd.1 _,fun C => ?_⟩
    rw [degree_smul hw.normal C hd.1,hd.2 C,mul_zero]
  have hf := nefOfAmple hw.normal hz hπ hh
  have aux (A : Divisor W) (h : IntegralAmple π A) : row hw I H A D = 0 := by
    have hl (G) (hG : AbsNef (X := W) G) : 0 ≤ row hw I H A G :=
      mul_nonneg (Nat.cast_nonneg _) (mixedNef hw.normal hp I
        (Fin.cons G (Fin.cons A (fun _ => H))) (by
          simp only [Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ]
          exact ⟨hG,nefOfAmple hw.normal hz hπ h,fun _ => hf⟩))
    have hu := hl _ hm
    rw [neg_one_smul,map_neg,neg_nonneg] at hu
    exact le_antisymm hu (hl _ hn)
  obtain ⟨m,hm,ha⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (ample_twists hw.normal hz hh hA)).exists
  have ht := aux _ ha
  rw [row_comm,map_add,row_comm _ _ _ D (m • H),aux _ (hh.multiple hm),add_zero,row_comm] at ht
  exact ht

/-- Rows indexed by the polarization, the canonical divisor and
the exceptional divisors recover numerical triviality on their span. -/
theorem tests (hw : Graphs.Regular W) (hp : IsHProjective W.toSpec)
    (I : IntersectionForm W (n+2)) (ha : AbsAmple H) (hc : Cartier H)
    {L : Divisor W} (hL : IntegralDiv L) (E : Finset (Prime W)) :
    Tests (fun j : ({H,L} ∪ E.image Prime.divisor : Finset (Divisor W)) =>
      row hw I H j.val) L E := by
  let R := ({H,L} ∪ E.image Prime.divisor : Finset (Divisor W))
  have hmem (j : R) : Cartier j.val := by
    rcases Finset.mem_union.mp j.property with h|h
    · rcases Finset.mem_insert.mp h with h|h
      · rwa [h]
      rw [Finset.mem_singleton.mp h]
      exact hw.integralCartier L hL
    obtain ⟨P,_,he⟩ := Finset.mem_image.mp h
    rw [← he]
    exact hw.integralCartier _ (integralPrime _)
  refine ⟨fun j D hD => row_integer hw hp I ha hc (hmem j) hD,
    fun j D hD => row_trivial hw hp I ha hc (hmem j) hD,fun t c h => ?_⟩
  let M := t • L + ∑ i, c i • i.val.divisor
  have h0 : row hw I H H M = 0 := h ⟨H,by simp⟩
  have h1 : row hw I H M L = 0 := (row_comm _ _ _ _ _).trans (h ⟨L,by simp⟩)
  have h2 (i : E) : row hw I H M i.val.divisor = 0 :=
    (row_comm _ _ _ _ _).trans (h ⟨i.val.divisor,
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ i.property)⟩)
  have h3 : row hw I H M M = 0 := by
    change row hw I H M (t • L + ∑ i, c i • i.val.divisor) = 0
    simp only [map_add,map_sum,map_smul,h1,h2,smul_zero,Finset.sum_const_zero,add_zero]
  have hz : ((n+2).factorial:ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
  have hh : I.pair H H M = 0 := by
    rw [I.pair_comm]
    exact (mul_eq_zero.mp (show ((n+2).factorial:ℝ) * I.pair H M H = 0 from h0)).resolve_left hz
  exact (numericalIndex hw.normal hp I H M ha hc (hw.realCartier M) hh).2.mp
    ((mul_eq_zero.mp (show ((n+2).factorial:ℝ) * I.pair H M M = 0 from h3)).resolve_left hz)
end BCHM.Bounded.Index
end
