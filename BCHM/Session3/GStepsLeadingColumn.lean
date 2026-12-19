module

public import BCHM.Session3.GStepsLeadingChart
import BCHM.Session3.GStepsBalanced
import BCHM.Session2.Shifts
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! The leading column of a point ideal uses all linear combinations
of its generators. Taking the whole span simultaneously attains the
two prescribed minima without fixing either minimizing generator. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.SystemGap
open Inversion Comparison Bounded
variable {k : Type u} [Field k] {T : Variety k} {Y : Chart T}
    {p n : ℕ} {C : ChartFrame Y} {V : Target C.setup}

attribute [local instance] Variety.scalars

variable {u : T.F → ℝ} {A : Subalgebra k T.F} {R : Transform V}
    {Λ : Divisor V.T} {L : LeadingChart V.K.K Λ A}
    {I : Finset T.F} {f g : T.F} {b : ℚ}

theorem ideal_minimum (hi : I.Nonempty) (hz : 0 ∉ I) (v : T.F → ℝ) :
    ∃ f ∈ I, f ≠ 0 ∧ v f = idealOrder I v := by
  obtain ⟨f,hf,hmin⟩ := Finset.exists_min_image I v hi
  have h0 : f ≠ 0 := by rintro rfl; exact hz hf
  have h : IsLeast {t | ∃ f ∈ (I : Set T.F), f ≠ 0 ∧ t = v f} (v f) := by
    refine ⟨⟨_,hf,h0,rfl⟩,?_⟩
    rintro _ ⟨g,hg,_,rfl⟩
    exact hmin _ hg
  exact ⟨f,hf,h0,h.csInf_eq.symm⟩

theorem ideal_single (hf : f ≠ 0) (v : T.F → ℝ) : idealOrder ({f} : Finset T.F) v = v f := by
  obtain ⟨g,hg,-,he⟩ := ideal_minimum (Finset.singleton_nonempty f) (by simp [hf.symm]) v
  rw [Finset.mem_singleton.mp hg] at he
  exact he.symm

theorem span_subset (he : (A : Set T.F) = Y.C) (hI : (I : Set T.F) ⊆ Y.C) :
    spanOf T I ⊆ Y.C := by
  rw [in_span,← he]
  exact Submodule.span_le.mpr (show (I : Set T.F) ⊆ (A.toSubmodule : Set T.F) by
    rw [← he] at hI; exact hI)

theorem Transform.ratio (R : Transform V)
    (hf : f ∈ Y.C) (hf0 : f ≠ 0) (hg : g ∈ Y.C) (hg0 : g ≠ 0)
    {l : T.F →ₗ[k] V.T.F} (hl : Leads V (Y.ι g)⁻¹ l) (hle : Y.v g ≤ Y.v f) :
    (l f = 0 ↔ Y.v g < Y.v f) ∧
      (Y.v f = Y.v g → Principal (R.G f - R.G g) (l f)) := by
  have hm := R.residual _ hf hf0
  have hn := R.residual _ hg hg0
  have he : ord Y.S (Y.ι f*(Y.ι g)⁻¹) = ord Y.S (Y.ι f) - ord Y.S (Y.ι g) := by
    rw [← div_eq_mul_inv,ord,Scheme.ord_div _ hm.2.1 hn.2.1]
    rfl
  have hle' : ord Y.S (Y.ι g) ≤ ord Y.S (Y.ι f) := Int.cast_le.mp hle
  obtain ⟨hz,hs⟩ := hl.test hf0 (inv_ne_zero hn.2.1) (by omega)
  refine ⟨hz.trans ?_,fun heq => ?_⟩
  · rw [he,sub_pos,Chart.v,Chart.v,Int.cast_lt]
  have heq' : ord Y.S (Y.ι f) = ord Y.S (Y.ι g) := Int.cast_injective (α := ℝ) heq
  obtain ⟨s,hs,hs0,he'⟩ := hs (by omega)
  have h := (corresponding (R.shift _ hf hf0)).sub (corresponding (R.shift _ hg hg0))
  rw [heq',sub_sub_sub_cancel_right,sub_sub_sub_cancel_right] at h
  rw [he']
  rw [← div_eq_mul_inv] at hs
  exact h.equation (principal_ratio hm hn heq) hs hs0

theorem column_of_span (he : (A : Set T.F) = Y.C) (hL : Represents R u Λ L)
    (hq : Y.Q u 1) (hv : Y.Q Y.v Y.q)
    (hi : I.Nonempty) (hz : 0 ∉ I) (hI : (I : Set T.F) ⊆ Y.C)
    (hu : idealOrder I u = (b:ℝ)) :
    ∃ (d : ℤ) (M : Mark V.T), (d:ℝ) = idealOrder I Y.v ∧
      LeadingColumn L M d b ∧ (1 : V.T.F) ∈ M.V ∧ marked V M.G ∧
      (∃ g ∈ I, M.G = R.G g) ∧
      ∀ f ∈ spanOf T I, f ≠ 0 → Y.v f = idealOrder I Y.v →
        ∃ s ∈ M.V, Principal (R.G f-M.G) s := by
  obtain ⟨g,hg,hg0,hg'⟩ := ideal_minimum hi hz Y.v
  obtain ⟨z,hz',hz0,hz''⟩ := ideal_minimum hi hz u
  let d := ord Y.S (Y.ι g)
  let U := Submodule.span k (I : Set T.F)
  let S := U.comap A.val.toLinearMap
  have hgC := hI hg
  have memA {a : T.F} (ha : a ∈ Y.C) : a ∈ A := by
    change a ∈ (A : Set T.F)
    rwa [he]
  have hS : Module.Finite k S := by
    have := Module.Finite.span_of_finite k I.finite_toSet
    let j : S →ₗ[k] U := (A.val.toLinearMap.comp S.subtype).codRestrict U (fun x => x.property)
    apply Module.Finite.of_injective j
    intro x y e
    have h : (j x).val = (j y).val := congrArg Subtype.val e
    exact Subtype.ext (Subtype.ext h)
  have mem (x : A) (h : x ∈ S) : x.val ∈ spanOf T I := by rw [in_span]; exact h
  have neq (x : A) (h : x ≠ 0) : x.val ≠ 0 := fun e => h (Subtype.ext e)
  obtain ⟨l,hl⟩ := leads_exists V (Y.ι g)⁻¹
  let l' := l.comp A.val.toLinearMap
  let W := S.map l'
  have htest (x : A) (hx : x ∈ S) (h0 : x ≠ 0) :
      (l' x = 0 ↔ d < L.a x) ∧ (L.a x = d → Principal (L.G x - R.G g) (l' x)) := by
    have hxC : x.val ∈ Y.C := he ▸ x.property
    have hle := Y.span_order hv (mem x hx) (neq _ h0)
    have h := R.ratio hxC (neq _ h0) hgC hg0 hl (hg'.trans_le hle)
    rw [hL.order,hL.shift]
    change (l x.val = 0 ↔ d < ord Y.S (Y.ι x.val)) ∧
      (ord Y.S (Y.ι x.val) = d → Principal (R.G x.val - R.G g) (l x.val))
    simpa only [d,Chart.v,Int.cast_lt,Int.cast_inj] using h
  have hunit : (1 : V.T.F) ∈ W := by
    refine ⟨⟨g,memA hgC⟩,show g ∈ U from Submodule.subset_span hg,?_⟩
    change l g = 1
    rw [hl g 1 (by rw [mul_inv_cancel₀ ((map_ne_zero _).mpr hg0)]; exact restrictUnit _),map_one]
  have hne : W ≠ ⊥ := by
    intro hw
    rw [hw,Submodule.mem_bot] at hunit
    exact one_ne_zero hunit
  have heff (s : V.T.F) (hs : s ∈ W) (hs0 : s ≠ 0) (P : Prime V.T) :
      0 ≤ R.G g P + (ord P s:ℝ) := by
    obtain ⟨x,hx,rfl⟩ := hs
    have h0 : x ≠ 0 := fun e => hs0 (e ▸ map_zero _)
    have hle : d ≤ L.a x := by
      rw [hL.order]
      exact Int.cast_le (R := ℝ) |>.mp (hg'.trans_le (Y.span_order hv (mem x hx) (neq _ h0)))
    have hp := (htest x hx h0).2 (le_antisymm (le_of_not_gt (mt (htest x hx h0).1.mpr hs0)) hle)
    rw [← hp.2,Finsupp.sub_apply,add_sub_cancel,hL.shift]
    exact R.positive _ (he ▸ x.property) (neq _ h0) P
  let M : Mark V.T := ⟨R.G g,W,Module.Finite.map _ _,hne,(R.shift _ hgC hg0).1,heff⟩
  refine ⟨d,M,hg',⟨S,l',hS,rfl,?_,?_,htest⟩,hunit,R.mark _ hgC hg0,⟨g,hg,rfl⟩,?_⟩
  · refine ⟨⟨⟨g,memA hgC⟩,show g ∈ U from Submodule.subset_span hg,
      fun e => hg0 (congrArg Subtype.val e),hL.order _⟩,?_⟩
    rintro _ ⟨x,hx,h0,rfl⟩
    rw [hL.order]
    exact Int.cast_le (R := ℝ) |>.mp (hg'.trans_le (Y.span_order hv (mem x hx) (neq _ h0)))
  · refine ⟨⟨⟨z,memA (hI hz')⟩,show z ∈ U from Submodule.subset_span hz',
      fun e => hz0 (congrArg Subtype.val e),(hL.value _).trans (hz''.trans hu)⟩,?_⟩
    rintro _ ⟨x,hx,h0,rfl⟩
    rw [hL.value,← hu]
    exact Y.span_order hq (mem x hx) (neq _ h0)
  · intro f hf hf0 ho
    have hfC := span_subset he hI hf
    refine ⟨l f,⟨⟨f,memA hfC⟩,?_,rfl⟩,
      (R.ratio hfC hf0 hgC hg0 hl (by rw [ho,hg'])).2 (ho.trans hg'.symm)⟩
    rw [in_span] at hf
    exact hf

end BCHM.Graphs.SystemGap
end
