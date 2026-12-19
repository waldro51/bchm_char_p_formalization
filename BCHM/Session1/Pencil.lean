module

public import BCHM.Session1.DegreeDiagonal
import BCHM.Session1.JetLength
import BCHM.Session1.ProjectiveAmple
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A pencil with no fixed divisorial component. The dimension estimate is
the two-section Koszul argument on rational functions. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Stacks.HProjective
open scoped Classical Topology
universe u
namespace BCHM.Session1.Top
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}
  {n : ℕ} {D H : Divisor X}

def Pencil (H : Divisor X) : Prop :=
  0 ≤ H ∧ ∃ s : X.F, s ≠ 0 ∧ ∀ P : Prime X,
    0 ≤ (ord P s : ℝ) + H P ∧ (H P ≠ 0 → (ord P s : ℝ) + H P = 0)

lemma order {s : X.F} (hs : s ≠ 0) :
    IsSection H ⊤ 1 s ↔ ∀ P, 0 ≤ (ord P s : ℝ) + H P := by
  simpa using unroundedSectionTest H ⊤ 1 s hs

lemma pencil_of_free [Infinite k] (hx : IsNormal X.S) (hh : BB.AffineSystem H)
    (hn : 0 ≤ H) : Pencil H := by
  let M := sections H 1
  let W : Option H.support → Submodule k M
    | none => ⊥
    | some P => (sections (H-P.val.divisor) 1).comap M.subtype
  have hw : ∀ i, W i ≠ ⊤ := by
    intro i h
    have ht (t : X.F) (hs : IsSection H ⊤ 1 t) :
        (⟨t,Submodule.subset_span hs⟩ : M) ∈ W i := by rw [h]; exact Submodule.mem_top
    cases i with
    | none =>
      obtain ⟨t,V,_,ht0,hs,_⟩ := hh.2 (genericPoint X.S)
      exact ht0 (congrArg Subtype.val ((Submodule.mem_bot k).mp (ht t hs)))
    | some P =>
      obtain ⟨t,V,hv,ht0,hs,_,hg⟩ := hh.2 P.val.val
      have hl := (order ht0).mp (section_span_mem hx (H-P.val.divisor) t (ht t hs)) P.val
      obtain ⟨_,Z,hz,h⟩ := (hg _).mp hv
      have he := h P.val hz
      simp only [Finsupp.sub_apply,Prime.divisor,Finsupp.single_eq_same] at hl
      rw [Nat.cast_one,one_mul] at he
      linarith
  obtain ⟨s,hs⟩ := Submodule.exists_forall_notMem_of_forall_ne_top W hw
  have hs0 : s.val ≠ 0 := fun h => hs none ((Submodule.mem_bot k).mpr (Subtype.ext h))
  have h := (order hs0).mp (section_span_mem hx H s s.property)
  refine ⟨hn,s,hs0,fun P => ⟨h P,fun hp => ?_⟩⟩
  refine le_antisymm (not_lt.mp fun hpos => hs (some ⟨P,Finsupp.mem_support_iff.mpr hp⟩) ?_) (h P)
  change s.val ∈ sections (H-P.divisor) 1
  apply Submodule.subset_span
  refine (order hs0).mpr fun Q => ?_
  rw [Finsupp.sub_apply,Prime.divisor]
  by_cases he : Q = P
  · subst Q
    obtain ⟨a,ha⟩ := coeff_integer hh.1 P
    rw [Finsupp.single_eq_same,ha]
    rw [ha] at hpos
    have hh : 0 < ord P s.val + a := by exact_mod_cast hpos
    have : 0 ≤ ord P s.val + (a-1) := by omega
    exact_mod_cast this
  rw [Finsupp.single_eq_of_ne he,sub_zero]
  exact h Q

lemma choose_pencil [IsAlgClosed k] (hx : IsNormal X.S) (hu : IsIso U.toSpec)
    (hπ : ProjectiveOver π) : ∃ H, IntegralAmple π H ∧ Pencil H := by
  obtain ⟨D,ha,he⟩ := effectiveAmple hx hπ
  obtain ⟨m,hm,h⟩ := BB.affinePower hu ha
  exact ⟨_,(show IntegralAmple π D from ⟨ha.1,ampleOfCartier ha⟩).multiple hm,
    pencil_of_free hx h (nsmul_nonneg he m)⟩

lemma Pencil.multiple (h : Pencil H) (m : ℕ) : Pencil (m • H) := by
  obtain ⟨hn,s,hs,h⟩ := h
  refine ⟨nsmul_nonneg hn m,s^m,pow_ne_zero m hs,fun P => ?_⟩
  rw [ord,Scheme.ord_pow,Int.cast_mul,Int.cast_natCast,Finsupp.smul_apply,nsmul_eq_mul,← mul_add]
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (h P).1,fun he => ?_⟩
  exact mul_eq_zero_of_right _ ((h P).2 (right_ne_zero_of_mul he))

lemma mem (hx : IsNormal X.S) {t : X.F} (ht : t ≠ 0) :
    t ∈ sections D 1 ↔ ∀ P, 0 ≤ (ord P t : ℝ) + D P :=
  ⟨fun h => (order ht).mp (section_span_mem hx D t h),
    fun h => Submodule.subset_span ((order ht).mpr h)⟩

lemma section_estimate (hx : IsNormal X.S) (hu : IsIso U.toSpec) (hπ : ProjectiveOver π)
    (h : Pencil H) (hz : ∀ z : X.F, z ≠ 0 → ¬ IsSection (D-H) ⊤ 1 z) :
    2 * Module.finrank k (sections D 1) ≤ Module.finrank k (sections (D+H) 1) := by
  obtain ⟨hn,s,hs,hP⟩ := h
  let V := sections D 1
  let W := sections (D+H) 1
  have : Module.Finite k V := Module.Finite.of_fg (sections_finite hx hu hπ _ _)
  have : Module.Finite k W := Module.Finite.of_fg (sections_finite hx hu hπ _ _)
  have hv (x : V) : x.val ∈ W := by
    by_cases he : x.val = 0
    · rw [he]; exact zero_mem _
    apply (mem hx he).mpr
    intro P
    rw [Finsupp.add_apply,← add_assoc]
    exact add_nonneg ((mem hx he).mp x.property P) (hn P)
  have hw (y : V) : s*y.val ∈ W :=
    sections_add D H (by
      rw [mul_comm s]
      exact Submodule.mul_mem_mul y.property ((mem hx hs).mpr (fun P => (hP P).1)))
  let g : V × V →ₗ[k] X.F := V.subtype.coprod (-((LinearMap.mulLeft k s).comp V.subtype))
  let f := LinearMap.codRestrict W g (fun z => add_mem (hv z.1) (neg_mem (hw z.2)))
  have hi : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨x,y⟩ he
    have e : x.val + -(s*y.val) = 0 := congrArg Subtype.val he
    rw [← sub_eq_add_neg,sub_eq_zero] at e
    by_cases hy : y.val = 0
    · exact Prod.ext (Subtype.ext (e.trans (by rw [hy,mul_zero]; rfl))) (Subtype.ext hy)
    exfalso
    apply hz _ hy
    apply (order hy).mpr
    intro P
    rw [Finsupp.sub_apply]
    by_cases hh : H P = 0
    · rw [hh,sub_zero]
      exact (mem hx hy).mp y.property P
    have ht : s*y.val ∈ sections D 1 := e ▸ x.property
    have hp := (mem hx (mul_ne_zero hs hy)).mp ht P
    rw [ord,Scheme.ord_mul hs hy,Int.cast_add] at hp
    have heq := (hP P).2 hh
    unfold ord at *
    linarith
  have hr := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_prod,← two_mul] at hr
  exact hr

lemma volume_estimate (hx : IsNormal X.S) (hu : IsIso U.toSpec) (hπ : ProjectiveOver π)
    (dx : topologicalKrullDim X.S = n) (hd : IntegralAmple π D) (hh : IntegralAmple π H)
    (h : Pencil H)
    (hz : ∀ (m : ℕ), 0 < m → ∀ z : X.F, z ≠ 0 → ¬ IsSection (m • (D-H)) ⊤ 1 z) :
    2 * volume n D ≤ volume n (D+H) := by
  apply le_of_tendsto_of_tendsto ((volume_spec hx hu hπ dx hd).2.const_mul 2)
    (volume_spec hx hu hπ dx (hd.add hh)).2
  filter_upwards [eventually_gt_atTop 0] with m hm
  have he := hz m hm
  rw [smul_sub] at he
  have g := section_estimate hx hu hπ (h.multiple m) he
  rw [← smul_add,section_scale,section_scale] at g
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by exact_mod_cast g) (by positivity)

end BCHM.Session1.Top
end
