module

public import BCHM.Session1.BBAffine
public import BCHM.Session1.JetLength
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Convexity for rational sections before the numerical criterion.
The kernel of the map attached to a pencil controls the second
difference in every degree. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session1.Kleiman
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X : Variety k} {D H : Divisor X}

def sections (D : Divisor X) (j : ℕ) : Submodule k X.F :=
  Submodule.span k {z : X.F | IsSection D ⊤ j z}

def size (D : Divisor X) : ℕ := Module.finrank k (sections D 1)

def FiniteSpaces (X : Variety k) : Prop :=
  ∀ D : Divisor X, Cartier D → Module.Finite k (sections D 1)

lemma scale_space (D : Divisor X) (m : ℕ) : sections (m • D) 1 = sections D m := by
  simp [sections,IsSection,Finsupp.smul_apply,nsmul_eq_mul]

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

/-- The kernel of the two-section map injects into the space with
one copy of the pencil removed. -/
theorem pencil_second_difference (hx : IsNormal X.S) (hf : FiniteSpaces X)
    (hd : Cartier D) (hh : Cartier H) (h : Pencil H) :
    2 * size D ≤ size (D+H) + size (D-H) := by
  obtain ⟨hn,s,hs,hP⟩ := h
  let V := sections D 1
  let W := sections (D+H) 1
  let Z := sections (D-H) 1
  have : Module.Finite k V := hf _ hd
  have : Module.Finite k W := hf _ (cartier_add hd hh)
  have : Module.Finite k Z := hf _ (by rw [sub_eq_add_neg]; exact cartier_add hd (cartier_neg hh))
  have hv (x : V) : x.val ∈ W := by
    by_cases he : x.val = 0
    · rw [he]; exact zero_mem _
    apply (mem hx he).mpr
    intro P
    rw [Finsupp.add_apply,← add_assoc]
    exact add_nonneg ((mem hx he).mp x.property P) (hn P)
  have hw (y : V) : s*y.val ∈ W :=
    by
      by_cases hy : y.val = 0
      · rw [hy,mul_zero]; exact zero_mem _
      apply (mem hx (mul_ne_zero hs hy)).mpr
      intro P
      rw [Finsupp.add_apply,ord,Scheme.ord_mul hs hy,Int.cast_add]
      have hp := (hP P).1
      have hq := (mem hx hy).mp y.property P
      unfold ord at hp hq
      linarith
  let g : V × V →ₗ[k] X.F := V.subtype.coprod (-((LinearMap.mulLeft k s).comp V.subtype))
  let f := LinearMap.codRestrict W g (fun z => add_mem (hv z.1) (neg_mem (hw z.2)))
  have eq (z : LinearMap.ker f) : z.val.1.val = s * z.val.2.val := by
    have e : z.val.1.val + -(s * z.val.2.val) = 0 :=
      congrArg Subtype.val (LinearMap.mem_ker.mp z.property)
    rwa [← sub_eq_add_neg,sub_eq_zero] at e
  have him (z : LinearMap.ker f) : z.val.2.val ∈ Z := by
    by_cases hy : z.val.2.val = 0
    · rw [hy]; exact zero_mem _
    apply (mem hx hy).mpr
    intro P
    rw [Finsupp.sub_apply]
    by_cases hh : H P = 0
    · rw [hh,sub_zero]
      exact (mem hx hy).mp z.val.2.property P
    have ht : s*z.val.2.val ∈ sections D 1 := by rw [← eq]; exact z.val.1.property
    have hp := (mem hx (mul_ne_zero hs hy)).mp ht P
    rw [ord,Scheme.ord_mul hs hy,Int.cast_add] at hp
    have heq := (hP P).2 hh
    unfold ord at *
    linarith
  let j : LinearMap.ker f →ₗ[k] Z :=
    LinearMap.codRestrict Z ((V.subtype.comp (LinearMap.snd k V V)).comp
      (LinearMap.ker f).subtype) him
  have hj : Function.Injective j := by
    intro y z e
    have he : y.val.2.val = z.val.2.val := congrArg (fun a : Z => (a.val : X.F)) e
    exact Subtype.ext (Prod.ext (Subtype.ext (by rw [eq,eq,he])) (Subtype.ext he))
  change 2 * Module.finrank k V ≤ Module.finrank k W + Module.finrank k Z
  have hr := f.finrank_range_add_finrank_ker
  rw [Module.finrank_prod,← two_mul] at hr
  rw [← hr]
  exact Nat.add_le_add (LinearMap.range f).finrank_le
    (LinearMap.finrank_le_finrank_of_injective hj)

end BCHM.Session1.Kleiman
end
