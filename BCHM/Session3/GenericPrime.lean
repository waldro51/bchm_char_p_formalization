module
public import BCHM.GraphsSpread
import BCHM.Session3.CharacterLocalization
import Mathlib.RingTheory.Ideal.Maximal

/-! The finite type locus of the complement algebra. A prime of the bad
locus can be chosen disjoint from all functions inverted on the generic
scheme. This argument uses ordinary finite type over the constants. -/
@[expose] public noncomputable section
open AlgebraicGeometry
open scoped Classical
universe u
namespace BCHM.Graphs.Generic
open Session3.Descent
variable {k : Type u} [Field k] {T : Variety k} (C : Subring T.F)

/-- The finite numerator condition is meaningful also at zero. -/
def Numerators (s : C) : Prop :=
  ∃ E : Finset T.F, (E : Set T.F) ⊆ C ∧
    ∀ R : Subring T.F, Set.range (scalar T) ⊆ R → s.val ∈ R → (E : Set T.F) ⊆ R →
      ∀ x ∈ C, ∃ n : ℕ, s.val^n*x ∈ R

theorem add_numerators {s t : C} (hs : Numerators C s) (ht : Numerators C t) :
    Numerators C (s+t) := by
  obtain ⟨E,hE,h⟩ := hs
  obtain ⟨F,hF,g⟩ := ht
  refine ⟨insert s.val (insert t.val (E ∪ F)),?_,?_⟩
  · intro y hy
    rcases Finset.mem_insert.mp hy with rfl|hy
    · exact s.property
    rcases Finset.mem_insert.mp hy with rfl|hy
    · exact t.property
    exact (Finset.mem_union.mp hy).elim (@hE y) (@hF y)
  intro R hR _ he x hx
  have hs : s.val ∈ R := he (Finset.mem_insert_self ..)
  have ht : t.val ∈ R := he (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
  obtain ⟨m,hm⟩ := h R hR hs (fun _ hy =>
    he (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hy)))) x hx
  obtain ⟨n,hn⟩ := g R hR ht (fun _ hy =>
    he (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ hy)))) x hx
  let J : Ideal R := {
    carrier := {d : R | d.val*x ∈ R}
    zero_mem' := by simp
    add_mem' := fun {a b} ha hb => by
      change (a.val + b.val)*x ∈ R
      rw [add_mul]
      exact R.add_mem ha hb
    smul_mem' := fun a b hb => by
      change (a.val * b.val)*x ∈ R
      rw [mul_assoc]
      exact R.mul_mem a.property hb }
  have hu : (⟨_,hs⟩ : R) ∈ J.radical := ⟨m,by simpa [J] using hm⟩
  have hv : (⟨_,ht⟩ : R) ∈ J.radical := ⟨n,by simpa [J] using hn⟩
  obtain ⟨l,hl⟩ := J.radical.add_mem hu hv
  exact ⟨l,by simpa [J] using hl⟩

def good : Ideal C where
  carrier := {s | Numerators C s}
  zero_mem' := by
    refine ⟨∅,by simp,fun R _ _ _ x _ => ⟨1,?_⟩⟩
    simp
  add_mem' := add_numerators C
  smul_mem' := by
    rintro a s ⟨E,hE,h⟩
    refine ⟨insert a.val (insert s.val E),?_,?_⟩
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl|hy
      · exact a.property
      rcases Finset.mem_insert.mp hy with rfl|hy
      · exact s.property
      exact hE hy
    intro R hR _ he x hx
    have ha : a.val ∈ R := he (Finset.mem_insert_self ..)
    have hs : s.val ∈ R := he (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    obtain ⟨n,hn⟩ := h R hR hs (fun _ hy =>
      he (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hy))) x hx
    refine ⟨n,?_⟩
    change (a.val*s.val)^n*x ∈ R
    rw [mul_pow,mul_assoc]
    exact R.mul_mem (R.pow_mem ha _) hn

theorem mem_good (h : Set.range (scalar T) ⊆ (C : Set T.F)) (s : C) (hs : s ≠ 0) :
    s ∈ good C ↔ FiniteType T (Invert C s.val) := by
  constructor
  · rintro ⟨E,hE,H⟩
    let F := insert s.val (insert s.val⁻¹ E)
    let R := Subring.closure (Set.range (scalar T) ∪ (F : Set T.F))
    let A := invert C s.val s.property
    have hz : s.val ≠ 0 := fun e => hs (Subtype.ext e)
    have hc : C ≤ A := fun x hx => ⟨0,by simpa using hx⟩
    have hr : Set.range (scalar T) ⊆ (R : Set T.F) := fun x hx =>
      Subring.subset_closure (.inl hx)
    have hf : (F : Set T.F) ⊆ R := fun x hx => Subring.subset_closure (.inr hx)
    have hsi : s.val⁻¹ ∈ R := hf (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    refine ⟨F,Set.Subset.antisymm ?_ (show R ≤ A from Subring.closure_le.mpr ?_)⟩
    · rintro x ⟨i,hx⟩
      obtain ⟨n,hn⟩ := H R hr (hf (Finset.mem_insert_self ..))
        (fun _ hy => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hy))) _ hx
      rw [← mul_assoc,← pow_add] at hn
      have hu := R.mul_mem (R.pow_mem hsi (n+i)) hn
      rwa [inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ hz)] at hu
    · rintro x (hx|hx)
      · exact hc (h hx)
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact hc s.property
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact ⟨1,by rw [pow_one,mul_inv_cancel₀ hz]; exact C.one_mem⟩
      exact hc (hE hx)
  · exact localNumerators (C : Set T.F) s

/-- A prime detecting nonfinite generation before passing to rational
functions on the base. No specialization to a closed point is required. -/
theorem bad_prime_avoiding (h : Set.range (scalar T) ⊆ (C : Set T.F)) (M : Submonoid C)
    (hn : ∀ s ∈ M, s ≠ 0 ∧ ¬FiniteType T (Invert C s.val)) :
    ∃ P : Ideal C, P.IsPrime ∧ Disjoint (P : Set C) M ∧
      ∀ s : C, s ∉ P → ¬FiniteType T (Invert C s.val) := by
  have hdis : Disjoint (good C : Set C) M :=
    Set.disjoint_left.mpr fun s hs hm => (hn s hm).2 ((mem_good C h s (hn s hm).1).mp hs)
  obtain ⟨P,hP,hle,hd⟩ := Ideal.exists_le_prime_disjoint (good C) M hdis
  exact ⟨P,hP,hd,fun s hs hfg =>
    hs (hle ((mem_good C h s (fun e => hs (e.symm ▸ P.zero_mem))).mpr hfg))⟩

end BCHM.Graphs.Generic
end
