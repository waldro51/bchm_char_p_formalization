module

public import BCHM.Types.Bounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The denominator argument for the initial embedding, including its
nonzero-section hypothesis in relative dimension zero. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Bounded

variable {k : Type u} [Field k] {X : Variety k}
attribute [local instance] Variety.scalars

private theorem singleDenominator (V : ℕ → Set X.F) (r : ℕ)
    (hg : Multiplicative V) (hb : BirationalSeries X (V r))
    (hv : ∀ i, ∀ x ∈ V i, ∀ y ∈ V i, x+y ∈ V i ∧ ∀ a : k, a • x ∈ V i)
    (x : X.F) : ∃ B : ℕ, ∃ w ∈ V (B*r), w ≠ 0 ∧ w*x ∈ V (B*r) := by
  have hx : x ∈ IntermediateField.adjoin k (ratios (V r)) := by
    rw [show IntermediateField.adjoin k (ratios (V r)) = ⊤ from hb]; trivial
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨f,hf,g,hg',hne,rfl⟩ := hx
    exact ⟨1,g,by simpa using hg', hne, by simpa [mul_div_cancel₀ _ hne]⟩
  | algebraMap a =>
    refine ⟨0,1,by simpa using hg.1,one_ne_zero,?_⟩
    simpa [Algebra.smul_def] using (hv 0 1 hg.1 1 hg.1).2 a
  | add x y _ _ ih jh =>
    obtain ⟨b,s,hs,hs',hx⟩ := ih
    obtain ⟨c,t,ht,ht',hy⟩ := jh
    refine ⟨b+c,s*t,by rw [Nat.add_mul]; exact hg.2 _ _ _ hs _ ht,mul_ne_zero hs' ht',?_⟩
    rw [Nat.add_mul, show s*t*(x+y) = (s*x)*t + s*(t*y) by ring]
    exact (hv _ _ (hg.2 _ _ _ hx _ ht) _ (hg.2 _ _ _ hs _ hy)).1
  | inv x _ ih =>
    obtain ⟨b,s,hs,hs',hx⟩ := ih
    by_cases h : x = 0
    · exact ⟨b,s,hs,hs',by simpa [h] using hx⟩
    exact ⟨b,s*x,hx,mul_ne_zero hs' h,by rwa [mul_inv_cancel_right₀ h]⟩
  | mul x y _ _ ih jh =>
    obtain ⟨b,s,hs,hs',hx⟩ := ih
    obtain ⟨c,t,ht,ht',hy⟩ := jh
    refine ⟨b+c,s*t,by rw [Nat.add_mul]; exact hg.2 _ _ _ hs _ ht,mul_ne_zero hs' ht',?_⟩
    rw [Nat.add_mul, mul_mul_mul_comm]
    exact hg.2 _ _ _ hx _ hy

theorem commonDenominator (V : ℕ → Set X.F) (r : ℕ)
    (hg : Multiplicative V) (hb : BirationalSeries X (V r))
    (hv : ∀ i, ∀ x ∈ V i, ∀ y ∈ V i, x+y ∈ V i ∧ ∀ a : k, a • x ∈ V i)
    (hne : ∃ v ∈ V r, v ≠ 0) (T : Finset X.F) :
    ∃ (B : ℕ) (w : X.F), 0 < B ∧ w ∈ V (B*r) ∧ w ≠ 0 ∧ ∀ t ∈ T, w*t ∈ V (B*r) := by
  induction T using Finset.induction_on with
  | empty =>
    obtain ⟨v,hv,hv'⟩ := hne
    exact ⟨1,v,one_pos,by simpa using hv,hv',by simp⟩
  | @insert t T _ ih =>
    obtain ⟨b,w,hb',hw,hw',hT⟩ := ih
    obtain ⟨c,u,hu,hu',ht⟩ := singleDenominator V r hg hb hv t
    refine ⟨b+c,w*u,by omega,by rw [Nat.add_mul]; exact hg.2 _ _ _ hw _ hu,
      mul_ne_zero hw' hu',fun y hy => ?_⟩
    rw [Nat.add_mul]
    rcases Finset.mem_insert.mp hy with rfl|h
    · rw [mul_assoc]; exact hg.2 _ _ _ hw _ ht
    · rw [mul_right_comm]; exact hg.2 _ _ _ (hT y h) _ hu

theorem twistEmbedding {H D : Divisor X} {w : X.F} (hd : Principal D w)
    {n : ℕ} {s : Fin n → X.F} (h : Embedding H s) :
    Embedding (H - D) (fun i => w * s i) := by
  have eqn (i : Fin n) (P : Prime X) :
      (ord P (w * s i) : ℝ) + (1 : ℕ) * (H-D) P = (ord P (s i) : ℝ) + (1 : ℕ) * H P := by
    rw [Finsupp.sub_apply,hd.2]
    unfold ord
    rw [Scheme.ord_mul hd.1 (h.2.1 i).1,Int.cast_add,Nat.cast_one]
    ring
  have generates (i : Fin n) (x : X.S) :
      GeneratesAt (H-D) 1 (w * s i) x ↔ GeneratesAt H 1 (s i) x := by
    simp only [GeneratesAt,eqn]
    exact and_congr (iff_of_true (mul_ne_zero hd.1 (h.2.1 i).1) (h.2.1 i).1) Iff.rfl
  refine ⟨?_,?_,?_,?_⟩
  · intro x
    obtain ⟨U,f,hx,hf,hU⟩ := h.1 x
    refine ⟨U,f/w,hx,div_ne_zero hf hd.1,fun P hP => ?_⟩
    rw [Finsupp.sub_apply,hU P hP,hd.2]
    unfold ord
    rw [Scheme.ord_div _ hf hd.1,Int.cast_sub]
  · intro i
    have hn := mul_ne_zero hd.1 (h.2.1 i).1
    refine ⟨hn, (unroundedSectionTest _ _ _ _ hn).mpr (fun P hP => ?_)⟩
    rw [eqn]
    exact (unroundedSectionTest _ _ _ _ (h.2.1 i).1).mp (h.2.1 i).2 P hP
  · intro x
    obtain ⟨i,hi⟩ := h.2.2.1 x
    exact ⟨i,(generates i x).mpr hi⟩
  · intro i
    obtain ⟨U,hU,ha,hg,hr⟩ := h.2.2.2 i
    refine ⟨U,hU,ha,fun x => (hg x).trans (generates i x).symm,?_⟩
    simpa only [mul_div_mul_left _ _ hd.1] using hr

theorem startEmbeddingOfNonzero (V : ℕ → Set X.F) (r : ℕ)
    (hg : Multiplicative V) (hb : BirationalSeries X (V r)) (hne : ∃ s ∈ V r, s ≠ 0)
    (hv : ∀ i, ∀ x ∈ V i, ∀ y ∈ V i, x+y ∈ V i ∧ ∀ a : k, a • x ∈ V i)
    (H : Divisor X) (hh : CanEmbed (complete H 1) H) :
    ∃ (B : ℕ) (J : Divisor X), 0 < B ∧ LinEq J H ∧ CanEmbed (V (B*r)) J := by
  obtain ⟨n,s,hs,_⟩ := hh
  obtain ⟨B,w,hB,_,hw,ht⟩ := commonDenominator V r hg hb hv hne (Finset.univ.image s)
  obtain ⟨D,hD,_⟩ := principalExists w hw
  refine ⟨B,H-D,hB,⟨w⁻¹,inv_ne_zero hw,fun P => ?_⟩,
    n,_,twistEmbedding hD hs,?_⟩
  · rw [Finsupp.sub_apply,Finsupp.sub_apply,hD.2]
    unfold ord
    rw [Scheme.ord_inv, Int.cast_neg]
    ring
  · rintro _ ⟨i,rfl⟩
    exact ht _ (Finset.mem_image_of_mem s (Finset.mem_univ i))

end BCHM.Bounded
end
end
