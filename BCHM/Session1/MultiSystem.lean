module

public import BCHM.Session1.MultiGeneration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! Products of generating subspaces. A finite list of rational functions can
be multiplied into one degree by the same nonzero rational function. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical Pointwise
universe u
namespace BCHM.Session1
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X U : Variety k} {H D : Divisor X}
  {π : X.S ⟶ U.S} {A B : Submodule k X.F}

structure Generating (H : Divisor X) (A : Submodule k X.F) : Prop where
  fg : A.FG
  sub : A ≤ sections H 1
  generates : ∀ x, ∃ t ∈ A, GeneratesAt H 1 t x
  clears : ∀ {n : ℕ} (y : Fin n → X.F), ∃ (c : ℕ) (w : X.F),
    w ≠ 0 ∧ ∀ i, w * y i ∈ A^c

lemma section_scale (H : Divisor X) (m : ℕ) : sections (m • H) 1 = sections H m := by
  unfold sections
  congr 1
  ext z
  change IsSection (m • H) ⊤ 1 z ↔ IsSection H ⊤ m z
  simp only [IsSection,Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_one,one_mul]

lemma sections_add (H D : Divisor X) : sections H 1 * sections D 1 ≤ sections (H+D) 1 := by
  rw [sections, sections, Submodule.span_mul_span]
  apply Submodule.span_mono
  rintro _ ⟨x,hx,y,hy,rfl⟩
  by_cases hz : x*y = 0
  · exact Or.inl hz
  have ⟨hx',hy'⟩ := mul_ne_zero_iff.mp hz
  apply (unroundedSectionTest (H+D) ⊤ 1 _ hz).mpr
  intro P hp
  have h := (unroundedSectionTest H ⊤ 1 _ hx').mp hx P hp
  have g := (unroundedSectionTest D ⊤ 1 _ hy').mp hy P hp
  rw [ord,Scheme.ord_mul hx' hy',Int.cast_add,Finsupp.add_apply]
  unfold ord at h g
  linarith

lemma Generating.mul (h : Generating H A) (g : Generating D B) :
    Generating (H+D) (A*B) := by
  refine ⟨h.fg.mul g.fg,(Submodule.smul_mono h.sub g.sub).trans (sections_add _ _),?_,?_⟩
  · intro x
    obtain ⟨s,hs,hs',V,hv,hv'⟩ := h.generates x
    obtain ⟨t,ht,ht',W,hw,hw'⟩ := g.generates x
    refine ⟨s*t, Submodule.mul_mem_mul hs ht,mul_ne_zero hs' ht',V ⊓ W,⟨hv,hw⟩,fun P hp => ?_⟩
    rw [ord,Scheme.ord_mul hs' ht',Int.cast_add,Finsupp.add_apply]
    change (ord P s : ℝ) + (ord P t : ℝ) + _ = _
    linarith [hv' P hp.1,hw' P hp.2]
  · intro n y
    obtain ⟨c,w,hw,hy⟩ := h.clears y
    obtain ⟨t,ht,ht',_⟩ := g.generates (genericPoint X.S)
    refine ⟨c,t^c*w,mul_ne_zero (pow_ne_zero _ ht') hw,fun i => ?_⟩
    rw [mul_assoc,mul_comm (t^c),mul_pow]
    exact Submodule.mul_mem_mul (hy i) (Submodule.pow_mem_pow B ht c)

lemma Generating.pow (h : Generating H A) {j : ℕ} (hj : 0 < j) :
    Generating (j • H) (A^j) := by
  induction j,hj using Nat.le_induction with
  | base => simpa using h
  | succ j _ ih => rw [succ_nsmul,pow_succ]; exact ih.mul h

lemma generating_product {r : ℕ} (E : Fin r → Divisor X) (F : Fin r → Submodule k X.F)
    (he : ∀ i, Generating (E i) (F i)) (s : Finset (Fin r)) (hs : s.Nonempty) :
    Generating (∑ i ∈ s, E i) (∏ i ∈ s, F i) := by
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert a s h ih =>
    rw [Finset.sum_insert h,Finset.prod_insert h]
    rcases s.eq_empty_or_nonempty with rfl|hne
    · simpa using he a
    exact (he a).mul (ih hne)

theorem ample_generating (hx : IsNormal X.S) (hu : IsIso U.toSpec)
    (hπ : ProjectiveOver π) (hc : Cartier H) (ha : Ample π H) :
    ∃ r > 0, ∃ A : Submodule k X.F, Generating (r • H) A := by
  obtain ⟨⟨d,hd,hpow⟩,_⟩ := sections_polynomial hx hu hπ hc ha
  obtain ⟨M,hM⟩ := eventually_atTop.1 (eventual_frames hx hu hc ha)
  let r := (M+1)*d
  have hr : 0 < r := Nat.mul_pos (Nat.succ_pos _) hd
  have hf := hM r ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hd))
  have hrpow (n : ℕ) (hn : 0 < n) : sections H (n*r) = sections H r ^ n := by
    unfold r
    rw [← mul_assoc,hpow _ (by positivity),hpow _ (by positivity),Nat.mul_comm n,pow_mul]
  refine ⟨r,hr,sections H r,sections_finite hx hu hπ H r,(section_scale H r).symm.le,?_,?_⟩
  · intro x
    obtain ⟨t,ht,hg⟩ := hf x trivial
    refine ⟨t,Submodule.subset_span ht,?_⟩
    simpa only [GeneratesAt,Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_one,one_mul] using hg
  · intro n y
    obtain ⟨a,w,ha',hw,hw',hy⟩ := clear_family hu hc ha y
    refine ⟨a,w^r,pow_ne_zero _ hw,fun i => ?_⟩
    rw [← hrpow a ha',Nat.mul_comm a]
    apply Submodule.subset_span
    obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    rw [hb,Nat.succ_mul,pow_succ,mul_assoc]
    exact sectionMul H _ _ _ _ _ (section_power hw' b) (hy i)

end BCHM.Session1
end
