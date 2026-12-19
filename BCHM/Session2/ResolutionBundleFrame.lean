module

public import BCHM.Session2.ResolutionPolar
import BCHM.Session2.ResolutionGraph
import StacksFrontier.AlgebraicGeometry.AmpleImmersionReduction.Generation
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite systems of paired frames for the compactification of a
rational line bundle. The two systems give local equations for the
Cartier multiple. A section of intermediate degree keeps the field of
functions unchanged even if the index is divisible by the characteristic. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.BundleModel

variable {k : Type u} [Field k] {S X T : Variety k} {N : Divisor S} {d : ℕ}

open Resolution Session3.ChartDivisor Stacks.ProjectiveFromSections

structure Frame (N : Divisor S) (d : ℕ) where
  pos : 0 < d
  I : Type u
  finite : Fintype I
  H : Divisor S
  U : I → S.S.Opens
  cover : ∀ x : S.S, ∃ i, x ∈ U i
  s : I → S.F
  t : I → S.F
  u : S.F
  ns : ∀ i, s i ≠ 0
  nt : ∀ i, t i ≠ 0
  nu : u ≠ 0
  hs : ∀ i P, 0 ≤ (ord P (s i) : ℝ) + H P
  ht : ∀ i P, 0 ≤ (ord P (t i) : ℝ) + H P + d * N P
  hu : ∀ P, 0 ≤ (ord P u : ℝ) + H P + N P
  gs : ∀ i (P : Prime S), P.val ∈ U i → (ord P (s i) : ℝ) + H P = 0
  gt : ∀ i (P : Prime S), P.val ∈ U i → (ord P (t i) : ℝ) + H P + d * N P = 0

private def Charts (H : Divisor S) : Prop :=
  ∀ x : S.S, ∃ (A : S.S.Opens) (s : S.F), x ∈ A ∧ IsAffineOpen A ∧ s ≠ 0 ∧
    (∀ P : Prime S, P.val ∈ A → (ord P s : ℝ) + H P = 0) ∧
    (∀ P : Prime S, P.val ∉ A → 1 ≤ (ord P s : ℝ) + H P)

private theorem charts (hn : IsNormal S.S) : ∃ H : Divisor S, Charts H := by
  obtain ⟨_, L, hi, ha⟩ :=
    Stacks.HProjective.isQuasiProjective_of_isHQuasiProjective S.toSpec S.quasiProjective
  have hL := Stacks.HProjective.isAmple_of_isRelativelyAmple_of_isAffine S.toSpec L ha
  obtain ⟨n, m, v, _, hg, hv⟩ :=
    Stacks.AmpleImmersionReduction.exists_generating_family_of_isAmple L hL
  have := Stacks.Ample.isInvertibleModule_tensorPowModule S.S L (n : ℤ)
  have hc := exists_mem_nvCover_of_generatesStalks v hg
  obtain ⟨b, _⟩ := live_cover v hc (genericPoint S.S)
  obtain ⟨H, hH⟩ := exists_divisor v hc b
  refine ⟨H, fun x => ?_⟩
  obtain ⟨i, hi⟩ := live_cover v hc x
  refine ⟨_, _, hi, hv i.val, quot_ne v b i, fun P hp => ?_, fun P hp => ?_⟩
  · rw [order_identity v b i i hH P hp, quot_ord_zero v i i P hp hp, Int.cast_zero]
  obtain ⟨j,hj⟩ := live_cover v hc P.val
  rw [order_identity v b j i hH P hj]
  have := primeStalkDVR hn P
  have hne := quot_ne v j i
  rw [← quot_germ v j i hj] at hne ⊢
  have hn' : S.S.presheaf.germ _ _ hj (ratio v j.val i.val) ≠ 0 :=
    fun h => hne (by rw [h, map_zero])
  exact_mod_cast (Scheme.mem_maximalIdeal_iff_one_le_ord hn').mp
    (fun hu => hp ((quot_unit v j i hj).mpr hu))

private theorem extend (hn : IsNormal S.S) {H D : Divisor S} (hH : Charts H)
    {x : S.S} {V : S.S.Opens} (hx : x ∈ V) {f : S.F} (hf : f ≠ 0)
    (he : ∀ P : Prime S, P.val ∈ V → (ord P f : ℝ) + D P = 0) :
    ∃ (U : S.S.Opens) (b : ℕ), x ∈ U ∧ ∀ n : ℕ, b ≤ n →
      ∃ (s t : S.F), s ≠ 0 ∧ t ≠ 0 ∧
        (∀ P, 0 ≤ (ord P s : ℝ) + (n • H) P) ∧
        (∀ P, 0 ≤ (ord P t : ℝ) + (n • H) P + D P) ∧
        (∀ P : Prime S, P.val ∈ U → (ord P s : ℝ) + (n • H) P = 0) ∧
        (∀ P : Prime S, P.val ∈ U → (ord P t : ℝ) + (n • H) P + D P = 0) := by
  obtain ⟨A,s,hxA,hA,hs,hz,hp⟩ := hH x
  obtain ⟨g,hg,hxg⟩ := hA.exists_basicOpen_le ⟨x,hx⟩ hxA
  have : Nonempty A := ⟨⟨x,hxA⟩⟩
  have hg0 : g ≠ 0 := by
    intro h
    rw [h, Scheme.basicOpen_zero] at hxg
    exact hxg.elim
  obtain ⟨t,ht,htg⟩ := extend_basic hn D D A g hg0 1 f f hf hf
    ((section_iff _ _ _ _ hf).mpr (fun P h => by simpa using (he P (hg h)).ge))
    (fun _ _ => rfl)
  obtain ⟨ht0,B,hxB,hB⟩ := (htg x hxA).mpr
    ⟨hxg,hf,V,hx,fun P h => by simpa using he P h⟩
  obtain ⟨b,hb⟩ := bound_orders t D 1
  refine ⟨B ⊓ A,b,⟨hxB,hxA⟩,fun n hn' => ⟨s^n,t*s^n,pow_ne_zero _ hs,
    mul_ne_zero ht0 (pow_ne_zero _ hs),?_,?_,?_,?_⟩⟩
  all_goals
    intro P
    have hsn : (ord P (s^n) : ℝ) + (n • H) P = n * ((ord P s : ℝ) + H P) := by
      simp [ord, nsmul_eq_mul, mul_add]
    have htn : (ord P (t*s^n) : ℝ) + (n • H) P + D P =
        (ord P t : ℝ) + D P + n * ((ord P s : ℝ) + H P) := by
      simp [ord, nsmul_eq_mul, Scheme.ord_mul ht0 (pow_ne_zero n hs)]
      ring
  · rw [hsn]
    apply mul_nonneg (Nat.cast_nonneg _)
    by_cases h : P.val ∈ A
    · exact (hz P h).ge
    exact zero_le_one.trans (hp P h)
  · rw [htn]
    by_cases h : P.val ∈ A
    · rw [hz P h, mul_zero, add_zero]
      simpa using (section_iff _ _ _ _ ht0).mp ht P h
    have h1 := mul_le_mul_of_nonneg_left (hp P h) (Nat.cast_nonneg (α := ℝ) n)
    have h2 : (b : ℝ) ≤ n := by exact_mod_cast hn'
    have hb' := hb P
    rw [Nat.cast_one,one_mul] at hb'
    linarith only [h1,h2,hb']
  · intro h
    rw [hsn,hz P h.2,mul_zero]
  · intro h
    rw [htn,hz P h.2,mul_zero,add_zero]
    simpa using hB P h.1

private theorem trivialGeneric (N : Divisor S) :
    ∃ V : S.S.Opens, genericPoint S.S ∈ V ∧ ∀ P : Prime S, P.val ∈ V →
      (ord P (1 : S.F) : ℝ) + N P = 0 := by
  let Z := ⋃ P ∈ N.support, P.locus
  have hZ : IsClosed Z := isClosed_biUnion_finset (fun _ _ => isClosed_closure)
  refine ⟨⟨Zᶜ,hZ.isOpen_compl⟩,?_,fun P h => ?_⟩
  · intro h
    obtain ⟨P,_,hp⟩ := Set.mem_iUnion₂.mp (show genericPoint S.S ∈ Z from h)
    have e := ((specializes_iff_mem_closure.mpr hp).antisymm
      ((genericPoint_spec S.S).specializes trivial)).eq
    have hP := P.property
    rw [e, show Order.coheight (genericPoint S.S) = 0 from Order.coheight_top _] at hP
    exact zero_ne_one hP
  · have hz : N P = 0 := by
      by_contra hn
      exact h (Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr hn,subset_closure rfl⟩)
    simp [ord,hz]

theorem frame (hn : IsNormal S.S) (hd : 0 < d) (hc : Cartier (d • N)) :
    Nonempty (Frame N d) := by
  obtain ⟨H,hH⟩ := charts hn
  choose V f hx hf he using hc
  have hp (x : S.S) := extend (D := d • N) hn hH (hx x) (inv_ne_zero (hf x)) (fun P h => by
    rw [he x P h,ord,Scheme.ord_inv,Int.cast_neg,ord,neg_add_cancel])
  choose U b hU hu using hp
  have := S.compact
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover
    (fun x => (U x : Set S.S)) (fun x => (U x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x,hU x⟩)
  obtain ⟨V,hV,he⟩ := trivialGeneric N
  obtain ⟨_,b₀,_,ha⟩ := extend (D := N) hn hH hV one_ne_zero he
  let n := max b₀ (I.sup b)
  obtain ⟨_,u,_,hnu,_,hgu,_⟩ := ha n (le_max_left _ _)
  choose s t hs ht gs gt ls lt using fun i : I =>
    hu i.val n (le_trans (Finset.le_sup i.property) (le_max_right _ _))
  refine ⟨⟨hd,I,inferInstance,n • H,fun i => U i.val,?_,s,t,u,hs,ht,hnu,gs,?_,hgu,ls,?_⟩⟩
  · intro x
    obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hI (Set.mem_univ x))
    exact ⟨⟨y,hy⟩,hxy⟩
  · intro i P
    simpa only [Finsupp.smul_apply,nsmul_eq_mul] using gt i P
  · intro i P h
    simpa only [Finsupp.smul_apply,nsmul_eq_mul] using lt i P h

end BCHM.Comparison.BundleModel
end
