module

public import BCHM.Session1.ResidueTest
public import Mathlib.Topology.Sober
public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Topology.LocallyClosed
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.Pi

/-! Finite tests for a tower of cohomology classes. Take the common
refinement of the three first-level stratifications. The same generic
points work for every coefficient exponent. -/
@[expose] public noncomputable section
open TopologicalSpace
open scoped Classical
universe u v
namespace BCHM.Session1.Lattice
variable {X : Type u} [TopologicalSpace X] [NoetherianSpace X] [QuasiSober X]

theorem generic_samples (S : Set X) (h : IsLocallyClosed S) :
    ∃ T : Set X, T.Finite ∧ ∀ x ∈ S, ∃ y ∈ T, y ∈ S ∧ y ⤳ x := by
  obtain ⟨U,Z,hu,hz,rfl⟩ := h
  have : QuasiSober Z := hz.isClosedEmbedding_subtypeVal.quasiSober
  have : Finite (irreducibleComponents Z) := NoetherianSpace.finite_irreducibleComponents.to_subtype
  let η (C : irreducibleComponents Z) := (genericPoints.ofComponent C).val
  refine ⟨Set.range (fun C => (η C).val),Set.finite_range _,?_⟩
  rintro x ⟨hx,hx'⟩
  let z : Z := ⟨x,hx'⟩
  let C : irreducibleComponents Z :=
    ⟨irreducibleComponent z,irreducibleComponent_mem_irreducibleComponents z⟩
  have hη : η C ⤳ z :=
    (genericPoints.isGenericPoint_ofComponent C).specializes mem_irreducibleComponent
  have hy : (η C).val ⤳ x := hη.map continuous_subtypeVal
  exact ⟨_,⟨C,rfl⟩,⟨hy.mem_open hu hx,(η C).property⟩,hy⟩

/-- It suffices to have locally closed covers. Their pieces need not
be disjoint or irreducible. -/
theorem simultaneous_samples {P : ℕ → X → X → Prop}
    (h : ∀ q : ℕ, q ≤ 2 → ∃ (ι : Type v) (_ : Finite ι) (S : ι → Set X),
      (∀ i, IsLocallyClosed (S i)) ∧ (∀ x, ∃ i, x ∈ S i) ∧
        (∀ i, ∀ x ∈ S i, ∀ y ∈ S i, y ⤳ x → P q x y)) :
    ∃ T : Set X, T.Finite ∧ ∀ x, ∃ y ∈ T, y ⤳ x ∧ ∀ q, q ≤ 2 → P q x y := by
  obtain ⟨I,hI,A,ha,ca,pa⟩ := h 0 (by decide)
  obtain ⟨J,hJ,B,hb,cb,pb⟩ := h 1 (by decide)
  obtain ⟨K,hK,C,hc,cc,pc⟩ := h 2 le_rfl
  let S (t : I × J × K) := A t.1 ∩ B t.2.1 ∩ C t.2.2
  choose T ht hs using fun t => generic_samples (S t)
    (((ha _).inter (hb _)).inter (hc _))
  refine ⟨⋃ t, T t,Set.finite_iUnion ht,fun x => ?_⟩
  obtain ⟨i,hi⟩ := ca x
  obtain ⟨j,hj⟩ := cb x
  obtain ⟨l,hl⟩ := cc x
  obtain ⟨y,hy,⟨⟨u,v⟩,w⟩,hxy⟩ := hs (i,j,l) x ⟨⟨hi,hj⟩,hl⟩
  refine ⟨y,Set.mem_iUnion.mpr ⟨(i,j,l),hy⟩,hxy,?_⟩
  rintro (_|_|_|q) hq
  · exact pa i x hi y u hxy
  · exact pb j x hj y v hxy
  · exact pc l x hl y w hxy
  · omega

variable {I : Type*} {A : X → ℕ → ℕ → Type*} [∀ x n q, AddCommGroup (A x n q)]
  (a : ∀ x, Coefficients (A x)) (c : ∀ n, I → ∀ x, A x n 2)

theorem detect_on_samples {T : Set X}
    (h : ∀ x, ∃ y ∈ T, ∃ f : Coefficients.Comparison (a x) (a y),
      (∀ q, q ≤ 2 → Function.Bijective (f.hom 1 q)) ∧
      (∀ n, 0 < n → ∀ i, f.hom n 2 (c n i x) = c n i y))
    (n : ℕ) (hn : 0 < n) (i j : I)
    (he : (fun y : T => c n i y.val) = (fun y : T => c n j y.val)) :
    c n i = c n j := by
  funext x
  obtain ⟨y,hy,f,hf,hc⟩ := h x
  apply (f.through_two hf n hn).1 2 le_rfl
  rw [hc _ hn,hc _ hn]
  exact congrFun he ⟨y,hy⟩

end BCHM.Session1.Lattice
end
