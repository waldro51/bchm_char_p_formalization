module

public import BCHM.Session5.Extend
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! Coordinate rows and preservation of transcendence degree. -/
@[expose] public noncomputable section
open Cardinal
open scoped Classical
namespace BCHM.NR
universe u
variable {k E Ω : Type u} [Field k] [Field E] [Field Ω] [Algebra k E] [Algebra k Ω]

section
variable (Z : Set (E →ₐ[k] Ω))

private def atPoints (a : E) (z : Z) : Ω := z.val a

private theorem onPoints {R : Type u} [Field R] [Algebra R Ω]
    (y : E →ₐ[k] Ω) (hy : y ∈ Z)
    (rows : ∀ (n : ℕ) (f : Fin n → E) (g : E) (c : Fin n → Ω),
      (∀ z ∈ Z, z g = ∑ i, c i * z (f i)) →
      (∀ d : Fin n → Ω, (∀ z ∈ Z, z g = ∑ i, d i * z (f i)) → d = c) →
      ∀ i, c i ∈ (algebraMap R Ω).range)
    {n : ℕ} (f : Fin n → E) (h : LinearIndependent R (y ∘ f)) :
    LinearIndependent Ω (atPoints Z ∘ f) := by
  induction n with
  | zero => exact linearIndependent_empty_type
  | succ n ih =>
    obtain ⟨h₁, h₂⟩ := linearIndependent_finSucc.mp h
    have hh := ih (Fin.tail f) h₁
    refine linearIndependent_finSucc.mpr ⟨hh, fun hm => h₂ ?_⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hm
    have he : ∀ z ∈ Z, z (f 0) = ∑ i, c i * z (Fin.tail f i) := by
      intro z hz
      have he := (congrFun hc ⟨z,hz⟩).symm
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at he
      exact he
    have hu (d : Fin n → Ω) (hd : ∀ z ∈ Z, z (f 0) = ∑ i, d i * z (Fin.tail f i)) :
        d = c := by
      have hzero : ∑ i, (d i - c i) • (atPoints Z ∘ Fin.tail f) i = 0 := by
        funext z
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, atPoints,
          sub_mul, Finset.sum_sub_distrib, ← hd _ z.property, ← he _ z.property, sub_self,
          Pi.zero_apply]
      exact funext fun i => sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp hh _ hzero) i)
    choose a ha using rows n (Fin.tail f) (f 0) c he hu
    refine (Submodule.mem_span_range_iff_exists_fun R).mpr ⟨a, ?_⟩
    change ∑ i, a i • y (Fin.tail f i) = y (f 0)
    simp only [Algebra.smul_def, ha]
    exact (he y hy).symm

theorem relationTransferTo {R S : Type u} [Field R] [Field S] [Algebra R Ω] [Algebra S Ω]
    (y w : E →ₐ[k] Ω) (hy : y ∈ Z)
    (rows : ∀ (n : ℕ) (f : Fin n → E) (g : E) (c : Fin n → Ω),
      (∀ z ∈ Z, z g = ∑ i, c i * z (f i)) →
      (∀ d : Fin n → Ω, (∀ z ∈ Z, z g = ∑ i, d i * z (f i)) → d = c) →
      ∀ i, c i ∈ (algebraMap R Ω).range)
    (rel : ∀ (n : ℕ) (f : Fin n → E) (c : Fin n → S),
      ∑ i, c i • w (f i) = 0 → ∀ z ∈ Z, ∑ i, c i • z (f i) = 0)
    {ι : Type u} (f : ι → E) (h : LinearIndependent R (y ∘ f)) :
    LinearIndependent S (w ∘ f) := by
  apply linearIndependent_iff_linearIndepOn_finset.mpr
  intro s
  let e := (Fintype.equivFin ↥s).symm
  let g : Fin (Fintype.card ↥s) → E := fun i => f (e i).val
  have hg : LinearIndependent R (y ∘ g) :=
    h.comp (fun i => (e i).val) (Subtype.val_injective.comp e.injective)
  have hu := onPoints Z y hy rows g hg
  refine (linearIndependent_equiv e).mp (Fintype.linearIndependent_iff.mpr ?_)
  intro c hc i
  have he : ∑ j, algebraMap S Ω (c j) • (atPoints Z ∘ g) j = 0 := by
    funext z
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hs := rel _ g c hc z.val z.property
    simp only [Algebra.smul_def] at hs
    exact hs
  exact (map_eq_zero_iff _ (algebraMap S Ω).injective).mp
    (Fintype.linearIndependent_iff.mp hu _ he i)

end

def powers {ι : Type u} (f : ι → E) (m : ι →₀ ℕ) := m.prod fun i n => f i ^ n

theorem monomialTest (R : Type u) [Field R] [Algebra R Ω] {ι : Type u}
    (f : ι → Ω) : AlgebraicIndependent R f ↔ LinearIndependent R (powers f) := by
  let b := MvPolynomial.basisMonomials ι R
  let a := (MvPolynomial.aeval f : MvPolynomial ι R →ₐ[R] Ω).toLinearMap
  have eq : powers f = a ∘ b := by
    ext m
    simp [a, b, MvPolynomial.coe_basisMonomials, MvPolynomial.aeval_monomial, powers]
  rw [eq, algebraicIndependent_iff_injective_aeval]
  exact ⟨fun h => b.linearIndependent.map_injOn a (Function.Injective.injOn h),
    LinearMap.injective_of_linearIndependent (f := a) b.span_eq⟩

theorem independentTransfer {R S : Type u} [Field R] [Field S] [Algebra R Ω] [Algebra S Ω]
    (y : E →ₐ[k] Ω)
    (h : ∀ {ι : Type u} (f : ι → E), LinearIndependent R (y ∘ f) →
      LinearIndependent S (y ∘ f))
    {ι : Type u} (f : ι → E) (hf : AlgebraicIndependent R (y ∘ f)) :
    AlgebraicIndependent S (y ∘ f) := by
  have he : powers (y ∘ f) = y ∘ powers f := by
    ext m
    simp [powers, Finsupp.prod, map_prod]
  rw [monomialTest, he] at hf ⊢
  exact h _ hf

theorem adjoinBasis (K Ω : Type u) [Field K] [Field Ω] [Algebra K Ω] (s : Set Ω) :
    ∃ (ι : Type u) (f : ι → Ω), (∀ i, f i ∈ s) ∧ AlgebraicIndependent K f ∧
      Algebra.trdeg K (IntermediateField.adjoin K s) = #ι := by
  let A := IntermediateField.adjoin K s
  let v (i : s) : A := ⟨i.val, IntermediateField.subset_adjoin K s i.property⟩
  let B := IntermediateField.adjoin K (Set.range v)
  have hAB : A ≤ B.map A.val := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro a ha
    exact ⟨v ⟨a,ha⟩, IntermediateField.subset_adjoin _ _ ⟨_,rfl⟩, rfl⟩
  have hB (t : A) : t ∈ B := by
    obtain ⟨b,hb,he⟩ := hAB t.property
    exact (show b = t from Subtype.ext he) ▸ hb
  let R := Algebra.adjoin K (Set.range v)
  have : Algebra.IsAlgebraic R A := by
    constructor
    intro a
    obtain ⟨r, hr, t, ht, eq⟩ := IntermediateField.mem_adjoin_iff_div.mp (hB a)
    rw [eq, div_eq_mul_inv]
    exact (isAlgebraic_algebraMap (A := A) (⟨r, hr⟩ : R)).mul
      (IsAlgebraic.inv_iff.mpr (isAlgebraic_algebraMap (A := A) (⟨t, ht⟩ : R)))
  obtain ⟨t, ht, hb⟩ := exists_isTranscendenceBasis_subset (R := K) (Set.range v)
  refine ⟨t, A.val ∘ (Subtype.val : t → A), ?_, hb.1.map A.val.injective.injOn,
    hb.cardinalMk_eq_trdeg.symm⟩
  rintro ⟨a,ha⟩
  obtain ⟨i, rfl⟩ := ht ha
  exact i.property

theorem adjoinTrdegLe (K : IntermediateField k Ω) (L : IntermediateField k E) (y : E →ₐ[k] Ω)
    (h : ∀ a ∈ L, y a ∈ K) :
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) ≤ Algebra.trdeg L E := by
  let r : L →+* K := (y.toRingHom.comp (algebraMap L E)).codRestrict K fun a => h _ a.property
  obtain ⟨ι, g, hg, hi, he⟩ := adjoinBasis K Ω (Set.range y)
  choose f hf using hg
  rw [he]
  have hi' : AlgebraicIndependent K (y ∘ f) := (show y ∘ f = g from funext hf).symm ▸ hi
  exact (hi'.of_ringHom_of_comp_eq r y r.injective rfl).cardinalMk_le_trdeg

theorem adjoinTrdegGe (K : IntermediateField k Ω) (L : IntermediateField k E) (y : E →ₐ[k] Ω)
    (h : ∀ {ι : Type u} (f : ι → E),
      LinearIndependent (algebraicClosure (L.map y) Ω) (y ∘ f) → LinearIndependent K (y ∘ f)) :
    Algebra.trdeg L E ≤ Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) := by
  let r : L →+* L.map y := (y.toRingHom.comp (algebraMap L E)).codRestrict (L.map y)
    fun a => ⟨a.val,a.property,rfl⟩
  have hs : Function.Surjective r := by
    rintro ⟨_,a,ha,rfl⟩
    exact ⟨⟨a,ha⟩,rfl⟩
  obtain ⟨s, ht⟩ := exists_isTranscendenceBasis L E
  have hi := ht.1.ringHom_of_comp_eq r y hs y.injective rfl
  have hi' : AlgebraicIndependent (algebraicClosure (L.map y) Ω) (y ∘ (Subtype.val : s → E)) :=
    hi.extendScalars _
  have hind := independentTransfer y h _ hi'
  let A := IntermediateField.adjoin K (Set.range y)
  let f (i : s) : A := ⟨y i.val, IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩⟩
  rw [← ht.cardinalMk_eq_trdeg]
  exact (AlgebraicIndependent.of_comp (x := f) A.val hind).cardinalMk_le_trdeg

end BCHM.NR
