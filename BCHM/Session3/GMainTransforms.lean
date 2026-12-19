module
public import BCHM.Types.Graphs
import BCHM.Divisors
import BCHM.Session4.ExComposeComparison

/-! Transport of exceptional scaling data through a birational contraction. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X W : Variety k}

theorem surviving_primes_over {π : X.S ⟶ W.S} (hx : IsNormal X.S)
    (φ : BirationalContraction π) :
    ∃ j : Prime φ.Y ↪ Prime X, (∀ Q, π (j Q).val = φ.ρ Q.val) ∧
      ∀ D G, TransformsTo φ D G ↔ ∀ Q, G Q = D (j Q) := by
  choose E he using fun Q => (φ.b.primeOver φ.normal Q).exists
  let s : Prime φ.Y → Prime X := fun Q =>
    ⟨φ.a.f (E Q).val,φ.noExtraction (E Q) (by rw [he]; exact Q.property)⟩
  have hi : Function.Injective s := by
    intro Q Q' h
    have h₁ : φ.a.f (E Q').val = (s Q).val := congrArg Subtype.val h.symm
    have h₂ : E Q = E Q' := (φ.a.primeOver hx (s Q)).unique rfl h₁
    exact Subtype.ext (by rw [← he Q, ← he Q', h₂])
  refine ⟨⟨s,hi⟩,fun Q => ?_,fun D G => ⟨fun h Q => h (E Q) _ _ rfl (he Q),?_⟩⟩
  · change π (φ.a.f (E Q).val) = _
    rw [← Scheme.Hom.comp_apply, φ.overBase, Scheme.Hom.comp_apply, he]
  · intro h J P Q hp hq
    rw [h]
    apply congrArg D
    change s Q = P
    have heq : E Q = J := (φ.b.primeOver φ.normal Q).unique (he Q) hq
    exact Subtype.ext (show φ.a.f (E Q).val = _ from by rw [heq,hp])

private theorem surviving_primes (a : Modification X W) (hx : IsNormal X.S)
    (φ : BirationalContraction a.f) :
    ∃ j : Prime φ.Y ↪ Prime X, (∀ Q, a.f (j Q).val = φ.ρ Q.val) ∧
      ∀ D G, TransformsTo φ D G ↔ ∀ Q, G Q = D (j Q) := by
  exact surviving_primes_over hx φ

private theorem retain_indices {r : ℕ} (E : Fin r → Prime X) (he : Function.Injective E)
    {Y : Variety k} (j : Prime Y ↪ Prime X) :
    ∃ (m : ℕ) (u : Fin m ↪ Fin r) (F : Fin m → Prime Y), Function.Injective F ∧
      (∀ i, E (u i) = j (F i)) ∧ ∀ i, i ∈ Set.range u ↔ E i ∈ Set.range j := by
  let I := {i : Fin r // E i ∈ Set.range j}
  let e := (Fintype.equivFin I).symm
  let u : Fin (Fintype.card I) ↪ Fin r := ⟨fun i => (e i).val,
    fun _ _ h => e.injective (Subtype.ext h)⟩
  choose F hF using fun i => (show E (u i) ∈ Set.range j from (e i).property)
  refine ⟨_,u,F,fun i l h => u.injective (he ?_),fun i => (hF i).symm,fun i => ⟨?_,?_⟩⟩
  · rw [← hF i,← hF l,h]
  · rintro ⟨i,rfl⟩
    exact ⟨F i,hF i⟩
  · intro h
    exact ⟨e.symm ⟨i,h⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,h⟩)⟩

private theorem transform_sum {Y : Variety k} {r m : ℕ} (E : Fin r → Prime X)
    (j : Prime Y ↪ Prime X) (u : Fin m ↪ Fin r) (F : Fin m → Prime Y)
    (hF : ∀ i, E (u i) = j (F i)) (hu : ∀ i, i ∈ Set.range u ↔ E i ∈ Set.range j)
    (t : Fin r → ℝ) (Q : Prime Y) :
    (∑ i, t (u i) • (F i).divisor) Q = (∑ i, t i • (E i).divisor) (j Q) := by
  simp only [Finset.sum_apply',Finsupp.smul_apply,Prime.divisor,Finsupp.single_apply]
  refine Fintype.sum_of_injective u u.injective _ _ ?_ ?_
  · intro i hi
    have hne : E i ≠ j Q := fun h => hi ((hu i).mpr ⟨Q,h.symm⟩)
    simp [hne]
  · intro i
    simp [hF]

/-- Exceptional generators and the reduced exceptional floor survive a
contraction, independently of any chosen scaling direction. -/
theorem exceptional_data_transform [IsAlgClosed k] (a : Modification X W)
    (hx : IsNormal X.S) (hf : QFactorial X) (φ : BirationalContraction a.f)
    (hy : QFactorial φ.Y) (b : Modification φ.Y W) (hb : b.f = φ.ρ)
    {B : Divisor X} {G : Divisor φ.Y} (hG : TransformsTo φ B G)
    {r : ℕ} (E : Fin r → Prime X) (hE : Enumerates a E) (hs : Spanning a E)
    (hfl : ∀ i, B (E i) = 1) :
    ∃ (m : ℕ) (F : Fin m → Prime φ.Y), Enumerates b F ∧ Spanning b F ∧ (∀ i, G (F i) = 1) := by
  obtain ⟨j,hover,ht⟩ := surviving_primes a hx φ
  obtain ⟨m,u,F,hinj,hF,hu⟩ := retain_indices E hE.1 j
  have hsum (t : Fin r → ℝ) := transform_sum E j u F hF hu t
  have rc := realCartierOfFactorial hf
  refine ⟨m,F,⟨hinj,fun Q => ?_⟩,?_,?_⟩
  · rw [hb,← hover,← hE.2]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨u i,hF i⟩
    · rintro ⟨i,hi⟩
      obtain ⟨l,rfl⟩ := (hu i).mpr ⟨Q,hi.symm⟩
      exact ⟨l,j.injective ((hF l).symm.trans hi)⟩
  · intro D _
    have hD : TransformsTo φ (D.mapDomain j) D :=
      (ht _ _).mpr fun Q => (Finsupp.mapDomain_apply_of_injective j.injective D Q).symm
    obtain ⟨t,he⟩ := hs (D.mapDomain j) (rc _)
    refine ⟨t ∘ u,?_⟩
    rw [hb]
    exact Session4.numericalStrictTransform φ hx hy (rc _) (rc _) hD
      ((ht _ _).mpr (hsum t)) he
  · intro i
    rw [(ht _ _).mp hG,← hF,hfl]

theorem rational_transform {a : Modification X W} (hx : IsNormal X.S)
    (φ : BirationalContraction a.f) {D : Divisor X} {G : Divisor φ.Y}
    (ht : TransformsTo φ D G) (hd : RationalDiv D) : RationalDiv G := by
  obtain ⟨j,_,he⟩ := surviving_primes a hx φ
  intro Q
  rw [(he D G).mp ht]
  exact hd (j Q)

end BCHM.Graphs
end
