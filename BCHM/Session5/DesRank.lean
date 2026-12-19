module

public import BCHM.Session5.DesNef
public import BCHM.Session1.Linear
import StacksFrontier.AlgebraicGeometry.Chow.Vocabulary.PrincipalCycle
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.IsoOverDenseOpen

/-! Exceptional primes and their numerical independence. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {X Y W V U : Variety k}
variable {π : X.S ⟶ U.S}

lemma finiteExceptional (a : Modification W X) : {F | Exceptional a F}.Finite := by
  have := X.compact
  have := W.compact
  have : AlgebraicGeometry.IsNoetherian X.S := {}
  have : AlgebraicGeometry.IsNoetherian W.S := {}
  have : Finite (irreducibleComponents X.S) :=
    NoetherianSpace.finite_irreducibleComponents.to_subtype
  have : Finite (irreducibleComponents W.S) :=
    NoetherianSpace.finite_irreducibleComponents.to_subtype
  have := isProper_of_isProjectiveMorphism a.f a.projective.1
  obtain ⟨O, hd, hi⟩ := exists_dense_open_isIso_morphismRestrict_of_isBirational a.f a.birational
    (Or.inl inferInstance) (Or.inl ⟨inferInstance, inferInstance⟩)
  obtain ⟨x, hx⟩ := hd.nonempty
  obtain ⟨y, rfl⟩ := Resolution.surjective a x
  have : Nonempty (a.f ⁻¹ᵁ O) := ⟨⟨y, hx⟩⟩
  refine ((Stacks.Chow.finite_notMem_coheight_eq_one (a.f ⁻¹ᵁ O)).preimage
    (Subtype.val_injective (p := fun x : W.S => Order.coheight x = 1)).injOn).subset ?_
  intro F hF
  refine ⟨fun hm => hF ?_, F.property⟩
  let w : (a.f ⁻¹ᵁ O).toScheme := ⟨F.val, hm⟩
  have he : Order.coheight F.val = Order.coheight (a.f F.val) := by
    calc
      _ = Order.coheight w := coheight_eq_of_isOpenImmersion (a.f ⁻¹ᵁ O).ι
      _ = Order.coheight ((a.f ∣_ O) w) := (coheight_eq_of_isOpenImmersion (a.f ∣_ O)).symm
      _ = Order.coheight (a.f w.val) := by
        rw [← morphismRestrict_base_coe a.f O w]
        exact (coheight_eq_of_isOpenImmersion O.ι).symm
  exact he.symm.trans F.property

lemma strictPrime {φ : BirationalContraction π} (hx : IsNormal X.S)
    (E : Prime φ.W) (P : Prime X) (hE : φ.a.f E.val = P.val) :
    (∃ F : Prime φ.W, φ.a.f F.val = P.val ∧ Exceptional φ.b F) ↔ Exceptional φ.b E := by
  refine ⟨?_, fun h => ⟨E, hE, h⟩⟩
  rintro ⟨F, hf, he⟩
  rwa [(φ.a.primeOver hx P).unique hf hE] at he

variable [IsAlgClosed k]

private lemma vanishesIfExceptional (φ : BirationalContraction π) (hx : IsNormal X.S)
    (D : Divisor X) (hd : RCartier D) (ht : TransformsTo φ D 0)
    (hn : NumEq π D 0) : D = 0 := by
  obtain ⟨G, hg, hc, hp⟩ := pullbackExists hx φ.normalW φ.a D hd
  have hpush : PushesTo φ.b G 0 := by
    intro Q E he
    let P : Prime X := ⟨_, φ.noExtraction E (by rw [he, Q.property])⟩
    exact (hp P E rfl).trans (ht E P Q rfl he).symm
  have hzero (C : Curve φ.W) (hv : C.Vertical φ.b.f) : degree C G = 0 := by
    obtain h | ⟨C', hv', he⟩ :=
      degreeAlong φ.a hx φ.normalW φ.b.f π φ.ρ φ.overBase.symm hd hg C hv
    · exact h
    · rw [he]
      simpa using hn.2 C' hv'
  have hnef : Nef φ.b.f G := (nefCurveCriterion _ φ.b.projective φ.normalW G hc).mpr
    fun C hv => (hzero C hv).ge
  have hz : RCartier (0 : Divisor φ.W) := Session1.realZero
  have hneg : RCartier (-G) := by simpa using Session1.realSmul hc (-1)
  have hnef' : Nef φ.b.f (-G) := by
    refine (nefCurveCriterion _ φ.b.projective φ.normalW _ hneg).mpr fun C hv => ?_
    have h0 : degree C 0 = 0 := by
      have hr : Restricts C.f 0 0 := ⟨0, 0, 0, 0, fun i => i.elim0, by simp, by simp⟩
      simpa using (degreeRestriction C 0 hz φ.normalW).2 0 hr
    exact le_of_eq (by simpa [h0, hzero C hv] using
      (linearDegree φ.normalW C 0 G (-1) hz hc).symm)
  have hpos := negativity φ.b φ.normal φ.normalW G 0 hnef' hpush le_rfl
  have hnon : 0 ≤ -G := by
    refine negativity φ.b φ.normal φ.normalW (-G) 0 (by simpa) ?_ le_rfl
    intro P E he
    simp [hpush P E he]
  have hG : G = 0 := le_antisymm (neg_nonneg.mp hnon) hpos
  ext P
  obtain ⟨E, he⟩ := liftPrime φ.a hx P
  exact (hp P E he).symm.trans (by simp [hG])

lemma lostBound (φ : BirationalContraction π) (hx : IsNormal X.S) (hf : QFactorial X)
    (c : CartierCoordinates π) (J : Set (Prime X))
    (hJ : ∀ P ∈ J, ∃ F : Prime φ.W, φ.a.f F.val = P.val ∧ Exceptional φ.b F) :
    J.Finite ∧ J.ncard ≤ c.rank := by
  have hi : LinearIndependent ℝ (fun P : J => c.coord P.val.divisor) := by
    apply linearIndependent_iff'.mpr
    intro s t ht
    let D := ∑ i ∈ s, t i • i.val.divisor
    have hd := realCartierOfFactorial hf D
    have hc : NumEq π D 0 := by
      apply (c.detects D 0 hd Session1.realZero).mpr
      simpa [D, map_sum] using ht
    have he : TransformsTo φ D 0 := by
      intro E P Q hP hQ
      have hn : P ∉ J := by
        intro hp
        exact (strictPrime (φ := φ) hx E P hP).mp (hJ P hp) (by rw [hQ, Q.property])
      unfold D
      rw [Finsupp.finsetSum_apply, Finsupp.zero_apply]
      symm
      apply Finset.sum_eq_zero
      intro i _
      have hne : P ≠ i.val := fun h => hn (h.symm ▸ i.property)
      rw [Finsupp.smul_apply, Prime.divisor, Finsupp.single_eq_of_ne hne, smul_zero]
    have h0 := vanishesIfExceptional φ hx D hd he hc
    intro i hi
    have hDi : D i.val = t i := by
      unfold D
      rw [Finsupp.finsetSum_apply, Finset.sum_eq_single_of_mem i hi]
      · simp [Prime.divisor]
      · intro j _ hne
        have hne' : i.val ≠ j.val := fun e => hne (Subtype.ext e.symm)
        rw [Finsupp.smul_apply, Prime.divisor, Finsupp.single_eq_of_ne hne', smul_zero]
    rw [← hDi, h0, Finsupp.zero_apply]
  have := hi.finite
  let : Fintype J := Fintype.ofFinite _
  refine ⟨Set.finite_coe_iff.mp hi.finite, ?_⟩
  simpa [Set.ncard, Nat.card_eq_fintype_card, Module.finrank_pi] using hi.fintype_card_le_finrank

end BCHM.NV
end
end
