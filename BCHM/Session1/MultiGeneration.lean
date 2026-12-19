module

public import BCHM.Session1.HilbertLower
import BCHM.Session5.Avoid
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.ResidueField
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Eventual generation by a specified linear system with no base points.
The valuation argument is that of Residues.generation, with generation at
each point required of the smaller system and with no residual divisor. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Polynomial Stacks.HProjective Filter
open scoped Classical Pointwise
universe u
namespace BCHM.Session1
attribute [local instance] Variety.scalars

namespace Series
variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem recurrence {S : ℕ → Set F} {T : Set F} {A : Submodule k F}
    (ht : ∀ t ∈ T, t ∈ A) (hm : ∀ n, A * Submodule.span k (S n) ≤ Submodule.span k (S (n+1)))
    (hf : (Submodule.span (Residues.weight k T) (Residues.progression S 1 0)).FG) :
    ∃ M : ℕ, ∀ m ≥ M, Submodule.span k (S (m+1)) ≤ A * Submodule.span k (S m) := by
  obtain ⟨G,hg,hG⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp hf
  let M := G.sup Polynomial.natDegree
  let U := fun m => Submodule.span k (S m)
  let P := fun p : F[X] => (∀ m, p.coeff m ∈ U m) ∧
    ∀ m ≥ M, p.coeff (m+1) ∈ A * U m
  have h : ∀ p ∈ Submodule.span (Residues.weight k T) (G : Set F[X]), P p := by
    intro p hp
    refine Residues.spanPeriodInduction T _ P ?_ ?_ ?_ ?_ ?_ hp
    · intro g h
      constructor
      · obtain ⟨j,x,hx,rfl⟩ := hg h
        intro m
        by_cases he : j = m
        · subst m
          have hx' : x ∈ U j := Submodule.subset_span (by simpa using hx)
          simpa using hx'
        · simp [coeff_monomial,he]
      · intro m hm
        have hle : g.natDegree ≤ M := Finset.le_sup h
        rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (hle.trans hm))]
        exact zero_mem _
    · exact ⟨by simp,by simp⟩
    · rintro p q ⟨hp,h⟩ ⟨hq,g⟩
      constructor
      · intro m
        rw [coeff_add]
        exact add_mem (hp m) (hq m)
      · intro m hm
        rw [coeff_add]
        exact add_mem (h m hm) (g m hm)
    · rintro c p ⟨hp,h⟩
      constructor
      · intro m
        rw [AddMonoidAlgebra.coeff_smul_apply]
        exact Submodule.smul_mem _ c (hp m)
      · intro m hm
        rw [AddMonoidAlgebra.coeff_smul_apply]
        exact Submodule.smul_mem _ c (h m hm)
    · rintro x hx p ⟨hp,_⟩
      rw [mul_assoc]
      have h (m : ℕ) : (C x * (Polynomial.X * p)).coeff (m+1) ∈ A * U m := by
        rw [coeff_C_mul,coeff_X_mul]
        exact Submodule.mul_mem_mul (ht x hx) (hp m)
      refine ⟨?_,fun m _ => h m⟩
      rintro (_|m)
      · simp
      exact hm m (h m)
  refine ⟨M, fun m hm => Submodule.span_le.mpr fun x hx => ?_⟩
  have hp : monomial (m+1) x ∈ Submodule.span (Residues.weight k T) (G : Set F[X]) := by
    rw [← hG]
    exact Submodule.subset_span ⟨m+1,x,by simpa using hx,rfl⟩
  simpa using (h _ hp).2 m hm

end Series

variable {k : Type u} [Field k] {X U : Variety k} {H : Divisor X}
  {π : X.S ⟶ U.S} {A : Submodule k X.F}

private lemma function_field_ess (X : Variety k) : Algebra.EssFiniteType k X.F := by
  have := NR.varietyFiniteType X
  let η := genericPoint X.S
  let : Algebra k (X.S.residueField η) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop ≫ X.S.Γevaluation η).hom.toAlgebra
  let r : X.F →+* X.S.residueField η := (X.S.residue η).hom
  let e := RingEquiv.ofBijective r ⟨r.injective, X.S.residue_surjective η⟩
  have he : algebraMap k X.F = e.symm.toRingHom.comp (algebraMap k (X.S.residueField η)) := by
    ext a
    exact (e.symm_apply_apply (algebraMap k X.F a)).symm
  rw [← RingHom.essFiniteType_algebraMap, he]
  apply RingHom.EssFiniteType.respectsIso.1
  exact RingHom.essFiniteType_algebraMap.mpr (residueField_essFiniteType k X.toSpec η)

private lemma quotient_regular (hx : IsNormal X.S) {x : X.S} {t : X.F}
    (ht : GeneratesAt H 1 t x) {a : ℕ} {w : X.F} (hw : IsSection H ⊤ a w) :
    ∃ s : X.S.presheaf.stalk x,
      w = algebraMap (X.S.presheaf.stalk x) X.S.functionField s * t^a := by
  by_cases hz : w = 0
  · exact ⟨0,by simp [hz]⟩
  obtain ⟨ht,V,hv,h⟩ := ht
  have hg (P : Prime X) (hp : P.val ∈ V) : 0 ≤ ord P (w/t^a) := by
    have h₁ := (unroundedSectionTest H ⊤ a w hz).mp hw P trivial
    have h₂ := h P hp
    simp only [Nat.cast_one,one_mul] at h₂
    rw [show H P = -(ord P t : ℝ) by linarith] at h₁
    unfold ord at *
    rw [Scheme.ord_div _ hz (pow_ne_zero _ ht),Scheme.ord_pow]
    apply Int.cast_nonneg_iff (R := ℝ) |>.mp
    push_cast
    linarith
  obtain ⟨s,hs⟩ := germ_of_order_nonneg hx hv _ hg
  exact ⟨s,by rw [hs,div_mul_cancel₀ _ (pow_ne_zero _ ht)]⟩

theorem linear_system_generation (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hfg : A.FG) (ha : A ≤ sections H 1) (h : ∀ x, ∃ t ∈ A, GeneratesAt H 1 t x) :
    ∃ M : ℕ, ∀ m ≥ M, sections H (m+1) ≤ A * sections H m := by
  have := isProper_of_isProjectiveMorphism X.toSpec hp
  have := function_field_ess X
  have : IsNagataRing k := IsNagataRing.of_field
  let S := fun m => {w | IsSection H ⊤ m w}
  obtain ⟨T,hT⟩ := hfg
  refine Series.recurrence (S := S) (T := T) (fun t ht => hT ▸ Submodule.subset_span ht)
    (fun m => (Submodule.smul_mono_left ha).trans ((sections_mul H 1 m).trans_eq
      (by rw [Nat.add_comm]; rfl))) ?_
  refine Residues.finiteProgression k S 1 0 T {1} T.finite_toSet (Set.finite_singleton _) ?_
  intro L _ i V y z hc ht hb a w hw
  let W : (Spec (.of k)).affineOpens := ⟨⊤,isAffineOpen_top _⟩
  have : Nonempty (X.toSpec ⁻¹ᵁ W.1) := ⟨⟨genericPoint X.S,trivial⟩⟩
  have hv (c : Γ(Spec (.of k),W.1)) :
      i (X.S.germToFunctionField _ (X.toSpec.app W.1 c)) ∈ V := by
    obtain ⟨b,rfl⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).surjective c
    exact hc b
  obtain ⟨p,_,hr⟩ := Residues.centre X.toSpec W i V hv
  obtain ⟨t,hta,hg⟩ := h p
  have hy : i t * y ∈ V := by
    clear hg
    rw [← hT] at hta
    induction hta using Submodule.span_induction with
    | mem t ht' => exact ht t ht'
    | zero => simp
    | add b c _ _ h₁ h₂ => rw [map_add,add_mul]; exact add_mem h₁ h₂
    | smul c b _ ih =>
      rw [Algebra.smul_def,map_mul,mul_assoc]
      exact mul_mem (hc c) ih
  obtain ⟨s,rfl⟩ := quotient_regular hx hg (a := a) (w := w) (by simpa [S] using hw)
  have hz : z ∈ V := by simpa using hb 1 (Set.mem_singleton 1)
  rw [map_mul,map_pow,mul_assoc (i _),← mul_pow]
  exact mul_mem (mul_mem (hr s) (pow_mem hy a)) hz

end BCHM.Session1
end
