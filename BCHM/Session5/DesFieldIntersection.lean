module

public import BCHM.Session5.DesSlicing
import BCHM.Session5.DimCurve
import BCHM.Session2.AdjunctionResidue
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! Numerical equivalence over the ground field, with the full residue
degrees. The induction on dimension uses only normalization of primes. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.NV.Increment
open Session1 Dimension.CurveTheory
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X : Variety k} {n : ℕ}

lemma no_prime_of_dim_zero (hd : topologicalKrullDim X.S = 0) : IsEmpty (Prime X) := by
  refine ⟨fun P => ?_⟩
  have hle : (Order.coheight P.val : WithBot ℕ∞) ≤ 0 := by
    rw [← hd,topologicalKrullDim,Order.krullDim_eq_of_orderIso irreducibleSetEquivPoints]
    exact Order.coheight_le_krullDim _
  rw [P.property,WithBot.coe_one] at hle
  exact (not_le_of_gt zero_lt_one) hle

lemma value_zero_dim (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (I : IntersectionForm X 0) (A : Fin 0 → Divisor X) :
    I.value A = Module.finrank k X.F := by
  have := no_prime_of_dim_zero (X := X) (by simpa using I.dimension)
  obtain ⟨H,hH⟩ := polarizedExists hx hp
  have h := I.normalized H hH.1 (abs_of_polar hp hH)
  have he (m : ℕ) : hZero (m • H) = Module.finrank k X.F := by
    have hs : {s : X.F | IsSection (m • H) ⊤ 1 s} = Set.univ :=
      Set.eq_univ_of_forall fun s => Or.inr fun P => isEmptyElim P
    rw [hZero,hs,Submodule.span_univ,finrank_top]
  rw [show A = fun _ => H from Subsingleton.elim _ _]
  exact tendsto_nhds_unique h (by simpa only [he,pow_zero,Nat.factorial_zero,
    Nat.cast_one,one_mul,div_one] using
      (tendsto_const_nhds (x := (Module.finrank k X.F : ℝ)) (f := (atTop : Filter ℕ))))

lemma Slice.degree_zero {P : Prime X} (S : Slice P 0) (A : Fin 0 → Divisor S.Y) :
    S.form.value A = fieldDegree X P := by
  rw [value_zero_dim S.normal S.proj]
  let x := S.f (genericPoint S.Y.S)
  let : Algebra k (X.S.residueField x) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop ≫ X.S.Γevaluation x).hom.toAlgebra
  obtain ⟨e,_⟩ := Adjunction.residueEquiv S.f S.hk S.surj
  rw [fieldDegree,← S.generic]
  exact congrArg Nat.cast e.toLinearEquiv.finrank_eq.symm

lemma value_one_dim (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (I : IntersectionForm X 1) {D : Divisor X} (hd : RCartier D)
    (A : Fin 0 → Divisor X) : I.value (Fin.cons D A) = weighted X D := by
  let S := fun P : Prime X => (sliceExists (n := 0) hp I.dimension P).some
  rw [mixedSlice hx hp I S hd A (fun i => i.elim0),weighted_eq]
  simp only [evaluation,Finsupp.linearCombination_apply,Finsupp.sum,smul_eq_mul,sliced,
    Slice.degree_zero]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma field_zero_curve (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hd : topologicalKrullDim X.S = 1) {D : Divisor X} (ht : FieldTrivial D) :
    weighted X D = 0 := by
  let C := asCurve hp hd hx
  obtain ⟨G,hG,h⟩ := ht.2 C
  have hi : Restricts C.f D D := by
    obtain ⟨r,c,T,hT,he⟩ := ht.1
    exact ⟨r,c,T,T,fun i => identityRestriction _ (hT i),he,he⟩
  exact (weightedUnique hx C hi hG).trans h

lemma mixedFieldZero (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (I : IntersectionForm X (n+1)) {D : Divisor X} (ht : FieldTrivial D)
    (A : Fin n → Divisor X) (ha : ∀ i, RCartier (A i)) : I.value (Fin.cons D A) = 0 := by
  induction n generalizing X with
  | zero =>
    exact (value_one_dim hx hp I ht.1 A).trans
      (field_zero_curve hx hp (by simpa using I.dimension) ht)
  | succ n ih =>
    let S := fun P : Prime X => (sliceExists hp I.dimension P).some
    have hI : Brunn.Form I.value := ⟨I.linear,I.symmetric⟩
    have he := congrFun (hI.swap D (A 0)) (Fin.tail A)
    unfold Brunn.fix at he
    rw [Fin.cons_self_tail] at he
    rw [he,mixedSlice hx hp I S (ha 0) _ (by
      simp [Fin.forall_fin_succ,ht.1,Fin.tail,ha])]
    simp only [evaluation,Finsupp.linearCombination_apply,Finsupp.sum,smul_eq_mul]
    apply Finset.sum_eq_zero
    intro P _
    apply mul_eq_zero_of_right
    unfold sliced
    rw [Fin.comp_cons]
    exact ih (S P).normal (S P).proj _ (fieldPull hx (S P).hk ht (trace_spec hx _ ht.1))
      _ (fun i => trace_real hx (S P).f (ha i.succ))

end BCHM.NV.Increment
end
