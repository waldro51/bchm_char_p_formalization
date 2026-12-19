module

public import BCHM.Session2.TraceCoordinates
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Determinant

/-! The top projection for a p-basis on a field changes by the scalar
between the two differential forms. We use the inverse Cartier isomorphism
in the same way as the trace formula for a variety in TraceCoordinates. -/
@[expose] public noncomputable section
open KaehlerDifferential KaehlerDifferential.Cartier exteriorPower
open scoped Classical
universe u
namespace BCHM.Graphs.Canonical
open Comparison.Frobenius
variable {k F : Type u} [Field k] [Field F] [Algebra k F] [PerfectField k]
    {n p : ℕ} [CharP k p] [CharP F p] [Fact p.Prime]

abbrev form (k : Type u) [Field k] [Algebra k F] (x : Fin n → F) :=
  ιMulti F n (fun i => D k F (x i))

private theorem basis {x : Fin n → F} (hx : PBasis k x p) :
    ∃ b : Module.Basis (Fin n) F Ω[F⁄k], ∀ i, b i = D k F (x i) := by
  obtain ⟨hl,hs⟩ := (pBasis_iff_basis_differentials (k := k) x p).mp hx
  exact ⟨Module.Basis.mk hl hs,fun _ => Module.Basis.mk_apply _ _ _⟩

theorem form_ne {x : Fin n → F} (hx : PBasis k x p) : form k x ≠ 0 := by
  obtain ⟨b,hb⟩ := basis hx
  intro h
  have h' := congrArg (alternatingMapLinearEquiv b.det) h
  rw [form,← show (⇑b) = (fun i => D k F (x i)) from funext hb,
    alternatingMapLinearEquiv_apply_ιMulti,Module.Basis.det_self,map_zero] at h'
  exact one_ne_zero h'

private theorem closedTop (b : Module.Basis (Fin n) F Ω[F⁄k])
    (z : ⋀[F]^n Ω[F⁄k]) : deRhamDifferential (A := k) n z = 0 := by
  have : Module.Finite F Ω[F⁄k] := Module.Finite.of_basis b
  have : Subsingleton (⋀[F]^(n+1) Ω[F⁄k]) := by
    apply (Module.finrank_zero_iff (R := F)).mp
    rw [exteriorPower.finrank_eq,Module.finrank_eq_card_basis b,Fintype.card_fin]
    exact Nat.choose_eq_zero_of_lt (Nat.lt_succ_self _)
  exact Subsingleton.elim _ _

private theorem primeProjection (x : Fin n → F)
    (b : Module.Basis (Fin n) F Ω[F⁄k]) (hb : ∀ i, b i = D k F (x i))
    (c : (Fin n → Fin p) → F) (j : Fin p) (hj : j.val+1 = p) :
    projList p k x b (List.finRange n) n (BCHM.Comparison.Frobenius.evaluate x p c • form k x) =
      (c (fun _ => j))^p •
        ιMulti F n (fun i => x i ^ (p-1) • D k F (x i)) := by
  let J : Fin n → Fin p := fun _ => j
  have hproj (i : Fin n → Fin p) :
      (∀ l ∈ List.finRange n, p ∣ (i l).val + ∑ t : Fin n, if id t = l then 1 else 0) ↔ i = J := by
    simp only [id_eq, List.mem_finRange, forall_const, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    constructor
    · intro h
      funext l
      have hh := Nat.le_of_dvd (Nat.succ_pos _) (h l)
      exact Fin.ext (show (i l).val = j.val by omega)
    · rintro rfl l
      exact hj.symm ▸ dvd_refl _
  have he : BCHM.Comparison.Frobenius.evaluate x p c • form k x = ∑ i,
      spanForm p k x (c i) (fun l => (i l).val) id := by
    rw [BCHM.Comparison.Frobenius.evaluate, Finset.sum_smul]
    rfl
  rw [he, map_sum]
  simp only [projList_spanForm p hb,hproj]
  rw [Finset.sum_ite_eq' Finset.univ J, ite_eq_left (Finset.mem_univ _)]
  have hj' : j.val = p-1 := by omega
  have hm : ιMulti F n (fun i => x i ^ (p-1) • D k F (x i)) =
      (∏ i, x i ^ (p-1)) • form k x :=
    (ιMulti F n).toMultilinearMap.map_smul_univ (fun i => x i ^ (p-1))
      (fun i => D k F (x i))
  rw [hm, smul_smul]
  simp only [spanForm, monomial, J, hj', id_eq, form]

private theorem equation {x : Fin n → F} (hx : PBasis k x p)
    (j : Fin p) (hj : j.val+1 = p) (A : F →+ F)
    (ha : ∀ c, A (BCHM.Comparison.Frobenius.evaluate x p c) = c (fun _ => j)) (z : F) :
    ∃ w : closedForms p k F n, (w : twistedForms p k F n) = twist p (z • form k x) ∧
      cohomologyMk p k F n w = inverseCartier p k F n (A z • form k x) := by
  obtain ⟨b,hb⟩ := basis hx
  obtain ⟨c,rfl⟩ := (show Function.Bijective (BCHM.Comparison.Frobenius.evaluate x p) from coordinatesOfBasis x hx).2 z
  have hd := closedTop b (BCHM.Comparison.Frobenius.evaluate x p c • form k x)
  refine ⟨⟨twist p _, (twist_mem_closedForms _).mpr hd⟩,rfl,?_⟩
  have hex := (projList_closed p (List.finRange n) n _ hd (t := x) (b := b)).2
  have hr : inverseCartier p k F n (form k x) =
      cohomologyMk p k F n (wedgeClosed p k F n (cartierForm p ∘ x)) := by
    unfold form
    rw [inverseCartier_ιMulti_D]
  rw [ha, map_smul (inverseCartier p k F n), hr,
    ← map_smul (cohomologyMk p k F n), cohomologyMk_eq_iff, Submodule.coe_smul,
    coe_wedgeClosed_cartierForm, smul_twist]
  rw [map_sub,primeProjection x b hb c j hj] at hex
  exact hex

theorem change_pairing {x y : Fin n → F} (hx : PBasis k x p) (hy : PBasis k y p)
    (j : Fin p) (hj : j.val+1 = p) (A B : F →+ F)
    (ha : ∀ c, A (BCHM.Comparison.Frobenius.evaluate x p c) = c (fun _ => j))
    (hb : ∀ c, B (BCHM.Comparison.Frobenius.evaluate y p c) = c (fun _ => j)) :
    ∃ t : F, t ≠ 0 ∧ ∀ z, t * B z = A (t * z) := by
  obtain ⟨b,he⟩ := basis hx
  have : Module.Finite F Ω[F⁄k] := Module.Finite.of_basis b
  have hd : Module.finrank F (⋀[F]^n Ω[F⁄k]) = 1 := by
    rw [exteriorPower.finrank_eq,Module.finrank_eq_card_basis b,Fintype.card_fin,Nat.choose_self]
  obtain ⟨t,ht⟩ := exists_smul_eq_of_finrank_eq_one hd (form_ne hx) (form k y)
  refine ⟨t,fun h => form_ne hy (by rw [← ht,h,zero_smul]),fun z => ?_⟩
  obtain ⟨w,hw,hew⟩ := equation hy j hj B hb z
  obtain ⟨v,hv,hev⟩ := equation hx j hj A ha (t*z)
  have h : w = v := by
    apply Subtype.ext
    rw [hw,hv,← ht,smul_smul,mul_comm]
  have hi := (inverseCartier_bijective_of_isFrobeniusCoordinates p he
    (coordinatesOfBasis x hx) n).1
  exact smul_left_injective F (form_ne hx) (hi (by
    rw [← ht,smul_smul,mul_comm (B z)] at hew
    rw [← hew,← hev,h]))


theorem operator {x : Fin n → F} (hx : PBasis k x p) (j : Fin p) :
    ∃ A : F →+ F, (∀ c, A (BCHM.Comparison.Frobenius.evaluate x p c) = c (fun _ => j)) ∧
      ∀ a z : F, A (a^p*z) = a*A z := by
  have he : Function.Bijective (BCHM.Comparison.Frobenius.evaluate x p) := coordinatesOfBasis x hx
  let l := Equiv.ofBijective (BCHM.Comparison.Frobenius.evaluate x p) he
  let f : F → F := fun z => l.symm z (fun _ => j)
  have h (c) : f (BCHM.Comparison.Frobenius.evaluate x p c) = c (fun _ => j) := by
    change l.symm (l c) _ = _
    rw [Equiv.symm_apply_apply]
  have hadd (a z : F) : f (a+z) = f a + f z := by
    obtain ⟨b,rfl⟩ := he.2 a
    obtain ⟨c,rfl⟩ := he.2 z
    have hc : BCHM.Comparison.Frobenius.evaluate x p (fun i => b i+c i) = BCHM.Comparison.Frobenius.evaluate x p b + BCHM.Comparison.Frobenius.evaluate x p c := by
      simp only [BCHM.Comparison.Frobenius.evaluate,add_pow_char,add_mul,Finset.sum_add_distrib]
    rw [← hc,h,h,h]
  let A : F →+ F := { toFun := f
                      map_zero' := by simpa using (add_left_cancel (show f 0 + f 0 = f 0 + 0 by rw [← hadd,zero_add,add_zero]))
                      map_add' := hadd }
  refine ⟨A,h,fun a z => ?_⟩
  change f (a^p*z) = a*f z
  obtain ⟨b,rfl⟩ := he.2 z
  have hb : BCHM.Comparison.Frobenius.evaluate x p (fun i => a*b i) = a^p*BCHM.Comparison.Frobenius.evaluate x p b := by
    simp only [BCHM.Comparison.Frobenius.evaluate,Finset.mul_sum,mul_pow,mul_assoc]
  rw [← hb,h,h]

end BCHM.Graphs.Canonical
end
