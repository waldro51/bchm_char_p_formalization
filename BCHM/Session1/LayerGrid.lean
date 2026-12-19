module

public import BCHM.Session1.LayerRank
public import BCHM.Session1.MultiProduct
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators

/-! Restriction of a multigraded coordinate ring to a field. All relations
in sufficiently high multidegrees are accounted for by the relations
in a single bounded box of multidegrees. -/
@[expose] public noncomputable section
open Module Submodule
open scoped Pointwise Classical
universe u
namespace BCHM.Session1.Loss
open Multi
variable {k R F K : Type u} [Field k] [CommRing R] [Field K] [Field F]
  [Algebra k R] [Algebra k F] [Algebra k K] {r s : ℕ}

def grid (A : Fin r → Submodule k R) (d : Fin r → ℕ) := ∏ i, A i ^ d i

lemma grid_add (A : Fin r → Submodule k R) (a b : Fin r → ℕ) :
    grid A (a+b) = grid A a * grid A b := by
  simp only [grid,Pi.add_apply,pow_add,Finset.prod_mul_distrib]

lemma grid_scale (A : Fin r → Submodule k R) (a : Fin r → ℕ) (n : ℕ) :
    grid A (fun i => n*a i) = grid A a ^ n := by
  unfold grid
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  dsimp only
  rw [Nat.mul_comm,pow_mul]

lemma map_grid (f : R →ₐ[k] F) (A : Fin r → Submodule k R) (d : Fin r → ℕ) :
    (grid A d).map f.toLinearMap = grid (fun i => (A i).map f.toLinearMap) d := by
  unfold grid
  induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty,Finset.prod_empty]
    simpa using Submodule.map_pow (⊤ : Submodule k R) f 0
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Submodule.map_mul,ih,Submodule.map_pow]

lemma grid_fg {A : Fin r → Submodule k R} (ha : ∀ i, (A i).FG) (d : Fin r → ℕ) :
    (grid A d).FG := by
  unfold grid
  induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
  | empty =>
    simpa using (Submodule.fg_bot (R := k) (M := R)).pow 0
  | @insert i S hi ih => rw [Finset.prod_insert hi]; exact ((ha i).pow _).mul ih

lemma grid_generators (A : Fin r → Submodule k R) (ha : ∀ i, (A i).FG) :
    ∃ (s : ℕ) (x : Fin r → Fin s → R), ∀ i, span k (Set.range (x i)) = A i := by
  choose t y hy using fun i => Submodule.fg_iff_exists_fin_generating_family.mp (ha i)
  let s := Finset.univ.sup t
  let x (i : Fin r) (j : Fin s) := if h : j.val < t i then y i ⟨j.val,h⟩ else 0
  refine ⟨s,x,fun i => ?_⟩
  rw [← hy]
  apply le_antisymm
  · refine span_le.mpr ?_
    rintro _ ⟨j,rfl⟩
    unfold x
    split
    · exact subset_span (Set.mem_range_self _)
    exact zero_mem _
  refine span_mono ?_
  rintro _ ⟨j,rfl⟩
  exact ⟨⟨j.val,j.isLt.trans_le (Finset.le_sup (f := t) (Finset.mem_univ i))⟩,
    dite_eq_left j.isLt⟩

def term (x : Fin r → Fin s → R) (e : Exponents r s) : R :=
  ∏ i, ∏ j, x i j ^ e i j

lemma term_add (x : Fin r → Fin s → R) (a b : Exponents r s) :
    term x (a+b) = term x a * term x b := by
  simp [term,pow_add,Finset.prod_mul_distrib]

lemma term_map (f : R →ₐ[k] F) (x : Fin r → Fin s → R) (e : Exponents r s) :
    f (term x e) = value (fun i => f ∘ x i) e := by
  simp [term,value,map_prod]

lemma grid_span (f : R →ₐ[k] F) (hf : Function.Injective f)
    (A : Fin r → Submodule k R) (x : Fin r → Fin s → R)
    (hx : ∀ i, span k (Set.range (x i)) = A i) (d : Fin r → ℕ) :
    grid A d = span k (term x '' {e | weight e = d}) := by
  apply Submodule.map_injective_of_injective (f := f.toLinearMap) hf
  rw [map_grid,Submodule.map_span,Set.image_image]
  change grid _ _ = span k ((fun e => f (term x e)) '' _)
  simp_rw [term_map]
  rw [product_description,← Submodule.prod_span]
  apply Finset.prod_congr rfl
  intro i _
  dsimp only
  rw [← hx,Submodule.map_span,← Set.range_comp,← Submodule.span_pow]
  rfl

lemma good_inj (p : R →ₐ[k] K) (x : Fin r → Fin s → R) (d : Fin r → ℕ) :
    let y := fun i => p ∘ x i
    ∀ z ∈ span k (Set.range (fun a : good k y d => term x a.val)), p z = 0 → z = 0 := by
  intro y z hz hp
  have hG : (good k y d).Finite := (finite_weight d).subset fun _ h => h.1
  let := hG.fintype
  obtain ⟨c,rfl⟩ := (mem_span_range_iff_exists_fun k).mp hz
  rw [map_sum] at hp
  simp only [map_smul,term_map] at hp
  have hc := Fintype.linearIndependent_iff.mp (independent k y d) c hp
  simp [hc]

end BCHM.Session1.Loss
end
