module

public import BCHM.Session1.BrunnGrowth
import Mathlib.RingTheory.Localization.FractionRing

/-! Passing the product inequality from a domain to its field of fractions. -/
@[expose] public noncomputable section
open Module
open scoped Classical Pointwise nonZeroDivisors
universe u
namespace BCHM.Session1.Brunn
open Degree
variable {k R F : Type u} [Field k] [CommRing R] [Field F] [Algebra k R]
  [Algebra k F] [Algebra R F] [IsScalarTower k R F] [IsFractionRing R F] {n : ℕ}

private lemma rank_translate {c : F} (hc : c ≠ 0) (A : Submodule k F) :
    finrank k (liftSpace c A) = finrank k A := by
  apply Eq.symm
  apply LinearEquiv.finrank_eq
  exact Submodule.equivMapOfInjective _ (fun a b he => mul_left_cancel₀ hc he) A

private lemma descend (R : Type u) [CommRing R] [Algebra k R] [Algebra R F]
    [IsScalarTower k R F] [IsFractionRing R F] {A : Submodule k F} (ha : A.FG) :
    ∃ (c : F) (B : Submodule k R), c ≠ 0 ∧ B.FG ∧
      B.map (IsScalarTower.toAlgHom k R F).toLinearMap = liftSpace c A := by
  let f := (IsScalarTower.toAlgHom k R F).toLinearMap
  obtain ⟨s,g,hg⟩ := Submodule.fg_iff_exists_fin_generating_family.mp ha
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples R⁰ Finset.univ g
  let c := algebraMap R F d.val
  have hle : liftSpace c A ≤ LinearMap.range f := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_liftSpace.mp hx
    clear hx
    change c*z ∈ LinearMap.range f
    rw [← hg] at hz
    induction hz using Submodule.span_induction with
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul a x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx
    | mem x hx =>
      obtain ⟨j,rfl⟩ := hx
      have hh := hd j (Finset.mem_univ _)
      rw [Algebra.smul_def] at hh
      exact hh
  have he := Submodule.map_comap_eq_self hle
  refine ⟨c,_,(IsLocalization.map_units F d).ne_zero,?_,he⟩
  rw [← Submodule.fg_map_iff f (IsFractionRing.injective R F),he]
  exact liftSpace_fg c ha

theorem ProductBound.fractionRing (h : ProductBound k R n) : ProductBound k F n := by
  obtain ⟨T,ht,h⟩ := h
  let f := IsScalarTower.toAlgHom k R F
  have hr (W : Submodule k R) :
      finrank k W = finrank k (W.map f.toLinearMap) :=
    (Submodule.equivMapOfInjective f.toLinearMap (IsFractionRing.injective R F) W).finrank_eq
  refine ⟨T.map f.toLinearMap,ht.map _,fun A B ha hb => ?_⟩
  obtain ⟨a,V,ha',hv,he⟩ := descend R ha
  obtain ⟨b,W,hb',hw,he'⟩ := descend R hb
  have hh := h V W hv hw
  change V.map f.toLinearMap = _ at he
  change W.map f.toLinearMap = _ at he'
  have ht' : liftSpace 1 (T.map f.toLinearMap) = T.map f.toLinearMap := by
    ext x
    simp [mem_liftSpace]
  rw [hr V,hr W,hr (V*W*T),Submodule.map_mul,Submodule.map_mul,he,he',
    rank_translate ha',rank_translate hb',liftSpace_mul,
    ← ht',liftSpace_mul,mul_one,rank_translate (mul_ne_zero ha' hb')] at hh
  exact hh

end BCHM.Session1.Brunn
end
