module
public import BCHM.Session2.TraceOperator
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.Ring

/-! Linear functionals on a field finite over a subfield. We will use
the pairing with the given structure map and also with its Frobenius
twist. In both cases multiplication by a field element identifies the
overfield with its dual. -/
@[expose] public noncomputable section
open Module
open scoped Classical
universe u
namespace BCHM.Adjunction.Duality
variable {H L : Type u} [Field H] [Field L] {p : ℕ}

theorem fieldDual (g : H →+* L) (hg : g.Finite) (A B : L →+ H)
    (hA : ∀ x y, A (g x * y) = x * A y) (hB : ∀ x y, B (g x * y) = x * B y)
    (ha : ∃ t, A t ≠ 0) : ∃ b, ∀ x, A (b*x) = B x := by
  letI : Algebra H L := g.toAlgebra
  have : Module.Finite H L := hg
  let a : Dual H L := { A with map_smul' := hA }
  let b : Dual H L := { B with map_smul' := hB }
  let e := ((LinearMap.mul H L).compr₂ a)
  have hinj : Function.Injective e := by
    intro x y h
    by_contra hn
    obtain ⟨t,ht⟩ := ha
    have he : A (x * (t/(x-y))) = A (y * (t/(x-y))) :=
      DFunLike.congr_fun h (t/(x-y))
    apply ht
    rw [← mul_div_cancel₀ t (sub_ne_zero.mpr hn),sub_mul,map_sub,he,sub_self]
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := e)
    (show finrank H L = finrank H (Dual H L) from Subspace.dual_finrank_eq.symm)).mp
    hinj
  obtain ⟨z,hz⟩ := hs b
  exact ⟨z,fun x => DFunLike.congr_fun hz x⟩

theorem dualTwist [Algebra H L] [Module.Finite H L] (p : ℕ) [Fact p.Prime] [CharP L p]
    (hp : (frobenius L p).Finite)
    (φ : L →ₗ[H] H) (hφ : ∃ t, φ t ≠ 0)
    (U : L →+ L) (hU : ∀ x t, U (x^p*t) = x*U t) (hu : ∃ t, U t = 1)
    (T : H →+ H) (hT : ∀ x t, T (x^p*t) = x*T t) (ht : ∃ t, T t ≠ 0) :
    ∃ b : L, b ≠ 0 ∧ ∀ t, φ (U (b*t)) = T (φ t) := by
  let g := (frobenius L p).comp (algebraMap H L)
  have hg : g.Finite := RingHom.Finite.comp hp (RingHom.finite_algebraMap.mpr inferInstance)
  obtain ⟨z,hz⟩ := hφ
  have hs (v : H) : ∃ t, φ t = v := by
    refine ⟨(v / φ z) • z,?_⟩
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hz]
  obtain ⟨b,hb⟩ := fieldDual g hg (φ.toAddMonoidHom.comp U) (T.comp φ.toAddMonoidHom)
    (by
      intro x y
      change φ (U ((algebraMap H L x)^p * y)) = x * φ (U y)
      rw [hU,← Algebra.smul_def,map_smul,smul_eq_mul])
    (by
      intro x y
      change T (φ ((algebraMap H L x)^p * y)) = x * T (φ y)
      rw [← map_pow,← Algebra.smul_def,map_smul,smul_eq_mul,hT])
    (by
      obtain ⟨t,ht⟩ := hu
      refine ⟨z^p*t,?_⟩
      change φ (U _) ≠ 0
      rwa [hU,ht,mul_one])
  refine ⟨b,?_,hb⟩
  rintro rfl
  obtain ⟨s,hs'⟩ := ht
  obtain ⟨t,ht⟩ := hs s
  have h := hb t
  change φ (U (0*t)) = T (φ t) at h
  rw [zero_mul,map_zero,map_zero,ht] at h
  exact hs' h.symm

theorem finiteExpansion (g : H →+* L)
    {ι : Type*} [Fintype ι] (c : ι → L)
    (h : ∀ t : L, ∃ v : ι → H, (∑ i, g (v i) * c i) = t) : g.Finite := by
  letI : Algebra H L := g.toAlgebra
  refine Module.Finite.of_fg_top ?_
  have he : Submodule.span H (Set.range c) = ⊤ := by
    apply top_unique
    intro t _
    obtain ⟨v,rfl⟩ := h t
    refine Submodule.sum_mem _ (fun i _ => ?_)
    exact Submodule.smul_mem _ (v i) (Submodule.subset_span (Set.mem_range_self i))
  rw [← he]
  exact Submodule.fg_span (Set.finite_range c)

open Comparison Comparison.Frobenius

theorem frameFinite {k : Type u} [Field k] [PerfectField k] {X : Variety k} {n : ℕ}
    (p : ℕ) [Fact p.Prime] [CharP k p] [CharP X.F p] (K : Frame X n) :
    (frobenius X.F p).Finite := by
  letI := X.scalars
  obtain ⟨z,a,ha⟩ := chooseCoordinates K
  exact finiteExpansion (frobenius X.F p) (fun i : Fin n → Fin p => ∏ j, z j ^ (i j).val)
    (baseCoordinates (p := p) K z a ha).2

end BCHM.Adjunction.Duality
end
