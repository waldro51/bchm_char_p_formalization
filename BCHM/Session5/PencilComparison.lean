module

public import BCHM.Session5.MovCovers
public import BCHM.Session1.PrincipalDegree
import BCHM.Session1.Restriction
import BCHM.Session5.AffineProjection
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Tactic.Linarith

/-! The degree of a pencil without a base point on the curve is the sum
of the pole orders of its ratio. This gives the degree bound from two
sections of a power of the testing divisor. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NR.Projection
open Session1 NV
variable {k : Type u} [Field k] [IsAlgClosed k] {W T C : Variety k} {c : C.S ⟶ W.S}
attribute [local instance] Variety.scalars

theorem hasPole (a : Modification T W) (hk : c ≫ W.toSpec = C.toSpec)
    {y : W.F} {r : C.F} (hr : RestrictsFunction c y r) (hr' : r ≠ 0)
    {B : Divisor C} (hp : ∀ P ∈ B.support, (ord P r : ℝ) + B P = 0)
    (hb : B ≠ 0) : Transcendental k (a.pull y) := by
  intro h
  have hm : a.pull y ∈ algebraicClosure k T.F := mem_algebraicClosure_iff.mpr h
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k T.F)] at hm
  obtain ⟨u,hu⟩ := IntermediateField.mem_bot.mp hm
  have he : algebraMap k W.F u = y :=
    a.pull.injective ((fieldCompatibility (e := a.pull.toRingHom) a.projective.2 a.generic u).trans hu)
  have h' : RestrictsFunction c y (algebraMap k C.F u) := by
    letI := (Row.scalar W ⊤).toAlgebra
    have : Nonempty (c ⁻¹ᵁ (⊤ : W.S.Opens)) := ⟨⟨genericPoint C.S,trivial⟩⟩
    have hv := onModel_restrict hk (U := ⊤) (by trivial) (algebraMap k Γ(W.S,⊤) u)
    rwa [AlgHom.commutes,AlgHom.commutes,he] at hv
  have hh := restrict_unique hr h'
  have hu' : u ≠ 0 := by intro e; exact hr' (hh.trans (by rw [e,map_zero]))
  apply hb
  ext P
  by_cases hP : P ∈ B.support
  · have hzero : ord P r = 0 := by
      rw [hh,ord]
      let f := (Scheme.ΓSpecIso (.of k)).inv ≫ C.toSpec.appTop
      exact Scheme.ord_of_isUnit ((isUnit_iff_ne_zero.mpr hu').map f.hom) (Opens.mem_top _)
    simpa [hzero] using hp P hP
  exact Finsupp.notMem_support_iff.mp hP

omit [IsAlgClosed k] in
theorem totalNonneg {A : Divisor C} (ha : 0 ≤ A) : 0 ≤ total C A := by
  rw [total_eq]
  exact Finset.sum_nonneg (fun P _ => ha P)

theorem comparePole (F : Curve W) {B H : Divisor F.T} {r : F.T.F} (hr : r ≠ 0)
    (hp : ∀ P ∈ B.support, (ord P r : ℝ) + B P = 0) (d : ℕ)
    {z : F.T.F} (hz : z ≠ 0) (hs : IsSection (d • H) ⊤ 1 z)
    (hs' : IsSection (d • H) ⊤ 1 (z*r)) : total F.T B ≤ d * total F.T H := by
  obtain ⟨G,hG,_⟩ := principalExists z hz
  have h : 0 ≤ G + d • H - B := by
    intro P
    rw [Finsupp.zero_apply,Finsupp.sub_apply,Finsupp.add_apply,hG.2]
    by_cases hP : P ∈ B.support
    · have hh := (unroundedSectionTest _ _ _ _ (mul_ne_zero hz hr)).mp hs' P trivial
      rw [Nat.cast_one,one_mul,ord,Scheme.ord_mul hz hr,Int.cast_add] at hh
      have he := hp P hP
      unfold ord at he ⊢
      linarith
    simpa [Finsupp.notMem_support_iff.mp hP] using
      (unroundedSectionTest _ _ _ _ hz).mp hs P trivial
  have h' := totalNonneg h
  rwa [map_sub,map_add,map_nsmul,degree_principal F hG,zero_add,nsmul_eq_mul,sub_nonneg] at h'

end BCHM.NR.Projection
end
