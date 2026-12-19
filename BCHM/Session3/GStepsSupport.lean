module

public import BCHM.Divisors
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Dominant

/-! Pulling back the vanishing locus of an effective rational Cartier divisor. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X Y : Variety k}

theorem support_closed (D : Divisor X) : IsClosed (support D) :=
  isClosed_biUnion_finset (fun _ _ => isClosed_closure)

theorem support_of_coeff {D : Divisor X} {P : Prime X} (h : D P ≠ 0) :
    P.val ∈ support D :=
  Set.mem_iUnion₂.mpr ⟨P, Finsupp.mem_support_iff.mpr h, subset_closure rfl⟩

theorem pull_support_subset {D : Divisor X} {G : Divisor Y} {g : Modification Y X}
    (hn : IsNormal X.S) (hp : PullsTo g D G) :
    support G ⊆ g.f ⁻¹' support D := by
  intro x hx
  obtain ⟨E, hE, he⟩ := Set.mem_iUnion₂.mp hx
  have hv : g.f E.val ∈ support D := by
    by_contra hh
    let U : X.S.Opens := ⟨(support D)ᶜ, (support_closed D).isOpen_compl⟩
    have hz : PullbackCoeff g D E 0 := by
      refine ⟨U, 0, Fin.elim0, Fin.elim0, hh, fun i => Fin.elim0 i, ?_, by simp⟩
      intro P hP
      have : D P = 0 := by_contra fun h => hP (support_of_coeff h)
      simp [this]
    exact Finsupp.mem_support_iff.mp hE ((hp E).unique hz hn)
  exact closure_minimal (t := g.f ⁻¹' support D) (Set.singleton_subset_iff.mpr hv)
    ((support_closed D).preimage g.f.continuous) he

theorem pull_support_eq {D : Divisor X} {G : Divisor Y} {g : Modification Y X}
    (hn : IsNormal X.S) (hy : IsNormal Y.S) (hq : QCartier D) (he : 0 ≤ D)
    (hp : PullsTo g D G) : support G = g.f ⁻¹' support D := by
  refine Set.Subset.antisymm (pull_support_subset hn hp) ?_
  intro y hyD
  by_contra hgy
  obtain ⟨m, hm, hcart⟩ := hq
  obtain ⟨V, f, hv, hf, heq⟩ := hcart (g.f y)
  have hv' : Nonempty V := ⟨⟨g.f y, hv⟩⟩
  have heq' : EquationOn (m • D) V f := ⟨hf, heq⟩
  obtain ⟨s, hs, _⟩ := regularInCodimensionOne hn V f fun P hP => by
    have hh : 0 ≤ (ord P f : ℝ) := by
      rw [← heq P hP, Finsupp.nsmul_apply, nsmul_eq_mul]
      exact mul_nonneg (Nat.cast_nonneg _) (he P)
    exact_mod_cast hh
  let U : Y.S.Opens := g.f ⁻¹ᵁ V ⊓ ⟨(support G)ᶜ, (support_closed G).isOpen_compl⟩
  have hu : y ∈ U := ⟨hv, hgy⟩
  have hu' : Nonempty U := ⟨⟨y, hu⟩⟩
  -- The inverse of the pulled-back equation is regular off the pullback support.
  obtain ⟨t, ht, _⟩ := regularInCodimensionOne hy U (g.pull f)⁻¹ fun E hE => by
    have hz : G E = 0 := by_contra fun h => hE.2 (support_of_coeff h)
    have h0 : PullbackCoeff g 0 E 0 :=
      ⟨⊤, 0, Fin.elim0, Fin.elim0, trivial, fun i => Fin.elim0 i, by simp, by simp⟩
    have hmul : PullbackCoeff g (m • D) E 0 := by
      have h := h0.add_smul (hp E) (m:ℝ)
      simpa [hz, Nat.cast_smul_eq_nsmul] using h
    have hval := hmul.unique (heq'.pullCoeff g E hE.1) hn
    rw [ord, Scheme.ord_inv]
    have hh : (0:ℤ) = ord E (g.pull f) := by exact_mod_cast hval
    simp [ord] at hh
    simp [← hh]
  let z := X.S.presheaf.germ V (g.f y) hv s
  have hunit : IsUnit (g.f.stalkMap y z) := by
    refine IsUnit.of_mul_eq_one (Y.S.presheaf.germ U y hu t) ?_
    apply IsFractionRing.injective (Y.S.presheaf.stalk y) Y.S.functionField
    rw [map_mul, map_one, g.pull_stalk, Y.S.algebraMap_germ_eq_germToFunctionField hu,
      ht]
    unfold z
    rw [X.S.algebraMap_germ_eq_germToFunctionField hv, hs,
      mul_inv_cancel₀ ((map_ne_zero_iff g.pull g.pull.injective).mpr hf)]
  have hx : g.f y ∈ X.S.basicOpen s := (X.S.mem_basicOpen s _ hv).mpr
    ((isUnit_map_iff (g.f.stalkMap y).hom z).mp hunit)
  obtain ⟨P, hP, hsp⟩ := Set.mem_iUnion₂.mp (show g.f y ∈ support D from hyD)
  have hspec : P.val ⤳ g.f y := specializes_iff_mem_closure.mpr hsp
  have hval : (ord P f : ℝ) = 0 := by
    rw [← hs, ord, ← X.S.algebraMap_germ_eq_germToFunctionField
      (hspec.mem_open V.isOpen hv), Scheme.ord_algebraMap_eq_zero_of_isUnit
      ((X.S.mem_basicOpen s _ (hspec.mem_open V.isOpen hv)).mp
        (hspec.mem_open (X.S.basicOpen s).isOpen hx))]
    simp
  have hh := heq P (hspec.mem_open V.isOpen hv)
  rw [Finsupp.nsmul_apply, nsmul_eq_mul, hval] at hh
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') (Finsupp.mem_support_iff.mp hP)) hh

theorem modification_surj (g : Modification Y X) : Function.Surjective g.f := by
  have hd := g.birational.isDominant
  have := isProper_of_isProjectiveMorphism g.f g.projective.1
  exact g.f.surjective

end BCHM.Graphs
end
end
