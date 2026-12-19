module

public import BCHM.Session4.FibreDimensions
public import BCHM.Session1.SystemsHorizontal
public import BCHM.Session1.SystemsTwists
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.Variety.FibreDimensionTotal
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Session4
open Bounded
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}

open Stacks.AlgebraicGeometry.LimitFibreDimensionBound in
private theorem primeImageDim (hp : ProjectiveOver π) (Q : Prime X)
    (hf : ∀ y : U.S, (Q.locus ∩ π ⁻¹' {y}).Finite) :
    topologicalKrullDim Q.locus ≤ topologicalKrullDim (closure ({π Q.val} : Set U.S)) := by
  have := finiteTypeStructure X
  have := finiteTypeStructure U
  have : IsProper π := isProper_of_isProjectiveMorphism π hp.1
  let C := Closeds.closure ({Q.val} : Set X.S)
  let I := Scheme.IdealSheafData.vanishingIdeal C
  let i := I.subschemeι
  let g := i ≫ π
  let z : I.subscheme := ⟨Q.val, subset_closure (Set.mem_singleton Q.val)⟩
  have : IrreducibleSpace I.subscheme :=
    Subtype.irreducibleSpace (isIrreducible_singleton (x := Q.val)).closure
  have : LocallyQuasiFinite g := by
    apply LocallyQuasiFinite.of_finite_preimage_singleton
    intro y
    exact Set.Finite.of_injOn (f := i) (t := Q.locus ∩ π ⁻¹' {y}) (fun x hx => ⟨x.property,hx⟩)
      i.isClosedEmbedding.injective.injOn (hf y)
  have hzero := topologicalKrullDimAt_fiber_le_of_topologicalKrullDim_fiber_le g
    (fun y => topologicalKrullDim_zero_of_discreteTopology (g.fiber y)) z
  have hd := topologicalKrullDim_le_fiber_add_imageClosure k (i ≫ X.toSpec) U.toSpec g
    (by dsimp [g]; rw [Category.assoc, hp.2]) z
  rw [dimReduced] at hd
  refine (dimReduced C).symm.le.trans (hd.trans ?_)
  refine (add_le_add hzero ?_).trans (zero_add _).le
  refine (Topology.IsEmbedding.inclusion ?_).isInducing.topologicalKrullDim_le
  apply closure_minimal _ isClosed_closure
  rintro _ ⟨w,rfl⟩
  exact specializes_iff_mem_closure.mp ((specializes_iff_mem_closure.mpr
    (show i w ∈ closure {Q.val} from w.property)).map π.continuous)

theorem finitePrimeHorizontal (hp : ProjectiveOver π) (Q : Prime X)
    (hd : topologicalKrullDim U.S < topologicalKrullDim X.S)
    (hf : ∀ y : U.S, (Q.locus ∩ π ⁻¹' {y}).Finite) :
    topologicalKrullDim X.S = topologicalKrullDim U.S + 1 ∧ Horizontal π Q := by
  let y := π Q.val
  have h := primeImageDim hp Q hf
  have hle : topologicalKrullDim X.S ≤
      topologicalKrullDim (closure ({y} : Set U.S)) + 1 := by
    rw [dimensionAt X Q.val,Q.property,WithBot.coe_one]
    exact add_le_add h le_rfl
  have hle' : topologicalKrullDim (closure ({y} : Set U.S)) ≤ topologicalKrullDim U.S :=
    Topology.IsInducing.subtypeVal.topologicalKrullDim_le
  obtain ⟨m,hm⟩ := dimensionNatural U
  obtain ⟨n,hn⟩ := dimensionNatural X
  have hmn : m < n := by rw [hm,hn] at hd; exact_mod_cast hd
  have hge : topologicalKrullDim U.S + 1 ≤ topologicalKrullDim X.S := by
    rw [hm,hn]
    exact_mod_cast Nat.succ_le_of_lt hmn
  refine ⟨le_antisymm (hle.trans (add_le_add hle' le_rfl)) hge,?_⟩
  have hzero : Order.coheight y = 0 := by
    by_contra hne
    have hpos : (1 : WithBot ℕ∞) ≤ (Order.coheight y : WithBot ℕ∞) := by
      exact_mod_cast Order.one_le_iff_pos.mpr (pos_of_ne_zero hne)
    exact hd.not_ge (hle.trans ((add_le_add le_rfl hpos).trans_eq (dimensionAt U y).symm))
  have hh := Scheme.le_iff_specializes.mpr (genericPoint_specializes y)
  exact ((Scheme.le_iff_specializes.mp ((Order.coheight_eq_zero.mp hzero) hh)).antisymm
    (genericPoint_specializes y)).eq

theorem amplePrimeHorizontal (hx : IsNormal X.S) (hc : Contraction π)
    (hd : topologicalKrullDim U.S < topologicalKrullDim X.S) (P : Prime X)
    (ha : Ample π P.divisor) : Horizontal π P := by
  have he : 0 ≤ P.divisor := by
    intro Q
    simp only [Prime.divisor,Finsupp.zero_apply,Finsupp.single_apply]
    split <;> simp
  have hr : Bounded.QRel π P.divisor ((1 : ℝ) • P.divisor) :=
    ⟨1,one_pos,by simpa using twistZero π⟩
  obtain ⟨Q,hQ,hp⟩ := horizontalOfAmple hx hc hd he ha one_pos hr
  by_cases h : P = Q
  · exact h.symm ▸ hQ
  · simp [Prime.divisor,h] at hp

end BCHM.Session4
end
end
