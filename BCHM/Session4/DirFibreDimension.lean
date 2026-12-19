module

public import BCHM.Session4.FibreDimensions
import BCHM.Applications
import BCHM.Session5.MovContractions
import BCHM.Session5.SteinBase
import StacksFrontier.AlgebraicGeometry.Variety.FibreDimension
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.AlgebraicGeometry.Artinian

/-! A contraction of full dimension is a modification. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Scaling
open Session1 Session4
variable {k : Type u} [Field k] {X Y U : Variety k} {f : X.S ⟶ Y.S}

theorem birational_of_finite (hc : Contraction f) (hx : IsNormal X.S)
    (y : Y.S) (hy : (f ⁻¹' {y}).Finite) : ∃ a : Modification X Y, a.f = f := by
  let a := Modification.identity X
  exact NV.birationalOfFiniteFibre hc a.f (NV.contractionOfModification a hx) hc.1
    (Category.id_comp _) y hy

/-- The surjective Stein contraction is an isomorphism over a dense
open once one fibre has dimension zero. -/
theorem dimension_alternative (hc : Contraction f) (hx : IsNormal X.S)
    (hd : topologicalKrullDim X.S ≤ topologicalKrullDim Y.S) :
    ∃ a : Modification X Y, a.f = f := by
  have := finiteTypeStructure X
  have := finiteTypeStructure Y
  have := isProper_of_isProjectiveMorphism _ hc.1.1
  have : Surjective f := ⟨hc.2.2.1⟩
  let y := genericPoint Y.S
  have he := topologicalKrullDim_fiber_genericPoint_eq_imageClosure_sub k
    X.toSpec Y.toSpec f hc.1.2 _ (genericPoint_spec X.S)
  have hgen : f (genericPoint X.S) = genericPoint Y.S :=
    ((tfae_isDominant_of_isIntegral f).out 1 2).mp (inferInstance : IsDominant f)
  rw [hgen,NV.dimImage f hc.2.2.1] at he
  obtain ⟨n,hn⟩ := dimensionNatural X
  obtain ⟨m,hm⟩ := dimensionNatural Y
  rw [hn,hm] at hd he
  have hnm : n ≤ m := by exact_mod_cast hd
  have h0 : topologicalKrullDim (f.fiber y) = 0 := by
    simpa [y,Nat.sub_eq_zero_of_le hnm] using he
  have : IsLocallyNoetherian (f.fiber y) :=
    LocallyOfFiniteType.isLocallyNoetherian (f.fiberToSpecResidueField y)
  have : IsLocallyArtinian (f.fiber y) := IsLocallyArtinian.of_topologicalKrullDim_le_zero h0.le
  obtain ⟨O,ho,_,hi⟩ := Applications.spreadIrreducible f hc hx
  have hirr := NV.irreducibleOverOpen f O hi y ho
  have : IrreducibleSpace (f ⁻¹' {y}) := Subtype.irreducibleSpace hirr
  have : IrreducibleSpace (f.fiber y) :=
    (f.fiberHomeo y).irreducibleSpace_iff.mpr inferInstance
  have : Subsingleton (f.fiber y) := ⟨fun x z => (genericPoint_specializes x).eq.symm.trans
    (genericPoint_specializes z).eq⟩
  apply birational_of_finite hc hx y
  rw [← f.range_fiberι]
  exact Set.finite_range _

end BCHM.Scaling
end
