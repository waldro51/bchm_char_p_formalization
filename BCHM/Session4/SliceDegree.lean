module

public import BCHM.Session4.FibreDimensions
public import BCHM.Foundations
public import BCHM.Session1.Normalize
public import BCHM.Session1.DegreeFrame
import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.OrdPreimmersion
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import StacksFrontier.AlgebraicGeometry.Pullback.StalkFromSpecStalk
import StacksFrontier.AlgebraicGeometry.Variety.FibreDimensionTotal
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Length

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Session4.Slice
open Foundations Session1
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}

/-- On the normal curve obtained by Stein factorization, torsion-freeness
of the source stalks over the base stalks suffices for flatness. -/
theorem flatCurve (hc : Contraction π) (hd : topologicalKrullDim U.S = 1) : Flat π := by
  have hη : π (genericPoint X.S) = genericPoint U.S := by
    obtain ⟨x,hx⟩ := hc.2.2.1 (genericPoint U.S)
    exact ((show π (genericPoint X.S) ⤳ genericPoint U.S from
      hx ▸ (genericPoint_specializes x).map π.continuous).antisymm (genericPoint_specializes _)).eq
  obtain ⟨e,he⟩ := field_map_of_generic π hη
  have he' : Degree.Compatible π e := he
  apply Flat.of_stalkMap
  intro x
  let R := U.S.presheaf.stalk (π x)
  let S := X.S.presheaf.stalk x
  rw [topologicalKrullDim_eq_iSup_krullDimOfRing_stalk] at hd
  have h := (le_iSup (fun y : U.S => ringKrullDim (U.S.presheaf.stalk y)) (π x)).trans hd.le
  have hdim : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr (by rw [Nat.cast_one]; exact h)
  have : Ring.DimensionLEOne R :=
    ⟨fun {_} => Ring.krullDimLE_one_iff_of_noZeroDivisors.mp hdim _⟩
  have : IsDedekindRing R :=
    { (inferInstance : IsNoetherianRing R), (inferInstance : Ring.DimensionLEOne R),
      (hc.2.1.stalk_normal (π x)) with }
  letI := (π.stalkMap x).hom.toAlgebra
  have : Module.IsTorsionFree R S := by
    apply Module.isTorsionFree_iff_algebraMap_injective.mpr
    intro a b hab
    apply IsFractionRing.injective R U.S.functionField
    apply e.injective
    rw [he'.germ,he'.germ]
    exact congrArg (algebraMap S X.S.functionField) hab
  exact inferInstanceAs (Module.Flat R S)

theorem curveOfSurface (hc : Contraction π) (hx : IsNormal X.S)
    (hX : topologicalKrullDim X.S = 2) (hU : topologicalKrullDim U.S = 1)
    (D : Divisor X) : ∃ (G : GenericCurve π) (E : Divisor G.C), G.traces D E := by
  obtain ⟨V,p,hn,hv,hs,_,hgen⟩ := ordinary_fibre hx hc
  have hdV : topologicalKrullDim V.S = 1 := by
    have hdim := (ordinary_dimension hc).symm.trans hX
    rw [← hs.isoPullback.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq,hU] at hdim
    obtain ⟨d,ed⟩ := dimensionNatural V
    rw [ed] at hdim
    have hd : d + 1 = 2 := by exact_mod_cast hdim
    rw [ed,show d = 1 by omega,Nat.cast_one]
  let G : GenericCurve π := ⟨V,p,hs,hdV,hn,hv⟩
  have : IsDominant p := ((tfae_isDominant_of_isIntegral p).out 1 2).mpr hgen
  have : IsPreimmersion p := MorphismProperty.of_isPullback hs.flip inferInstance
  let j : Prime V → Prime X := fun Q => ⟨p Q.val,
    (Stacks.Chow.coheight_eq_of_isDominant_of_isPreimmersion p Q.val).trans Q.property⟩
  have hj : Function.Injective j := fun _ _ e =>
    Subtype.ext (p.isEmbedding.injective (congrArg Subtype.val e))
  refine ⟨G,Finsupp.comapDomain j D hj.injOn,fun P Q h => ?_⟩
  exact congrArg D (show j P = Q from Subtype.ext h)

theorem lengthPositive {S : Scheme.{u}} [IsLocallyNoetherian S] {x : S}
    (hx : closure ({x} : Set S) ∈ irreducibleComponents S) :
    let R := S.presheaf.stalk x
    0 < (Module.length R R).toNat := by
  let R := S.presheaf.stalk x
  have hm : IsMax x := by
    intro y hy
    exact Scheme.le_iff_specializes.mpr (specializes_iff_closure_subset.mpr
      (hx.2 (isIrreducible_singleton (x := y)).closure
        (specializes_iff_closure_subset.mp (Scheme.le_iff_specializes.mp hy))))
  have : IsArtinianRing R := by
    rw [isArtinianRing_iff_krullDimLE_zero,Ring.krullDimLE_iff]
    change ringKrullDim (S.presheaf.stalk x) ≤ _
    rw [ringKrullDim_stalk_eq_coheight,Order.coheight_eq_zero.mpr hm]
    simp
  exact ENat.toNat_pos (Module.length_pos.ne') Module.length_ne_top

theorem cycleVertical {y : U.S} (hy : IsClosed ({y} : Set U.S)) {n : ℕ}
    (F : FibreCycle π y n) (i : Fin n) (x : (F.curves i).T.S) : π ((F.curves i).f x) = y := by
  have hη : π ((F.curves i).f (genericPoint (F.curves i).T.S)) = y := by
    rw [F.generic i]
    have hmem : π.fiberι y (F.pt i) ∈ Set.range (π.fiberι y) := Set.mem_range_self _
    rw [π.range_fiberι] at hmem
    exact hmem
  exact ((genericPoint_specializes x).map (π.continuous.comp (F.curves i).f.continuous)).mem_closed
    hy hη

/-- The multiplicity of each component in the closed fibre is positive
even when the fibre has nonreduced components. -/
theorem specialZero [IsAlgClosed k] (hc : Contraction π) (hx : IsNormal X.S)
    (hX : topologicalKrullDim X.S = 2) (hU : topologicalKrullDim U.S = 1)
    (D : Divisor X) (hD : Cartier D)
    (hn : ∀ C : Curve X, C.Vertical π → 0 ≤ degree C D)
    {y : U.S} (hy : IsClosed ({y} : Set U.S))
    (hz : ∀ C : Curve X, (∀ x, π (C.f x) = y) → degree C D = 0)
    {z : U.S} (hzc : IsClosed ({z} : Set U.S)) {x : X.S} (hxz : π x = z) :
    ∃ C : Curve X, x ∈ Set.range C.f ∧ degree C D = 0 := by
  have := isProper_of_isProjectiveMorphism _ hc.1.1
  have hf := flatCurve hc hU
  obtain ⟨G,E,he⟩ := curveOfSurface hc hx hX hU D
  obtain ⟨n,F,hF⟩ := flatDegree hx hc.1 hf hc.2.2.1 G D E hD he y hy
  have hzero : curveDegree E = 0 := by
    rw [hF]
    exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (hz (F.curves i) (cycleVertical hy F i))
  obtain ⟨m,A,hA⟩ := flatDegree hx hc.1 hf hc.2.2.1 G D E hD he z hzc
  have hx' : x ∈ Set.range (π.fiberι z) := by rw [π.range_fiberι]; exact hxz
  obtain ⟨u,hu⟩ := hx'
  obtain ⟨i,hi⟩ := A.components.ge (irreducibleComponent_mem_irreducibleComponents u)
  have hui : u ∈ closure ({A.pt i} : Set (π.fiber z)) := by
    rw [show closure ({A.pt i} : Set (π.fiber z)) = _ from hi]
    exact mem_irreducibleComponent
  refine ⟨A.curves i,?_,?_⟩
  · have hsp := (specializes_iff_mem_closure.mpr hui).map (π.fiberι z).continuous
    rw [hu] at hsp
    have := X.quasiProjective.isSeparated
    have := isProper_of_isProjectiveMorphism (A.curves i).f
      (IsProjectiveMorphism.of_comp _ X.toSpec (by rw [(A.curves i).overK]; exact (A.curves i).proper))
    exact hsp.mem_closed (A.curves i).f.isClosedMap.isClosed_range ⟨_,A.generic i⟩
  · have : LocallyOfFiniteType π := inferInstance
    have : LocallyOfFiniteType (π.fiberToSpecResidueField z) :=
      inferInstanceAs (LocallyOfFiniteType (pullback.snd π (U.S.fromSpecResidueField z)))
    have : IsLocallyNoetherian (π.fiber z) :=
      LocallyOfFiniteType.isLocallyNoetherian (π.fiberToSpecResidueField z)
    have hm := lengthPositive (S := π.fiber z) (x := A.pt i) (A.components.le (Set.mem_range_self i))
    unfold FibreCycle.total at hA
    have hnon (j : Fin m) : 0 ≤ degree (A.curves j) D :=
      hn _ fun a b => (cycleVertical hzc A j a).trans (cycleVertical hzc A j b).symm
    have ht := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      mul_nonneg (Nat.cast_nonneg _) (hnon j))).mp (hA.symm.trans hzero) i (Finset.mem_univ i)
    exact (mul_eq_zero.mp ht).resolve_left (Nat.cast_ne_zero.mpr hm.ne')

end BCHM.Session4.Slice
end
end
