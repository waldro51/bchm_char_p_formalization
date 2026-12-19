module

public import BCHM.Session2.ResolutionNormalPrime
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import BCHM.Session1.ChartClearing
import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceCharts.AffineOverBase
import StacksFrontier.AlgebraicGeometry.Divisors.PuncturedSpectrumAffineCriterion

/-! An affine generation locus pulls back exactly. Every point
of the complement specializes from a missing prime, where the
order of the section is positive. No normality of the target
of the finite modification is needed. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.NormalFan
open Resolution
variable {k : Type u} [Field k] {X Y Z W : Variety k} {m : ℕ}
    {F : Fan m} {T U : FanModel F W} {i : Fin m}


theorem boundary (U : Y.S.Opens) (hU : IsAffineOpen U)
    (hn : (U : Set Y.S).Nonempty) (z : Y.S) (hz : z ∉ U) :
    ∃ E : Prime Y, E.val ∉ U ∧ E.val ⤳ z := by
  have := Y.quasiProjective.isSeparated
  have : IsAffineHom U.ι := by
    refine isAffineHom_of_forall_exists_isAffineOpen U.ι fun x => ?_
    obtain ⟨V,hV,hxV,-⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
    refine ⟨V,hxV,hV,U.ι.isAffineOpen_iff_of_isOpenImmersion.mp ?_⟩
    rw [U.ι.image_preimage_eq_opensRange_inf,Scheme.Opens.opensRange_ι]
    exact (isAffineHom_diagonal_iff (f := Y.toSpec)).mp inferInstance ⊤
      (isAffineOpen_top _) U (by simp) V (by simp) hU hV
  let B := (U : Set Y.S)ᶜ
  have : QuasiSober B := U.isOpen.isClosed_compl.isClosedEmbedding_subtypeVal.quasiSober
  let C : irreducibleComponents B :=
    ⟨irreducibleComponent ⟨z,hz⟩,irreducibleComponent_mem_irreducibleComponents _⟩
  let t := (genericPoints.ofComponent C).val
  have ht : t ⤳ (⟨z,hz⟩ : B) := (genericPoints.isGenericPoint_ofComponent C).specializes
    mem_irreducibleComponent
  have hco : Order.coheight t.val = 1 := by
    have hd := Stacks.Divisors.ringKrullDim_stalk_at_genericPoint_compl_affineOpenImmersion_eq_one
      Y.S U C.property (genericPoints.isGenericPoint_ofComponent C) (.inl (U.isOpen.dense hn))
    rw [ringKrullDim_stalk_eq_coheight] at hd
    exact_mod_cast hd
  exact ⟨⟨t.val,hco⟩,t.property,ht.map continuous_subtypeVal⟩

namespace Mark
variable {a : Modification Y X} (R : Mark a)

theorem ampleCartier {D : Divisor X} {π : X.S ⟶ W.S} (h : AmpleCartier π D) :
    AmpleCartier (a.f ≫ π) (R.lift D) := by
  refine ⟨R.cartier h.1,fun V y hy => ?_⟩
  obtain ⟨m,t,U,hm,ht,hu,hU,he⟩ := h.2 V (a.f y) hy
  have := R.finite
  refine ⟨m,a.pull t,a.f ⁻¹ᵁ U,hm,R.section_iff.mpr ht,hu,hU.preimage _,fun z => ?_⟩
  constructor
  · intro hz
    obtain ⟨hz',hg⟩ := (he _).mp hz
    exact ⟨hz',R.generates hg⟩
  rintro ⟨hz,hn,A,hA,hg⟩
  by_contra hh
  obtain ⟨P,hP,hp⟩ := boundary (a.f ⁻¹ᵁ U) (hU.preimage _) ⟨y,hu⟩ z hh
  have hv : (R.prime P).val ∈ π ⁻¹ᵁ V.val := by
    rw [← R.place]
    exact hp.mem_open ((a.f ≫ π) ⁻¹ᵁ V.val).isOpen hz
  have hsg : ¬ GeneratesAt D m t (R.prime P).val := by
    intro h'
    apply hP
    change a.f P.val ∈ U
    rw [R.place]
    exact (he _).mpr ⟨hv,h'⟩
  have hpos := Session1.generator_boundary ((map_ne_zero_iff _ a.pull.injective).mp hn)
    ht _ hv hsg
  rw [← R.order] at hpos
  exact hpos.ne' (hg P (hp.mem_open A.isOpen hA))

theorem ample {D : Divisor X} {π : X.S ⟶ W.S} (h : Ample π D) :
    Ample (a.f ≫ π) (R.lift D) := by
  obtain ⟨n,c,A,hA,rfl⟩ := h
  refine ⟨n,c,fun i => R.lift (A i),fun i => ⟨(hA i).1,R.ampleCartier (hA i).2⟩,?_⟩
  ext P
  simp only [R.coeff,Finsupp.finsetSum_apply,Finsupp.smul_apply]

end Mark

end BCHM.Comparison.NormalFan
end
