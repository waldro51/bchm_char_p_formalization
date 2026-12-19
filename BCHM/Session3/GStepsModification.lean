module

public import BCHM.Session3.OpenDiscrepancy
import BCHM.Session3.LocalFlips
import BCHM.Session2.ResolutionGraph
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport

/-! Restricting modifications and pullbacks to prescribed open subschemes. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Graphs
open Session3 Session3.Glue
variable {k : Type u} [Field k] {V W X Y : Variety k}

theorem open_modification (g : Modification X W) (hx : IsNormal X.S)
    (i : Y.S ⟶ X.S) [IsOpenImmersion i] (hi : i ≫ X.toSpec = Y.toSpec)
    (j : V.S ⟶ W.S) [IsOpenImmersion j] (hj : j ≫ W.toSpec = V.toSpec)
    (him : Set.range i = g.f ⁻¹' Set.range j) :
    ∃ b : Modification Y V, i ≫ g.f = b.f ≫ j := by
  obtain ⟨L,c,l,hl,hl',_,hc,hcl⟩ := base_open g hx j hj
  let e := IsOpenImmersion.isoOfRangeEq i l (him.trans hcl.symm)
  have hel : e.hom ≫ l = i := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have hpr : ProjectiveOver (X := Y) (U := V) (e.hom ≫ c.f) := by
    refine ⟨IsProjectiveMorphism.of_iso e.symm (Iso.refl _) (by simp) c.projective.1,?_⟩
    rw [Category.assoc,c.projective.2,← hl',← Category.assoc,hel,hi]
  obtain ⟨b,hb⟩ := Resolution.modification_of_birational _ hpr
    ((Open.birational (X := L) (Y := Y) e.hom).comp c.birational)
  exact ⟨b,by rw [hb,Category.assoc,← hc,← Category.assoc,hel]⟩

namespace Discard

theorem pull_open (a : Modification Y X) (b : Modification V W)
    (i : W.S ⟶ X.S) (j : V.S ⟶ Y.S) [IsOpenImmersion i] [IsOpenImmersion j]
    (he : j ≫ a.f = b.f ≫ i) {D : Divisor X} {P : Prime V} {d : ℝ}
    (h : PullbackCoeff a D (Open.prime j P) d) :
    PullbackCoeff b (Open.divisor i D) P d := by
  have := Open.dominant i
  have := Open.dominant j
  obtain ⟨U,r,c,f,hu,hf,ho,hd⟩ := h
  refine ⟨i ⁻¹ᵁ U,r,c,fun l => dominantFunctionFieldMap i (f l),?_,
    fun l => (map_ne_zero _).mpr (hf l),fun Q hQ => ?_,?_⟩
  · change (b.f ≫ i) P.val ∈ U
    rw [← he]
    exact hu
  · simp only [ord,ord_dominantFunctionFieldMap_of_isOpenImmersion]
    exact ho (Open.prime i Q) hQ
  · simp only [Open.pull_square b a i j he,ord,ord_dominantFunctionFieldMap_of_isOpenImmersion]
    exact hd

end Discard
end BCHM.Graphs
end
