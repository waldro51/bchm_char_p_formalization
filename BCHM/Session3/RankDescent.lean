module
public import BCHM.Session3.RankSpread
import StacksFrontier.AlgebraicGeometry.FieldExtensionDescent.InvertibleDescent
import StacksFrontier.AlgebraicGeometry.AmpleFibreNeighbourhood.RelativelyAmpleNeighbourhood

/-! Spreading one line bundle suffices. Its complementary factor is
constructed over the same finite type algebra. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.FieldExtensionDescent
open Stacks.Ample
open Stacks.AmpleLocallyClosed (pullbackModule)
open Stacks.RelativeAmpleBaseChange (pullbackModuleCompIso pullbackModuleCongr)
open scoped Classical
universe u
namespace BCHM.Session3.Rank
variable {k K : Type u} [Field k] [Field K] {X W : Variety k} {Y Z : Variety K}
  {π : X.S ⟶ W.S} {ρ : Y.S ⟶ Z.S}

theorem fibre_open : FibreOpen.{u} := by
  intro A B g _ _ L _ w hw
  exact Stacks.AmpleFibreNeighbourhood.exists_mem_isRelativelyAmple_of_isAmple_fibre g L w hw

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
theorem descend_line (e : k →+* K) (i : Y.S ⟶ X.S)
    (hi : IsPullback i Y.toSpec X.toSpec (Spec.map (CommRingCat.ofHom e)))
    (L : Y.S.Modules) (hL : IsInvertibleModule Y.S L) : Nonempty (LineStage e i L) := by
  letI := e.toAlgebra
  let s := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let h : IsPullback Y.toSpec i s X.toSpec := hi.flip
  let u := h.isoPullback
  have := X.compact
  have := X.quasiProjective.isSeparated
  have := quasiSeparatedSpace_of_quasiSeparated X.toSpec
  let A := pullbackModule u.inv L
  obtain ⟨l,M,hM,⟨eM⟩⟩ := exists_isInvertible_baseChangeDiagram_pullback_iso k K X.toSpec A
    (inferInstanceAs (IsInvertibleModule _ A))
  let d := ((specDiagram k K).obj l).hom
  let v : Spec (.of K) ⟶ ((specDiagram k K).obj l).left :=
    ((specLimitCone k K).cone.π.app l).left
  let α : pullback s X.toSpec ⟶ pullback d X.toSpec :=
    (baseChangeLimitCone k K X.toSpec).cone.π.app l
  have hf : LocallyOfFiniteType d := by
    unfold d
    rw [specDiagram_obj_hom,HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr (inferInstance :
      Algebra.FiniteType k (l.unop : Subalgebra k K))
  have he : v ≫ d = s := Over.w ((specLimitCone k K).cone.π.app l)
  have e₁ : α ≫ pullback.fst d X.toSpec = pullback.fst s X.toSpec ≫ v := by
    exact pullback.lift_fst _ _ _
  have e₂ : α ≫ pullback.snd d X.toSpec = pullback.snd s X.toSpec := by
    exact pullback.lift_snd _ _ _
  refine ⟨⟨_,d,hf,?_,?_,_,_,_,(IsPullback.of_hasPullback d X.toSpec).flip,v,he,u.hom ≫ α,
    ?_,?_,M,hM,?_⟩⟩
  · exact inferInstanceAs (CompactSpace (Spec (.of (l.unop : Subalgebra k K))))
  · exact inferInstanceAs (IrreducibleSpace (Spec (.of (l.unop : Subalgebra k K))))
  · rw [Category.assoc,e₂]
    exact h.isoPullback_hom_snd
  · rw [Category.assoc,e₁,← Category.assoc,h.isoPullback_hom_fst]
  · exact pullbackModuleCompIso u.hom α M ≪≫ (Scheme.Modules.pullback u.hom).mapIso eM.symm ≪≫
      (pullbackModuleCompIso u.hom u.inv L).symm ≪≫ pullbackModuleCongr u.hom_inv_id L ≪≫
      (Scheme.Modules.pullbackId Y.S).app L

theorem rank_base_change [IsAlgClosed k] [IsAlgClosed K] (hπ : ProjectiveOver π)
    (hx : IsNormal X.S) (hr : RankOne π)
    (e : k →+* K) (i : Y.S ⟶ X.S) (j : Z.S ⟶ W.S)
    (hi : IsPullback i Y.toSpec X.toSpec (Spec.map (CommRingCat.ofHom e)))
    (hj : IsPullback j Z.toSpec W.toSpec (Spec.map (CommRingCat.ofHom e)))
    (he : i ≫ π = ρ ≫ j) (hp : ProjectiveOver ρ) : RankOne ρ :=
  rank_of_spread fibre_open hπ hx hr e i j hi hj he hp (descend_line e i hi)

end BCHM.Session3.Rank

namespace BCHM.Graphs
variable {k : Type u} [Field k] {X W : Variety k} [alg : IsAlgClosed k]

include alg in
-- @supports spread:main spread:4
-- @proof spread:extendRank | 8325 | research
/-- Extending algebraically closed constants preserves projective rank
one. This assertion uses normality but does not require rational
factoriality to survive arbitrary extension. -/
theorem extendRank (π : X.S ⟶ W.S) (hπ : ProjectiveOver π)
    (hx : IsNormal X.S) (hw : IsNormal W.S) (hr : RankOne π)
    (K : Type u) [Field K] [IsAlgClosed K] (e : k →+* K)
    (X' W' : Variety K) (i : X'.S ⟶ X.S) (j : W'.S ⟶ W.S) (ρ : X'.S ⟶ W'.S)
    (hi : IsPullback i X'.toSpec X.toSpec (Spec.map (CommRingCat.ofHom e)))
    (hj : IsPullback j W'.toSpec W.toSpec (Spec.map (CommRingCat.ofHom e)))
    (he : i ≫ π = ρ ≫ j) (hp : ProjectiveOver ρ) : RankOne ρ := by
  exact Session3.Rank.rank_base_change hπ hx hr e i j hi hj he hp

end BCHM.Graphs
end
