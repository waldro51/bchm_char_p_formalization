module

public import BCHM.Session4.InductionBound
public import BCHM.BasePointFreeStages
import BCHM.Session4.StageLineRestriction
import BCHM.Session4.QuotientTwist
import BCHM.Session4.QuotientFrame
import BCHM.Session4.FaceStein
import Mathlib.Tactic.Abel

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
variable {k : Type u} [Field k] {X Y U : Variety k} {π : X.S ⟶ U.S}
    {D : Divisor X}

set_option backward.isDefEq.respectTransparency false in
theorem baseTwistFactor (g : X.S ⟶ Y.S) (q : Y.S ⟶ U.S)
    (h : BaseTwist (g ≫ q) D) : BaseTwist g D := by
  obtain ⟨hC,I,V,t,hcov,hfr,u,hco,htr⟩ := h
  let W (i : I) := q ⁻¹ᵁ V i
  refine ⟨hC,I,W,t,?_,fun i => hfr i,
    fun i j => Units.map (q.app (V i ⊓ V j)).hom.toMonoidHom (u i j),?_,?_⟩
  · refine top_unique fun y _ => ?_
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (show q y ∈ iSup V from hcov.symm ▸ Opens.mem_top _)
    exact Opens.mem_iSup.mpr ⟨i,hi⟩
  · intro i j y hy r hr
    have he := congrArg (q.stalkMap y) (hco i j (q y) hy r hr)
    rw [map_mul,Scheme.Hom.germ_stalkMap_apply,Scheme.Hom.germ_stalkMap_apply,
      Scheme.Hom.germ_stalkMap_apply] at he
    exact he
  · intro i j hn
    have : Nonempty ((g ≫ q) ⁻¹ᵁ (V i ⊓ V j)) := hn
    have h := htr i j
    rw [Scheme.Hom.comp_app,CommRingCat.comp_apply] at h
    exact h

set_option backward.isDefEq.respectTransparency false in
theorem baseTwistOfRestrictsCartier {P : Divisor Y} {f : X.S ⟶ Y.S}
    (hy : IsNormal Y.S) (hr : RestrictsCartier f P D) : BaseTwist f D := by
  obtain ⟨A,hA⟩ := lineOfCartier hy hr.1
  obtain ⟨b,hb,hu⟩ := hA.restrict hy hr
  exact ⟨hr.2.1,A.I,A.V,b,A.cover,hb,A.u,A.cocycle,hu⟩

theorem qlinRelFactor (g : X.S ⟶ Y.S) (q : Y.S ⟶ U.S) {J : Divisor X}
    (h : QRel (g ≫ q) D J) : QRel g D J := by
  obtain ⟨m,T,hm,ht,hL⟩ := h
  exact ⟨m,T,hm,baseTwistFactor g q ht,hL⟩

theorem steinAdjointRelation (g : X.S ⟶ Y.S) (q : Y.S ⟶ U.S) (hy : IsNormal Y.S)
    {M C : Divisor X} {P : Divisor Y}
    (h : QRel (g ≫ q) D (M-C)) (hM : QPull g M P) : QRel g D (-C) := by
  have hrel := qlinRelFactor g q h
  obtain ⟨n,hn,hr⟩ := hM.exact
  have ht : M ∈ Bounded.rationalTwists g := ⟨n,hn,baseTwistOfRestrictsCartier hy hr⟩
  apply hrel.compose
  rw [qRelIffTwist,sub_neg_eq_add,sub_add_cancel]
  exact ht

/-- Reduce the face connectedness claim to the split-contraction statement
over the Stein base, using the effective remainder as the negative adjoint. -/
theorem faceConnectedFromSplitExclusion [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p]
    (splitExclusion : ∀ {T V : Variety k} {f : T.S ⟶ V.S} {A B C : Divisor T},
      InScope p T → Contraction f → Dlt A B → RationalDiv B →
      QCartier (Floor B) → HasAmplePart f B → 0 ≤ C → QCartier C →
      support C = FloorLocus B → QRel f (A+B) (-C) → ConnectedOver f (FloorLocus B))
    {K Δ M C : Divisor X} (hd : InScope p X) (h : FaceConditions π K Δ M C)
    (ha : HasAmplePart π Δ) (g : X.S ⟶ Y.S) (hs : Stein π M g) :
    ConnectedOver g (FloorLocus Δ) := by
  obtain ⟨hπ,hpair,hB,hF,_,_,hC,hC0,hS,hRel,_⟩ := h
  obtain ⟨hg,q,P,hq,hcomp,_,_,hM⟩ := hs
  have hR := steinAdjointRelation g q hg.2.1 (hcomp.symm ▸ hRel) hM
  obtain ⟨A,hA,hA',hA0,hAΔ⟩ := ha
  exact splitExclusion hd hg hpair hB hF
    ⟨A,hA,Face.ampleFactor hpair.1.2.1.1 hπ hg.1 hcomp hA',hA0,hAΔ⟩
    hC0 hC hS hR

end BCHM.BPF
end
