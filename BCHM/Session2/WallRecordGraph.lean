module

public import BCHM.Session2.WallRecords
public import BCHM.Session2.WallScale
import BCHM.Session2.ResolutionPencilDiagram
import BCHM.Session2.ResolutionPencilField
import BCHM.Session2.ResolutionGraph
import BCHM.Session2.PencilBase
import BCHM.Session2.CutPoint
import BCHM.Session2.Sections
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! The marked normalization of a labelled prime and its comparison
variety have a common normal graph over the original affine base. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart
open Cuts
variable {k : Type u} [Field k] {X W Y Z V : Variety k} {D : TwoFloors X W} {C : Crossing D}
  {m : ℕ} {F : Fan m} {i : Fin m} {R U : FanModel F W} {p : Modification R.Y X}
  {G : Cut C} {T : Joint C R p i} {ν : Normalization (R.E i.castSucc) Y}

theorem markedGraph {E : Prime U.Y} (μ : Normalization E Z)
    (π : V.S ⟶ W.S) (hπ : ProjectiveOver π) (e : Z.F ≃+* V.F)
    (h : π (genericPoint V.S) = U.f.f E.val)
    (he : ∀ (t : W.F) (b : Z.F), RestrictsFunction (μ.ι ≫ U.f.f) t b →
      RestrictsFunction π t (e b)) :
    ∃ (Y : Variety k) (c : Modification Y V) (d : Modification Y Z),
      IsNormal Y.S ∧ c.f ≫ π = d.f ≫ μ.ι ≫ U.f.f ∧ ∀ t, c.pull (e t) = d.pull t := by
  have := μ.finite
  have hq : ProjectiveOver (μ.ι ≫ U.f.f) :=
    ⟨IsProjectiveMorphism.comp (Resolution.finiteProjective (X := U.Y) μ.ι)
      U.f.projective.1,by rw [Category.assoc,U.f.projective.2,μ.overK]⟩
  exact PencilGraph.common π _ hπ hq e (PencilGraph.spec π _ e
    (by rw [Scheme.Hom.comp_apply,μ.generic,h]) he)

theorem Joint.Coordinates.graph (L : Coordinates G T ν) (hc : Retained C) (hg : G.Valid)
    (tr : Tracks R U) (hy : IsNormal U.Y.S) (μ : Normalization (U.E i.castSucc) Z) :
    ∃ (σ : Y.F ≃+* Z.F) (B : Variety k) (c : Modification B L.U.T) (d : Modification B Z),
      (∀ f s, RestrictsFunction ν.ι (p.pull f) s → RestrictsFunction μ.ι (image U D f) (σ s)) ∧
      IsNormal B.S ∧ c.f ≫ L.U.π ≫ G.π = d.f ≫ μ.ι ≫ U.f.f ∧
      ∀ t, c.pull (L.e t) = d.pull (σ t) := by
  obtain ⟨σ,hσ⟩ := jump T.start tr hy i.castSucc ν μ
  have hj : p.f (R.E i.castSucc).val = C.x :=
    T.start.interior _ (fun h => (Nat.ne_of_gt T.interior) (congrArg Fin.val h))
      (Fin.castSucc_lt_last _).ne
  have ho : U.f.f (U.E i.castSucc).val = D.f.f C.x := by
    rw [← (tr.basis _).center,← T.start.comm,Scheme.Hom.comp_apply,hj]
  have hπ : ProjectiveOver (L.U.π ≫ G.π) :=
    ⟨IsProjectiveMorphism.comp L.U.projective.1 G.projective.1,
      by rw [Category.assoc,G.projective.2,L.U.projective.2]⟩
  have h : (L.U.π ≫ G.π) (genericPoint L.U.T.S) = U.f.f (U.E i.castSucc).val := by
    rw [Scheme.Hom.comp_apply,L.U.dominant,hg.1,ho]
  let e := σ.symm.trans L.e
  have he (t : W.F) (b : Z.F) (ht : RestrictsFunction (μ.ι ≫ U.f.f) t b) :
      RestrictsFunction (L.U.π ≫ G.π) t (e b) := by
    obtain ⟨s,hs,hb⟩ := PencilReturn.through ht
    rw [restrictUnique hs (PencilReturn.pullRes U.f t)] at hb
    have hr : Reg (D.f.f C.x) t := by
      rw [← ho,← μ.generic,← Scheme.Hom.comp_apply]
      obtain ⟨a,ha,_⟩ := ht
      exact ⟨a,ha⟩
    obtain ⟨a,rfl⟩ := hr
    have hh := hσ _ _ (L.res (PencilExpansion.residueBase hc hg a))
    rw [image,RingEquiv.trans_apply,RingEquiv.symm_apply_apply] at hh
    rw [restrictUnique hb hh,show ∀ z, e (σ z) = L.e z from fun z => by simp [e],
      L.coeff]
    exact PencilReturn.along L.U.dominant (restrict_at_generic G.π hg.1 a) (L.U.pull _)
  obtain ⟨B,c,d,hB,hs,hcd⟩ := markedGraph μ _ hπ e h he
  refine ⟨σ,B,c,d,hσ,hB,hs,fun t => ?_⟩
  simpa [e] using hcd (σ t)

end BCHM.Comparison.WallChart
end
