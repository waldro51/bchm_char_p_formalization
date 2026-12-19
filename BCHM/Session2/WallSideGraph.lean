module

public import BCHM.Session2.WallRecordGraph
import BCHM.Session2.ResolutionPencilTransport
import BCHM.Session2.ResolutionPencilField
import BCHM.Session2.ResolutionStalk
import BCHM.Session2.AdjunctionBaseChange
import BCHM.Session2.Sections

/-! The marked graph at either endpoint of the ordered fan. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart
variable {k : Type u} [Field k] {X W Y Z : Variety k} {D : TwoFloors X W} {C : Crossing D}
  {m : ℕ} {F : Fan m} {i : Fin m} {R U : FanModel F W} {p : Modification R.Y X}
  {L : Prime X}

theorem sideGraph (a : InitialMap C R p) (tr : Tracks R U) (hy : IsNormal U.Y.S)
    {j : Fin (m+1)} (hj : p.f (R.E j).val = L.val)
    (μ : Normalization (U.E j) Z) (S : Side C L) :
    ∃ (σ : S.U.F ≃+* Z.F) (B : Variety k) (c : Modification B S.T) (d : Modification B Z),
      (∀ f s, RestrictsFunction S.ν.ι f s → RestrictsFunction μ.ι (image U D f) (σ s)) ∧
      IsNormal B.S ∧ c.f ≫ S.π = d.f ≫ μ.ι ≫ U.f.f ∧
      ∀ t, c.pull (S.field t) = d.pull (σ t) := by
  have hx := D.dlt.1.2.1.1
  have ho (t : X.F) : ord L t = ord (U.E j) (image U D t) := by
    have hc : Order.coheight (p.f (R.E j).val) = 1 := by rw [hj,L.property]
    rw [(tr.basis j).orderImage a,ord,ord,Resolution.ord_pull p hx _ hc,hj]
  obtain ⟨σ,hσ⟩ := PencilGraph.residues hx hy S.ν μ ho
  have hU : U.f.f (U.E j).val = D.f.f L.val := by
    rw [← (tr.basis j).center,← a.comm,Scheme.Hom.comp_apply,hj]
  have hπ : S.π (genericPoint S.T.S) = U.f.f (U.E j).val := by
    have he := congrArg (fun f : S.V.S ⟶ W.S => f (genericPoint S.V.S)) S.comm
    simp only [Scheme.Hom.comp_apply,Adjunction.mapGeneric,S.ν.generic] at he
    exact he.symm.trans hU.symm
  let e := σ.symm.trans S.field
  have he (t : W.F) (b : Z.F) (ht : RestrictsFunction (μ.ι ≫ U.f.f) t b) :
      RestrictsFunction S.π t (e b) := by
    have hr : Reg ((S.ν.ι ≫ D.f.f) (genericPoint S.U.S)) t := by
      rw [Scheme.Hom.comp_apply,S.ν.generic,← hU,← μ.generic,← Scheme.Hom.comp_apply]
      obtain ⟨a,ha,_⟩ := ht
      exact ⟨a,ha⟩
    obtain ⟨w,hw⟩ := hr
    have hw' : RestrictsFunction (S.ν.ι ≫ D.f.f) t
        ((S.ν.ι ≫ D.f.f).stalkMap (genericPoint S.U.S) w) := ⟨w,hw,rfl⟩
    obtain ⟨r,hr,hr'⟩ := PencilReturn.through hw'
    rw [restrictUnique hr (PencilReturn.pullRes D.f t)] at hr'
    have hσ' := hσ _ _ hr'
    rw [image,RingEquiv.trans_apply,RingEquiv.symm_apply_apply] at hσ'
    obtain ⟨s,hs,hb⟩ := PencilReturn.through ht
    rw [restrictUnique hs (PencilReturn.pullRes U.f t)] at hb
    have hv := PencilReturn.along (Adjunction.mapGeneric S.r) hw' (PencilReturn.pullRes S.r _)
    rw [S.comm] at hv
    obtain ⟨u,hu,hu'⟩ := PencilReturn.through hv
    have hu'' := restrictUnique hu' (PencilReturn.pullRes S.s u)
    rw [restrictUnique hb hσ',show ∀ z, e (σ z) = S.field z from fun z => by simp [e],
      Side.field,RingEquiv.trans_apply,hu'',RingEquiv.symm_apply_apply]
    exact hu
  obtain ⟨B,c,d,hB,hs,hcd⟩ := markedGraph μ _ S.projective e hπ he
  refine ⟨σ,B,c,d,hσ,hB,hs,fun t => ?_⟩
  simpa [e] using hcd (σ t)

theorem firstGraph (a : InitialMap C R p) (tr : Tracks R U) (hy : IsNormal U.Y.S)
    (hi : i.val = 0) (μ : Normalization (U.E i.castSucc) Z) (S : Side C D.S) :
    ∃ (σ : S.U.F ≃+* Z.F) (B : Variety k) (c : Modification B S.T) (d : Modification B Z),
      (∀ f s, RestrictsFunction S.ν.ι f s → RestrictsFunction μ.ι (image U D f) (σ s)) ∧
      IsNormal B.S ∧ c.f ≫ S.π = d.f ≫ μ.ι ≫ U.f.f ∧
      ∀ t, c.pull (S.field t) = d.pull (σ t) :=
  sideGraph a tr hy (by rw [show i.castSucc = 0 from Fin.ext hi,a.zero]) μ S

end BCHM.Comparison.WallChart
end
