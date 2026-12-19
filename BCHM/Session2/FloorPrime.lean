module
public import BCHM.Session2.FloorLost
public import BCHM.Session2.PrimeHeight
import BCHM.Session2.Lower
import BCHM.Session2.AdjunctionPerturb
import BCHM.Session2.TraceParameters
import BCHM.Session2.ResolutionStalk
import BCHM.Session2.ChartOpen
import BCHM.Session2.AdjunctionSmall
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.Tactic.Linarith

/-! The retained centre on each side. Over the generic point
of the old cut, the Stein factor has height one. Thus the graph
projections preserve every prime over this point. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.FloorInput
variable {k : Type u} [Field k] {X W Y : Variety k} {D : TwoFloors X W}
  {L M : Prime X} {C : Crossing D} {p : ℕ} {i j : ℤ} {f : X.F}

theorem smallInjective (D : TwoFloors X W) (x y : X.S)
    (hx : Order.coheight (D.f.f x) ≤ 2) (hy : D.f.f x = D.f.f y) : x = y := by
  obtain ⟨V,hV,hi⟩ := Adjunction.isoSmall D.f D.contr.2.1 D.small _ (.inl hx)
  have h : D.f.f y ∈ V := hy ▸ hV
  suffices (⟨x,hV⟩ : D.f.f ⁻¹ᵁ V) = ⟨y,h⟩ from congrArg Subtype.val this
  apply (D.f.f ∣_ V).homeomorph.injective
  exact Subtype.ext ((morphismRestrict_base_coe D.f.f V ⟨x,hV⟩).trans
    (hy.trans (morphismRestrict_base_coe D.f.f V ⟨y,h⟩).symm))

namespace Base
variable (B : Base C L)

theorem image : Set.range B.N.ν = L.locus := by
  rw [PrimeNormalization.ν,Scheme.Hom.comp_base,TopCat.coe_comp,Set.range_comp,
    Set.range_eq_univ.mpr (Resolution.surjective B.N.n),Set.image_univ]
  exact B.N.image

theorem overCut (y : B.U.S) (hc : Retained C) (hy : B.v y = D.f.f C.x) :
    Order.coheight y = 1 := by
  apply primeUnder B.v B.finite _ y (by rw [hy];exact hc)
  have h : B.v (B.g.f (genericPoint B.N.T.S)) = D.f.f (B.N.ν (genericPoint B.N.T.S)) :=
    congrArg (fun m : B.N.T.S ⟶ W.S => m (genericPoint B.N.T.S)) B.comm.symm
  rw [Refinement.generic,B.N.data.2.1] at h
  rw [h]; exact D.small L

theorem branch [IsAlgClosed k] [CharP k p] (hp : p.Prime) (hd : InRange p X)
    (M : Prime X) (h : Dlt D.K (L.divisor+(M.divisor+D.B))) (hm : M ≠ L) :
    Function.Injective B.N.ν := by
  have hz : (M.divisor+D.B) L = 0 := by simp [Prime.divisor,hm,B.zeroFloor]
  have hun := (unitNormalization hp hd _ _ h hz (D.factorial _ (primeIntegral L)) B.N).1
  have hi := B.N.closed
  have hin : Function.Injective B.N.n.f ∧
      ∀ x, (B.N.n.f.residueFieldMap x).hom.IsPurelyInseparable :=
    ((tfae_universallyInjective B.N.n.f).out 1 3).mp hun
  exact B.N.i.isClosedEmbedding.injective.comp hin.1

theorem oldPoint (hc : Retained C) (hcut : L.locus ∩ M.locus = closure {C.x}) :
    ∃ Q : Prime B.N.T, B.N.ν Q.val = C.x := by
  have h : C.x ∈ L.locus ∩ M.locus := hcut.symm ▸ subset_closure (Set.mem_singleton _)
  rw [← B.image] at h
  obtain ⟨y,hy⟩ := h.1
  have he : B.v (B.g.f y) = D.f.f C.x := by
    change (B.g.f ≫ B.v) y = _
    rw [← B.comm,Scheme.Hom.comp_apply,hy]
  exact ⟨⟨y,Resolution.coheight_one B.g B.normal y (B.overCut _ hc he)⟩,hy⟩

end Base
end BCHM.Comparison.FloorInput
end
