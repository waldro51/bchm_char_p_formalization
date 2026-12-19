module

public import BCHM.Session4.InductionBound
public import BCHM.Session4.FaceTwist
public import BCHM.Session4.SeparateEtale
import BCHM.Session3.ValPrime

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4.EtaleChange
open BCHM.BPF BCHM.NV.ScalarExtension
variable {k : Type u} [Field k] [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p]
  {X Y U V : Variety k} {π : X.S ⟶ U.S} {K Δ C D : Divisor X}

/-- Keep the relative equation with the effective remainder, the ample
part of the boundary and the split floor on one affine étale chart. -/
theorem faceSplit (hp : p.Prime) (hd : InScope p X) (hc : Contraction π)
    (h : Dlt K Δ) (hq : RationalDiv Δ) (hf : QCartier (Floor Δ))
    (ha : HasAmplePart π Δ) (he : 0 ≤ C) (hr : QCartier C) (hs : support C = FloorLocus Δ)
    (hl : QRel π (K+Δ) (-C)) (hn : ¬ ConnectedOver π (FloorLocus Δ)) :
    ∃ (Y V : Variety k) (v : Y.S ⟶ V.S) (L G D : Divisor Y) (A B : Set Y.S),
      InScope p Y ∧ topologicalKrullDim Y.S = topologicalKrullDim X.S ∧
      Contraction v ∧ IsAffine V.S ∧ Dlt L G ∧ RationalDiv G ∧
      QCartier (Floor G) ∧ HasAmplePart v G ∧ 0 ≤ D ∧ QCartier D ∧
      support D = FloorLocus G ∧ QRel v (L+G) (-D) ∧ SplitSupport v A B ∧
      A ∪ B = FloorLocus G := by
  have hx := h.1.2.1.1
  obtain ⟨V,f,Y,g,v,A,B,hu,het,heq,hy,hsq,hv,hu',hsplit⟩ :=
    separateEtale hx hc _ (hs ▸ isClosedDivisorSupport C) hn
  have := U.quasiProjective.isSeparated
  have : IsAffineHom (f ≫ U.toSpec) := by rw [heq]; infer_instance
  have : IsAffineHom f := IsAffineHom.of_comp f U.toSpec
  have : IsAffineHom g := MorphismProperty.of_isPullback hsq.flip inferInstance
  have : Etale g := MorphismProperty.of_isPullback hsq.flip het
  have hg : g ≫ X.toSpec = Y.toSpec := by
    rw [← hc.1.2,← Category.assoc,hsq.w,Category.assoc,heq,hv.1.2]
  obtain ⟨τ,hτ,T,hT,hte⟩ := pullDivisors g hx hy
  have hfloor := floorLocusPull g T hT Δ
  have hq' {J : Divisor X} (hJ : QCartier J) : QCartier (T J) := by
    obtain ⟨m,hm,hm'⟩ := hJ
    exact ⟨m,hm,by rw [← map_nsmul]; exact cartier (hte _) hm'⟩
  have mono : Monotone T := by
    intro J L hJL P
    let Q : Prime X := ⟨g P.val,(coheight g P.val).symm.trans P.property⟩
    rw [hT.prime J P Q rfl,hT.prime L P Q rfl]
    exact hJL Q
  refine ⟨Y,V,v,T K,T Δ,T C,A,B,⟨hd.1,by rw [dimension g hg]; exact hd.2⟩,dimension g hg,hv,hu,
    dltPull hp g hg hy hτ T hT hte h,rationalPull g T hT hq,qCartierFloorPull g T hT hte Δ hf,
    ?_,by simpa only [map_zero] using mono he,hq' hr,?_,?_,hsplit,hu'.symm.trans hfloor.symm⟩
  · obtain ⟨J,hJ,hamp,hpos,hb⟩ := ha
    refine ⟨T J,hq' hJ,amplePull g hsq.w hx hy hτ T hT hte hamp,
      by simpa only [map_zero] using mono hpos,?_⟩
    rw [floorPull g T hT,← map_sub]
    exact mono hb
  · rw [supportPull g T hT,hs,hfloor]
  · simpa only [map_add,map_neg] using relPull g hτ T hte hsq.w hl

end BCHM.Session4.EtaleChange
end
