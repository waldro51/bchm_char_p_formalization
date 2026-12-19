module

public import BCHM.Session1.AmpleTwist
public import BCHM.Session3.FlipPositivity
import BCHM.Session4.StagePoint
import StacksFrontier.AlgebraicGeometry.RelativeAmpleAffineBase.Basic

import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open Stacks.Chow
open scoped Classical
universe u
namespace BCHM.BPF
open Session3.Open Session1
variable {k : Type u} [Field k] {X Y U V : Variety k}
variable {π : X.S ⟶ U.S} {g : Y.S ⟶ V.S}

private theorem affineIntersection [IsAffine V.S] (g : Y.S ⟶ V.S)
    {A : Y.S.Opens} (hA : IsAffineOpen A) (B : V.S.affineOpens) :
    IsAffineOpen (A ⊓ g ⁻¹ᵁ B.1) := by
  let T := g ⁻¹ᵁ B.1
  let j := T.ι
  have : IsAffineHom j := Stacks.RelativeAmpleAffineBase.isAffineHom_preimage_ι g B.1 B.2
  have hU : IsAffineOpen (j ⁻¹ᵁ A) := hA.preimage j
  have he : j ''ᵁ (j ⁻¹ᵁ A) = A ⊓ T := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨hw,w.property⟩
    · rintro ⟨hz,ht⟩
      exact ⟨⟨z,ht⟩,hz,rfl⟩
  exact he ▸ hU.image_of_isOpenImmersion j

private theorem ampleCartierOnOpenAffine (hx : IsNormal X.S) (hU : IsIso U.toSpec)
    [IsAffine V.S] (i : Y.S ⟶ X.S) [IsOpenImmersion i] {D : Divisor X}
    (ha : AmpleCartier π D) : AmpleCartier g (divisor i D) := by
  have := dominant i
  refine ⟨cartier i ha.1,fun V x hxV => ?_⟩
  obtain ⟨a,ha',hs⟩ := BB.affinePower hU ha
  have hzero : Cartier (0 : Divisor X) := (restrict_zero (𝟙 X.S)).1
  have hxi : i x ∈ i.opensRange := ⟨x,rfl⟩
  obtain ⟨O,hxO,hOi,hO⟩ := Session1.eventual_chart hx hzero hs (i x) hxi
  obtain ⟨b,hb,t,hchart⟩ := ((eventually_gt_atTop (0 : ℕ)).and hO).exists
  have hc : BB.Chart ((b*a) • D) t O := by
    simpa only [zero_add,mul_smul] using hchart
  obtain ⟨ht,hsec,hOa,hgen⟩ := hc
  refine ⟨b*a,dominantFunctionFieldMap i t,(i ⁻¹ᵁ O) ⊓ g ⁻¹ᵁ V.1,Nat.mul_pos hb ha',
    ?_,⟨hxO,hxV⟩,affineIntersection g (hOa.preimage_of_isOpenImmersion i hOi) V,?_⟩
  · right
    intro P _
    have hP := hsec.resolve_left ht (prime i P) trivial
    rw [ord,ord_dominantFunctionFieldMap_of_isOpenImmersion,coeff]
    have he : (prime i P).val = i P.val := rfl
    simpa only [ord,he,Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_one,one_mul] using hP
  · intro y
    change i y ∈ O ∧ g y ∈ V.1 ↔ g y ∈ V.1 ∧ _
    rw [generates i y,hgen]
    simpa only [GeneratesAt,Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_one,one_mul] using
      (and_comm : (GeneratesAt D (b*a) t (i y) ∧ g y ∈ V.1) ↔
        (g y ∈ V.1 ∧ GeneratesAt D (b*a) t (i y)))

/-- Refine an ample nonvanishing chart to lie inside the open immersion,
then intersect the refined affine chart with the inverse image of an affine
open in the new affine base. -/
theorem ampleOnOpenAffine (hx : IsNormal X.S) (hU : IsIso U.toSpec)
    [IsAffine V.S] (i : Y.S ⟶ X.S) [IsOpenImmersion i] {D : Divisor X}
    (ha : Ample π D) : Ample g (divisor i D) := by
  obtain ⟨n,c,A,hc,rfl⟩ := ha
  refine ⟨n,c,fun j => divisor i (A j),fun j =>
    ⟨(hc j).1,ampleCartierOnOpenAffine hx hU i (hc j).2⟩,?_⟩
  ext Q
  simp only [coeff,Finset.sum_apply',Finsupp.smul_apply]

end BCHM.BPF
end
