module

public import BCHM.Session1.SystemsMix
public import BCHM.Session1.SystemsOpenRows
public import BCHM.Session1.SystemsTransport
import BCHM.Session1.SystemsHorizontal
import BCHM.Session1.SystemsHorizontalMap
import BCHM.Session1.SystemsMarked
import BCHM.Session1.SystemsNear
import BCHM.Session1.SystemsPlace
import BCHM.Session3.FlipOpen
import BCHM.Session4.FibreDimensions
import Mathlib.Tactic.Positivity


/-! Specialization preserves every earlier combined row on the same model. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Bounded.Marked
variable {k : Type u} [Field k] [IsAlgClosed k] {X Z : Variety k}
    {f : X.S ⟶ Z.S} {K B : Divisor X} {p d m : ℕ} [CharP k p]
    {ls : ℕ → ℚ} {e : ℕ → ℕ → ℚ} {R : Fin m → Divisor X} {g : GapFunction}

set_option maxHeartbeats 1800000 in
theorem specializeRows (hp : p.Prime) (hr : max 5 (d+1) < p)
    (ht : Triangular ls e) (hpos : ∀ i, 0 < ls i) (hm : 0 < m)
    (hgap : Handles.{u} p (d+1) g) (h : MarkRows ls e f K B R)
    (hd : topologicalKrullDim X.S ≤ (↑(d+1 : ℕ)))
    (hlt : topologicalKrullDim Z.S < topologicalKrullDim X.S)
    (hk : KltPair K B) (ha : Ample f (-(K+B)))
    (hs : SingleVertical f (B+row (blend g e) ⟨m-1,by omega⟩ R)) :
    DivisorRows.{u} p d m ls (blend g e) := by
  obtain ⟨hf,hB,hR,hfr⟩ := h
  obtain ⟨V,U,Y,T,j,i,q,τ,a,b,D,S,J,G,hj,_,hi,hsq,he,hT,hq,hft,hτ,_,
    ⟨O,hO,h₁,h₂⟩,hD,hS,hgv,hgh,hl⟩ := hs
  have : IsOpenImmersion i := MorphismProperty.of_isPullback hsq.flip inferInstance
  have hu := normalOpen i hk.1.1
  have hy := hl.2.1.1
  have hdim : topologicalKrullDim Y.S = topologicalKrullDim X.S := by
    rw [← Meeting.modificationDim b,Meeting.modificationDim a,openDim i]
  have hd' := hdim.le.trans hd
  have hlt' : topologicalKrullDim V.S < topologicalKrullDim Y.S := by
    rw [openDim j,hdim];exact hlt
  obtain ⟨hS',hn⟩ := verticalPoint hτ hD
  have ho : genericPoint V.S ∈ O := by
    change genericPoint V.S ∈ (O : Set V.S)
    rw [hO]
    intro hmem
    have hh := (specializes_iff_mem_closure.mpr hmem).antisymm (genericPoint_specializes D.val)
    exact hn (hS'.trans hh.eq)
  obtain ⟨H,hH⟩ := HorizontalMap.fromSquare hsq he ho h₁ h₂
  let F := S.divisor + H.strict B
  let A := H.strict ∘ R
  let t : Fin m := ⟨m-1,by omega⟩
  have hG : G = H.strict (B+row (blend g e) t R) := by
    ext Q
    by_cases hQ : Horizontal τ Q
    · obtain ⟨E,hp,hq⟩ := hH ⟨Q,hQ⟩
      rw [H.active _ Q hQ]
      exact hgh E _ Q hQ hp hq
    rw [hgv Q hQ,H.inactive _ Q hQ]
  have hposF : 0 ≤ F := by
    apply add_nonneg _ (H.nonneg hk.2.1)
    intro Q
    simp [Prime.divisor,Finsupp.single_apply]
    split <;> simp
  have hposA (r) : 0 ≤ A r := H.nonneg (hR r).1
  have hl' : LC J (F + row (blend g e) t A) := by
    rw [hG,H.row_strict,← add_assoc] at hl
    exact hl
  have ht' := triangularBlend hgap.1 ht
  have hu' := blendLC hgap.1 (fun r => (hR r).2.2.2)
  have hc (r : Fin m) : Coefficients (F + row (blend g e) r A)
      (rowFamily r.val (blend g e r.val)) := by
    unfold F A
    rw [add_assoc,← H.row_strict,rowFamily_eq]
    apply H.boundaryCoeffs hn (Or.inl rfl)
    exact rowCoefs ht' (kltSubLC hk) hB (fun r => ⟨(hR r).1,(hR r).2.1,
      (hR r).2.2.1,hu' r⟩) hfr r.isLt (Fin.last r.val)
  have hj' := hl.2.1.2.1
  have hrow (r : Fin m) := recoverRows hgap ht hd' hq (bareWitness hft hq hj') hposF hposA
    hc hl' r (show r.val ≤ m-1 by omega)
  have hlF := Computing.lowerLC hl' hq hposF (le_add_of_nonneg_right (rowNonneg ht' hposA t))
  refine shrinkRows hp hr hd' ht' hpos hm hτ hlt' hq hlF ?_ (R := A)
    (fun r => ⟨hposA r,H.rational (rationalOfQCartier (hR r).2.1),?_,hrow r⟩)
    (H.fractions hn hk.1.2.1 hj' hfr) hD ?_ ?_
  · intro Q
    obtain ⟨v,hv⟩ := H.rational hB Q
    by_cases hh : S = Q
    · exact ⟨1+v,by simp [F,Prime.divisor,hh,hv]⟩
    exact ⟨v,by simp [F,Prime.divisor,hh,hv]⟩
  · exact nearMark H hH hu hy hT hτ hi hD hS hk.1.2.1 hj' hB
      (rationalOfQCartier (hR r).2.1) (hR r).2.2.1
  · simp [F,Prime.divisor,H.inactive _ S hn]
  let r : Fin m := ⟨0,hm⟩
  obtain ⟨P,hP,hpos'⟩ := horizontalOfAmple hk.1.1 hf hlt (hR r).1 ha
    (Rat.cast_pos.mpr (hpos _)) (hR r).2.2.1
  obtain ⟨Q,rfl⟩ := H.covers P hP
  exact ⟨r,Q.val,Q.property,by unfold A; rw [Function.comp_apply,H.active _ _ Q.property];exact hpos'⟩

end BCHM.Bounded.Marked
end
