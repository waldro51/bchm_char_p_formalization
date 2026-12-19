module
public import BCHM.Session3.GStepsMarkedFibre
public import BCHM.Session3.FlipOpen
import BCHM.Session3.GStepsSupport
import BCHM.Session2.ResolutionStalk
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport

/-! Propagation of the vertical floors through a shrinking program.
The point divisor on the fixed base is used only through its support. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM
variable {k : Type u} [Field k] {W U X Y : Variety k}

namespace Session3.Open

theorem support_divisor (i : Y.S ⟶ X.S) [IsOpenImmersion i] (H : Divisor X) :
    support (divisor i H) = i ⁻¹' support H := by
  ext y
  constructor
  · intro h
    obtain ⟨Q,hQ,hy⟩ := Set.mem_iUnion₂.mp h
    refine Set.mem_iUnion₂.mpr ⟨prime i Q,Finsupp.mem_support_iff.mpr ?_,?_⟩
    · rw [← coeff i H Q]
      exact Finsupp.mem_support_iff.mp hQ
    · exact specializes_iff_mem_closure.mp
        ((specializes_iff_mem_closure.mpr hy).map i.continuous)
  · intro h
    obtain ⟨P,hP,hy⟩ := Set.mem_iUnion₂.mp (show i y ∈ support H from h)
    have hs : P.val ⤳ i y := specializes_iff_mem_closure.mpr hy
    obtain ⟨x,hx⟩ := hs.mem_open i.isOpenEmbedding.isOpen_range ⟨y,rfl⟩
    let Q : Prime Y := ⟨x,(coheight_eq_of_isOpenImmersion i).symm.trans
      (by rw [hx];exact P.property)⟩
    have he : prime i Q = P := Subtype.ext hx
    refine Set.mem_iUnion₂.mpr ⟨Q,Finsupp.mem_support_iff.mpr ?_,?_⟩
    · rw [coeff,he]
      exact Finsupp.mem_support_iff.mp hP
    · apply specializes_iff_mem_closure.mp
      exact i.isOpenEmbedding.isInducing.specializes_iff.mp (by rw [show i Q.val = _ from hx]; exact hs)

end Session3.Open

namespace Graphs.OpenSteps
open Session3
variable {f : W.S ⟶ U.S} (D : OpenSteps f) (z : U.S)

/-- No wall extracts a prime. Thus a prime over the point on the
next spread was already a unit component on the preceding spread. -/
theorem point_coefficients
    (h0 : ∀ P : Prime (D.S 0).stage.X, D.projection 0 P.val = z → (D.S 0).stage.B P = 1)
    (i : ℕ) (P : Prime (D.S i).stage.X) (hP : D.projection i P.val = z) :
    (D.S i).stage.B P = 1 := by
  induction i with
  | zero => exact h0 P hP
  | succ i ih =>
    obtain ⟨u,j,_,hu,hj,hπ,_,_,hb,_⟩ := D.shrink i
    let Q := Open.prime j P
    obtain ⟨e,h⟩ := prime_predecessor (D.w i)
    obtain ⟨ha,he⟩ := h Q
    rw [((Open.proper j).mp hb).2,← he]
    apply ih (e Q)
    rw [projection,← (D.w i).left,Category.assoc,Scheme.Hom.comp_apply,ha,
      ← Scheme.Hom.comp_apply,← Category.assoc,(D.w i).right]
    change ((D.R i).π ≫ (D.S i).j ≫ f) (j P.val) = _
    rw [← Scheme.Hom.comp_apply,← Category.assoc,hπ,Category.assoc,
      ← Category.assoc u,hu]
    exact hP

theorem marked_of_point_divisor
    (hc : IsClosed ({z} : Set U.S))
    (keep : ∀ i, f ⁻¹' {z} ⊆ Set.range (D.S i).j)
    (active : ∀ i, ∃ x : (D.S i).stage.X.S, D.projection i x = z ∧
      ¬IsoAt (D.w i).f.f ((D.w i).f.f x))
    (hn : ∀ i, IsNormal (D.S i).B.S)
    (hm : ∀ i, ∃ b : Modification (D.S i).stage.X (D.S i).B, b.f = (D.S i).stage.π)
    (H : Divisor W) (hH : Cartier H) (he : 0 ≤ H) (hs : support H = f ⁻¹' {z})
    (h0 : ∀ P : Prime (D.S 0).stage.X, D.projection 0 P.val = z → (D.S 0).stage.B P = 1) :
    D.Marked z := by
  refine ⟨hc,keep,active,fun i => ?_⟩
  have := (D.S i).openImage
  let A := Open.divisor (D.S i).j H
  have ha : Cartier A := Open.cartier _ hH
  have he' : 0 ≤ A := fun P => he (Open.prime _ P)
  obtain ⟨b,hb⟩ := hm i
  have hy := (D.S i).stage.pair.1.2.1.1
  obtain ⟨G,hG,_⟩ := pullbackExists (hn i) hy b A (Session1.realCartier ha)
  have hsup : support G = D.projection i ⁻¹' {z} := by
    rw [pull_support_eq (hn i) hy ⟨1,one_pos,by simpa using ha⟩ he' hG,hb]
    unfold A
    rw [Open.support_divisor,hs]
    rfl
  refine ⟨G,hsup,fun P hP => D.point_coefficients z h0 i P ?_⟩
  have hh := support_of_coeff (Finsupp.mem_support_iff.mp hP)
  rw [hsup] at hh
  exact hh

end Graphs.OpenSteps
end BCHM
end
