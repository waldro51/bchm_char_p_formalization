module
public import BCHM.Session3.GMainProjection
public import BCHM.Session3.GMainHorizontal
import BCHM.Session3.ValPairing
import BCHM.Session3.GStepsDetection
import BCHM.Session3.GMainCartier
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Duality over the generic point. The p-basis in a finite projection
combines coordinates on the base with affine coordinates of the fibre.
The intertwining linear functional works for inseparable extensions. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Graphs.Canonical
open Comparison.Frobenius BCHM.Foundations BCHM.Foundations.Projection
open KaehlerDifferential
attribute [local instance] Variety.scalars
variable {k F E : Type u} [Field k] [Field F] [Field E]
    {n r p : ℕ} [Fact p.Prime] [CharP k p] {X U : Variety k}

private theorem basis_exists [PerfectField k] (U : Variety k)
    (hr : topologicalKrullDim U.S = r) [CharP U.F p] :
    ∃ b : Fin r → U.F, PBasis k b p := by
  obtain ⟨b,hb⟩ := exists_nonzero_wedge (fun x : U.F => x)
    (KaehlerDifferential.span_range_derivation k U.F) (U.topLine r hr)
  obtain ⟨hf,hf'⟩ := U.differentialDimension
  have hdim : Fintype.card (Fin r) = Module.finrank U.F Ω[U.F⁄k] := by
    rw [Fintype.card_fin]
    exact_mod_cast hr.symm.trans hf'
  have hi : LinearIndependent U.F (fun i => D k U.F (b i)) := by
    by_contra h
    exact hb ((exteriorPower.ιMulti U.F r).map_linearDependent _ h)
  exact ⟨b,(pBasis_iff_basis_differentials (k := k) b p).mpr
    ⟨hi,(hi.span_eq_top_of_card_eq_finrank' hdim).ge⟩⟩

private theorem pairing_of_basis [PerfectField k] [Algebra k F] [Algebra F E]
    [Module.Finite F E] [CharP F p] [CharP E p] {x : Fin n → F} (hx : PBasis k x p)
    (j : Fin p) (hj : j.val+1=p) (A : F →+ F) (T : E →+ E)
    (ha : ∀ c, A (BCHM.Comparison.Frobenius.evaluate x p c) = c (fun _ => j)) (ht : TraceBasis n j T) :
    ∃ ψ : E →ₗ[F] F, ψ ≠ 0 ∧ ∀ z, ψ (T z) = A (ψ z) := by
  letI : Algebra k E := ((algebraMap F E).comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨y,hy,a,hne,hcoef⟩ := ht
  have hb := basis_of_coordinates k hy
  obtain ⟨B,hB,_⟩ := operator hb j
  have hT (z : E) : a*T z = B (a*z) := by
    obtain ⟨c,hc⟩ := hy.2 (a*z)
    rw [hcoef z c hc.symm,← hc,hB]
  obtain ⟨φ,hφ,he⟩ := finite_pairing hx hb j hj A B ha hB
  let ψ := φ.comp (LinearMap.mul F E a)
  refine ⟨ψ,?_,fun z => ?_⟩
  · intro hz
    apply hφ
    apply LinearMap.ext
    intro z
    have h := DFunLike.congr_fun hz (a⁻¹*z)
    change φ (a*(a⁻¹*z)) = 0 at h
    rwa [mul_inv_cancel_left₀ hne] at h
  · change φ (a*T z) = A (φ (a*z))
    rw [hT,he]

set_option maxHeartbeats 3000000 in
theorem localized [IsAlgClosed k] (hp : p.Prime) (hn : IsNormal X.S)
    (π : X.S ⟶ U.S) (hπ : ProjectiveOver π) (hdom : DenseRange π)
    (Z : Variety U.F) (i : Z.S ⟶ X.S)
    (hcart : IsPullback i Z.toSpec π (U.S.fromSpecStalk (genericPoint U.S)))
    (s : ℕ) (hd : topologicalKrullDim Z.S = (s+1 : ℕ))
    (K : Divisor X) (hk : IsCanonical K) :
    IsNormal Z.S ∧ ∃ L : Divisor Z, DualityTest (s+1) L ∧
      ∀ (P : Prime Z) (Q : Prime X), i P.val = Q.val → L P = K Q := by
  have : CharP U.F p := CharP.of_ringHom_of_ne_zero (algebraMap k U.F) _ hp.ne_zero
  have : CharP Z.F p := CharP.of_ringHom_of_ne_zero (algebraMap U.F Z.F) _ hp.ne_zero
  obtain ⟨hz,G,⟨hi,he⟩,_⟩ := horizontal_canonical hn π Z i hcart K hk
  obtain ⟨hZ,hi',hd'⟩ := generic_properties hπ hdom i hcart
  obtain ⟨hf,_⟩ := U.genericDimension
  obtain ⟨_,hu⟩ := U.differentialDimension
  let r := Module.finrank U.F Ω[U.F⁄k]
  have hx : topologicalKrullDim X.S = ↑(r+(s+1)) := by
    rw [hd',hu,hd,add_comm,← Nat.cast_add]
  let j : Fin p := ⟨p-1,by have := hp.pos;omega⟩
  have hj : j.val + 1 = p := Nat.sub_add_cancel hp.pos
  obtain ⟨b,hb⟩ := basis_exists (p := p) U hu
  obtain ⟨T,hT,hTrace⟩ := horizontal_trace hn i hcart hk hx he j hj
  obtain ⟨M,_,W,t,ht⟩ := projective_parameters hz hZ (s+1) hd
  have ht' : ∀ i, t i ≠ 0 := fun i => (ht i).1
  let F := LaurentField U.F t
  have : Module.Finite F Z.F := projection_finite ht hz hZ
  have : CharP F p := CharP.of_ringHom_of_ne_zero (algebraMap U.F F) _ hp.ne_zero
  letI : Algebra k F := ((algebraMap U.F F).comp (algebraMap k U.F)).toAlgebra
  obtain ⟨x,hbasis,A,hA,d,hne,hdet⟩ := polynomial_detection hb ht'
    (parameters_independent W ht hz hZ hd) j hj
  obtain ⟨ψ,hψ,hpair⟩ := pairing_of_basis hbasis j hj A T hA hTrace
  exact ⟨hz,G,duality_of_pairing ht hz hZ hd hp hi hT (d := d) (A := A) hdet hne ψ hψ hpair,he⟩

end BCHM.Graphs.Canonical
end
