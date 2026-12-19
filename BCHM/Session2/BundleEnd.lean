module

public import BCHM.Session2.ResolutionBundlePre
import BCHM.Session2.PencilTerm
import BCHM.Session2.Primitive
import BCHM.Session2.Lattice
import BCHM.Session2.LocalOrders
import Mathlib.RingTheory.Algebraic.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.Tactic.Linarith

/-! Both ends meet the generic fibre. Otherwise a negative power
of a transcendental coordinate would be polynomial on the other chart. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Polynomial
open scoped Classical
universe u
namespace BCHM.Comparison.BundleModel.Prebundle
open PencilExpansion Lattice Primitive
variable {k : Type u} [Field k] {S : Variety k} {N : Divisor S}
  (B : Prebundle N) (σ : Bool)

def chart := if σ then B.U₀ else B.Uᵢ
def t := B.ζ ^ sign σ

theorem flip : B.t (!σ) = (B.t σ)⁻¹ := by cases σ <;> simp [t,sign]

theorem covers {y : B.T.S} (h : y ∉ B.chart (!σ)) : y ∈ B.chart σ := by
  have h' : y ∈ B.U₀ ∨ y ∈ B.Uᵢ := show y ∈ B.U₀ ⊔ B.Uᵢ by rw [B.cover];trivial
  cases σ with
  | true => exact h'.resolve_right h
  | false => exact h'.resolve_left h

theorem signed : SignedChart N B.π B.ι B.ζ (B.chart σ) (sign σ) := by
  cases σ with
  | true => exact B.plus
  | false => exact B.minus

theorem coords (x : S.S) : ∃ (d : ℕ) (w : S.F) (V : S.S.Opens),
    0 < d ∧ w ≠ 0 ∧ x ∈ V ∧
    (∀ P : Prime S, P.val ∈ V → (ord P w : ℝ) = -(sign σ : ℝ) * d * N P) ∧
    ∀ y : B.T.S, B.π y ∈ V →
      (y ∈ B.chart σ ↔ Reg y (B.ι w * B.t σ ^ d)) ∧
      (y ∈ B.chart (!σ) ↔ Reg y (B.ι w * B.t σ ^ d)⁻¹) := by
  cases σ with
  | true => exact B.locus true x
  | false => exact B.locus false x

theorem transAt : Function.Injective (eval₂RingHom B.ι (B.t σ)) := by
  let := B.ι.toAlgebra
  have h : Transcendental S.F B.ζ := transcendental_iff.mpr fun p hp => B.trans p hp
  have ht : Transcendental S.F (B.t σ) := by
    cases σ with
    | true => simpa [t,sign] using h
    | false =>
      simp only [t,sign,Bool.false_eq_true,ite_false,zpow_neg,zpow_one]
      exact fun he => h (by simpa using IsAlgebraic.inv he)
  exact transcendental_iff_injective.mp ht

theorem nz : B.t σ ≠ 0 := by
  intro h
  apply (Polynomial.X_ne_zero (R := S.F))
  exact B.transAt σ (by simp [h])

theorem polynomialOn (V : S.S.affineOpens) (hv : Nonempty V.val) (f : B.T.F)
    (h : ∀ y ∈ B.chart σ, B.π y ∈ V.val → Reg y f) :
    ∃ (m : ℕ) (c : Fin m → S.F),
      (∀ j x, x ∈ V.val → Local ((sign σ * (j.val : ℤ)) • N) x (c j)) ∧
      f = ∑ j, B.ι (c j) * B.t σ ^ j.val := by
  simpa only [t,zpow_mul,zpow_natCast] using ((B.signed σ V hv).2 f).mp h

theorem endPoint : ∃ x : B.T.S, B.π x = genericPoint S.S ∧ x ∉ B.chart (!σ) := by
  have := isProper_of_isProjectiveMorphism _ B.projective.1
  by_contra hex
  let Z := B.π '' (B.chart (!σ) : Set B.T.S)ᶜ
  have hz : IsClosed Z := B.π.isClosedMap _ (B.chart (!σ)).isOpen.isClosed_compl
  have hη : genericPoint S.S ∈ Zᶜ := fun ⟨x,hx,e⟩ => hex ⟨x,e,hx⟩
  obtain ⟨d,w,V,hd,hw,hV,_,h⟩ := B.coords (!σ) (genericPoint S.S)
  obtain ⟨U,hU,hu,hle⟩ := exists_isAffineOpen_mem_and_subset
    (show genericPoint S.S ∈ V ⊓ (⟨Zᶜ,hz.isOpen_compl⟩ : S.S.Opens) from ⟨hV,hη⟩)
  obtain ⟨m,c,_,he⟩ := B.polynomialOn σ ⟨U,hU⟩ ⟨⟨_,hu⟩⟩ (B.ι w * B.t (!σ) ^ d)
    (fun y _ hy => (h y (hle hy).1).1.mp (by_contra fun ho => (hle hy).2 ⟨y,ho,rfl⟩))
  let p : S.F[X] := ∑ j, C (c j) * Polynomial.X ^ j.val
  have he' : Polynomial.X ^ d * p = C w := by
    apply B.transAt σ
    have hv : eval₂RingHom B.ι (B.t σ) p = B.ι w * B.t (!σ) ^ d := by
      rw [he]
      simp [p]
    rw [map_mul,hv,map_pow,B.flip,inv_pow]
    simp only [coe_eval₂RingHom,eval₂_X,eval₂_C]
    rw [mul_left_comm,mul_inv_cancel₀ (pow_ne_zero _ (B.nz σ)),mul_one]
  have h0 := congrArg (Polynomial.eval (0 : S.F)) he'
  exact hw (by simpa [zero_pow hd.ne'] using h0.symm)

theorem regularBase {x : B.T.S} (hx : B.π x = genericPoint S.S) (a : S.F) :
    Reg x (B.ι a) := by
  apply restrictAt (B.pull a)
  rw [hx]
  refine ⟨a,?_⟩
  change S.S.presheaf.stalkSpecializes (specializes_refl (genericPoint S.S)) a = a
  rw [TopCat.Presheaf.stalkSpecializes_refl]
  rfl

theorem endPrime : ∃ P : Prime B.T, B.π P.val = genericPoint S.S ∧
    P.val ∉ B.chart (!σ) ∧ 0 < ord P (B.t σ) := by
  obtain ⟨x,hx,h⟩ := B.endPoint σ
  obtain ⟨d,w,V,hd,hw,hV,_,hc⟩ := B.coords σ (B.π x)
  have hn : ¬Reg x (B.ι w * B.t σ ^ d)⁻¹ := fun hr => h ((hc _ hV).2.mpr hr)
  obtain ⟨P,hP,hlt⟩ : ∃ P : Prime B.T, P.val ⤳ x ∧ ord P (B.ι w * B.t σ ^ d)⁻¹ < 0 := by
    by_contra! hn'
    apply hn
    apply regOfLocal B.normal
    exact .inr fun P hp => by simpa using hn' P hp
  have hπ : B.π P.val = genericPoint S.S := by
    have hs := hP.map B.π.continuous
    rw [hx] at hs
    exact (hs.antisymm (genericPoint_specializes _)).eq
  refine ⟨P,hπ,fun h' => hlt.not_ge (nonnegative
    ((hc P.val ((hP.map B.π.continuous).mem_open V.isOpen hV)).2.mp h') (specializes_refl _)),?_⟩
  have hle := nonnegative (B.regularBase hπ w⁻¹) (P := P) (specializes_refl _)
  rw [map_inv₀,ord,Scheme.ord_inv] at hle
  rw [ord,Scheme.ord_inv,Scheme.ord_mul ((_root_.map_ne_zero B.ι).mpr hw)
    (pow_ne_zero _ (B.nz σ)),Scheme.ord_pow] at hlt
  exact pos_of_mul_pos_right (by linarith only [hlt,hle] :
    0 < (d:ℤ) * Scheme.ord (B.t σ) P.val) (Int.natCast_nonneg _)

end BCHM.Comparison.BundleModel.Prebundle
end
