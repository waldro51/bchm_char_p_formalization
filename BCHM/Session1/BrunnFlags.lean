module

public import BCHM.Session1.BrunnField
import BCHM.Session1.Brunn
public import BCHM.Session1.BoundedPivot
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Equiv

/-! Realizing the discrete inequality at a regular rational point.
A finite space misses a sufficiently high power of the maximal ideal.
All monomials in a fixed box lift to initial forms, by projecting the
graded isomorphism onto the relevant homogeneous component. -/
@[expose] public noncomputable section
open Module AssociatedGraded IsLocalRing
open MvPolynomial hiding C
open scoped Classical Pointwise
universe u
namespace BCHM.Session1.Brunn
open BCHM.Bounded.Pivot
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R] {n : ℕ}

private lemma separated [IsNoetherianRing R] (W : Submodule k R) [Module.Finite k W] :
    ∃ b : ℕ, W ⊓ level k R b = ⊥ := by
  let f : ℕ →o (Submodule k W)ᵒᵈ :=
    ⟨fun n => OrderDual.toDual ((level k R n).comap W.subtype),
      fun _ _ h _ hx => Ideal.pow_le_pow_right h hx⟩
  obtain ⟨b,hb⟩ := IsArtinian.monotone_stabilizes f
  refine ⟨b,bot_unique (fun x hx => ?_)⟩
  change x ∈ W ∧ _ at hx
  suffices h : x ∈ ⨅ i : ℕ, maximalIdeal R ^ i by
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ Ideal.IsPrime.ne_top'] at h
    exact h
  apply (Submodule.mem_iInf _).mpr
  intro i
  have hx' : (⟨x,hx.1⟩ : W) ∈ OrderDual.ofDual (f b) := hx.2
  rw [hb (b+i) (by omega)] at hx'
  exact Ideal.pow_le_pow_right (Nat.le_add_left i b) hx'

variable (C : Chart k R n)

private lemma lift_component (m : ℕ) (x : gradedRing (maximalIdeal R)) :
    ∃ a : level k R m, C.initial m a = homogeneousComponent m (C.equiv.symm x) := by
  induction x using DirectSum.induction_on with
  | zero => exact ⟨0,by simp⟩
  | add x y hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    exact ⟨a+b,by rw [map_add,ha,hb,map_add,map_add]⟩
  | of i y =>
    obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ y
    let z : level k R i := ⟨a.val,by simpa only [level,Submodule.restrictScalars_mem,ring_power_eq] using a.property⟩
    change ∃ b : level k R m, C.initial m b =
      homogeneousComponent m (C.equiv.symm (classOfPow (maximalIdeal R) i z))
    rw [homogeneousComponent_of_mem (C.homogeneous i z)]
    split
    · subst m
      exact ⟨z,rfl⟩
    exact ⟨0,map_zero _⟩

private lemma lift_vector (a : Vector n) :
    ∃ m : ℕ, ∃ z : level k R m, C.initial m z ≠ 0 ∧ leading (C.initial m z) = a := by
  let p : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm a
  let u : Poly n k := monomial p 1
  obtain ⟨z,hz⟩ := lift_component C p.degree (C.equiv u)
  rw [RingEquiv.symm_apply_apply,homogeneousComponent_of_mem
    (isHomogeneous_monomial (1 : k) (d := p) rfl),ite_eq_left rfl] at hz
  refine ⟨_,z,?_⟩
  rw [hz]
  refine ⟨mt monomial_eq_zero.mp one_ne_zero,?_⟩
  unfold leading
  rw [MonomialOrder.degree_monomial,ite_eq_right one_ne_zero]
  exact Finsupp.equivFunOnFinite.apply_symm_apply a

private lemma lift_box :
    ∃ T : Submodule k R, T.FG ∧ ∀ z : Vector n, (∀ i, z i ≤ 1) → hits C T z := by
  choose m w hw he using lift_vector C
  let f : (Fin n → Fin 2) → R := fun a => (w (fun i => (a i).val)).val
  refine ⟨Submodule.span k (Set.range f),Submodule.fg_span (Set.finite_range f),?_⟩
  intro a ha
  refine ⟨m a,w a,Submodule.subset_span ?_,hw a,he a⟩
  exact ⟨fun i => ⟨a i,Nat.lt_succ_of_le (ha i)⟩,rfl⟩

private lemma spectrum_exact [IsNoetherianRing R] (W : Submodule k R) (hw : W.FG) :
    ∃ A : Finset (Vector n), A.card = finrank k W ∧
      (∀ a, a ∈ A ↔ hits C W a) := by
  have := Module.Finite.of_fg hw
  obtain ⟨b,hb⟩ := separated W
  obtain ⟨A,ha,h⟩ := truncated C W b
  rw [hb,finrank_bot,add_zero] at h
  refine ⟨A,h,fun a => ⟨fun h' => ((ha a).mp h').1,fun h' => ?_⟩⟩
  refine (ha a).mpr ⟨h',?_⟩
  obtain ⟨m,z,hz,hz',rfl⟩ := h'
  rw [sum_leading hz' (C.homogeneous m z)]
  by_contra! hle
  have hz0 : z.val ∈ W ⊓ level k R b := ⟨hz,Ideal.pow_le_pow_right hle z.property⟩
  rw [hb,Submodule.mem_bot] at hz0
  exact hz' (by rw [show z = 0 from Subtype.ext hz0,map_zero])

include C in
theorem local_product [IsNoetherianRing R] : ProductBound k R n := by
  obtain ⟨T,ht,ht'⟩ := lift_box C
  refine ⟨T,ht,fun A B ha hb => ?_⟩
  obtain ⟨S,hs,hs'⟩ := spectrum_exact C A ha
  obtain ⟨V,hv,hv'⟩ := spectrum_exact C B hb
  obtain ⟨W,hw,hw'⟩ := spectrum_exact C _ ((ha.mul hb).mul ht)
  rw [← hs,← hv,← hw]
  exact discrete S V W (fun x hx y hy z hz => (hw' _).mpr
    (hits.mul C (hits.mul C ((hs' x).mp hx) ((hv' y).mp hy)) (ht' z hz)))

end BCHM.Session1.Brunn
end
