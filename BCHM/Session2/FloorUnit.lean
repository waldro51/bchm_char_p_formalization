module
public import BCHM.Session2.FloorPrime
import BCHM.Session2.ResolutionSystems
import BCHM.Session2.ResolutionStalk
import BCHM.Session2.RestrictedOrders
import BCHM.Session2.AdjunctionPerturb
import BCHM.Session3.GStepsSupport
import BCHM.Session1.Restriction
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith

/-! At a point where the original modification is an isomorphism,
global sections in both signs can have prescribed unit leading term.
Hence both signed weights vanish in the frame of the retained cut. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Comparison.FloorInput
open Resolution
variable {k : Type u} [Field k] {X W Y : Variety k} {D : TwoFloors X W}
  {L M : Prime X} {C : Crossing D} {p : ℕ} {i j : ℤ} {f : X.F}

theorem upstairs (D : TwoFloors X W) (x : X.S) (hx : Order.coheight (D.f.f x) ≤ 2)
    {J : Divisor X} (hj : x ∉ support J) :
    ∃ t : X.F, t ∈ Sections J ∧ t ≠ 0 ∧ ∀ P : Prime X, P.val ⤳ x → ord P t = 0 := by
  have := D.affine
  have := isProper_of_isProjectiveMorphism _ D.f.projective.1
  obtain ⟨G,hG,_⟩ := pushforwardUnique D.f D.contr.2.1 D.dlt.1.2.1.1 J
  have havoid : D.f.f x ∉ support G := by
    intro h
    obtain ⟨Q,hQ,hxQ⟩ := Set.mem_iUnion₂.mp h
    obtain ⟨R,hr,_⟩ := D.f.primeOver D.contr.2.1 Q
    have hle : Q.locus ⊆ D.f.f '' R.locus := closure_minimal
      (Set.singleton_subset_iff.mpr ⟨_,subset_closure (Set.mem_singleton _),hr⟩)
      (D.f.f.isClosedMap _ isClosed_closure)
    obtain ⟨z,hz,hz'⟩ := hle hxQ
    have he := smallInjective D x z hx hz'.symm
    rw [← he] at hz
    exact hj (Set.mem_iUnion₂.mpr ⟨R,Finsupp.mem_support_iff.mpr
      (ne_of_eq_of_ne (hG Q R hr) (Finsupp.mem_support_iff.mp hQ)),hz⟩)
  obtain ⟨t,ht,ht',_,V,hv,hg⟩ := Systems.avoid D.contr.2.1 G _ havoid
  refine ⟨D.f.pull t,fun y => .inr fun P _ => ?_,(map_ne_zero _).mpr ht,fun P hp => ?_⟩
  · let Q : Prime W := ⟨_,D.small P⟩
    rw [hG Q P rfl,show ord P (D.f.pull t) = ord Q t from
      Resolution.ord_pull D.f D.contr.2.1 _ (D.small P) _]
    exact ht' Q
  · let Q : Prime W := ⟨_,D.small P⟩
    have hP : J P = 0 := by
      by_contra h
      exact hj (Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr h,
        specializes_iff_mem_closure.mp hp⟩)
    have ht' := hg Q ((hp.map D.f.f.continuous).mem_open V.isOpen hv)
    rw [← hG Q P rfl,hP] at ht'
    exact (Resolution.ord_pull D.f D.contr.2.1 P.val (D.small P) t).trans
      (show ord Q t = 0 by simpa using ht')

theorem unit (hx : IsNormal X.S) (ν : Normalization L Y) (Q : Prime Y)
    {t : X.F} (ht : t ≠ 0) (ho : ∀ P : Prime X, P.val ⤳ ν.ι Q.val → ord P t = 0) :
    ∃ s : Y.F, RestrictsFunction ν.ι t s ∧ s ≠ 0 ∧ ord Q s = 0 := by
  obtain ⟨u,hu⟩ := regOfLocal hx (show Local 0 (ν.ι Q.val) t from
    .inr fun P h => by simp [ho P h])
  obtain ⟨v,hv⟩ := regOfLocal hx (show Local 0 (ν.ι Q.val) t⁻¹ from
    .inr fun P h => by simpa [ord,Scheme.ord_inv] using
      (show (0:ℝ) ≤ -(ord P t:ℝ) by rw [ho P h];simp))
  have hunit : IsUnit u := by
    refine isUnit_iff_dvd_one.mpr ⟨v, Eq.symm ?_⟩
    apply IsFractionRing.injective (X.S.presheaf.stalk (ν.ι Q.val)) X.S.functionField
    rw [map_mul,hu,hv,mul_inv_cancel₀ ht,map_one]
  have hr := Session1.restrict_germ ν.ι Q.val u
  rw [hu] at hr
  have hs := hunit.map (ν.ι.stalkMap Q.val).hom
  exact ⟨_,hr,(hs.map (algebraMap _ Y.S.functionField)).ne_zero,
    Scheme.ord_algebraMap_eq_zero_of_isUnit hs⟩

theorem transferOrder {R : Side C L} (P : Prime R.T) (Q : Prime R.U)
    (E : Prime R.V) (hp : R.s.f E.val = P.val) (hq : R.r.f E.val = Q.val)
    (s : R.U.F) : ord P (R.field s) = ord Q s := by
  rw [← R.s.ord_pull R.normal R.normalV E P hp,← R.r.ord_pull R.ν.normal R.normalV E Q hq,
    show R.s.pull (R.field s) = R.r.pull s from RingEquiv.apply_symm_apply _ _]

theorem nonnegative {R : Side C L} (hr : R.Valid) (hc : Retained C)
    (P : Prime R.T) (Q : Prime R.U) (E : Prime R.V)
    (hp : R.s.f E.val = P.val) (hq : R.r.f E.val = Q.val) (hx : R.ν.ι Q.val = C.x)
    (i j : ℤ) : 0 ≤ R.weight i j P := by
  have havoid : C.x ∉ support (Weight C i j) := by
    intro h
    obtain ⟨A,hA,hx'⟩ := Set.mem_iUnion₂.mp h
    have hz (D : Divisor X) (hd : C.x ∉ support D) : D A = 0 :=
      Classical.byContradiction fun ha => hd (Set.mem_iUnion₂.mpr
        ⟨A,Finsupp.mem_support_iff.mpr ha,hx'⟩)
    exact Finsupp.mem_support_iff.mp hA (by simp [Weight,hz C.P C.avoids.1,hz C.Q C.avoids.2])
  obtain ⟨t,ht,ht0,ho⟩ := upstairs D _ (le_of_eq hc) havoid
  obtain ⟨s,hs,hs0,hs'⟩ := unit D.dlt.1.2.1.1 R.ν Q ht0 (by rw [hx];exact ho)
  obtain ⟨_,_,_,_,_,_,_,N,hN⟩ := hr
  have ht' := (hN i j).1 (show R.field s ∈ R.image i j from ⟨s,⟨t,ht,hs⟩,rfl⟩) P.val
  have he := ht'.resolve_left ((map_ne_zero _).mpr hs0) P (specializes_refl _)
  simpa only [transferOrder P Q E hp hq s,hs',Int.cast_zero,zero_add] using he

theorem weightsZero {R : Side C L} (hr : R.Valid) (hc : Retained C)
    (P : Prime R.T) (Q : Prime R.U) (E : Prime R.V)
    (hp : R.s.f E.val = P.val) (hq : R.r.f E.val = Q.val) (hx : R.ν.ι Q.val = C.x) :
    R.H P = 0 ∧ R.Q P = 0 := by
  have h := nonnegative hr hc P Q E hp hq hx
  have h₁ := h 1 0
  have h₂ := h (-1) 0
  have h₃ := h 0 1
  have h₄ := h 0 (-1)
  simp [Side.weight] at h₁ h₂ h₃ h₄
  exact ⟨le_antisymm h₂ h₁,le_antisymm h₄ h₃⟩

end BCHM.Comparison.FloorInput
end
