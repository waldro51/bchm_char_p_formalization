module

public import BCHM.Session4.ExFibreBound
public import BCHM.Session4.ExMovableMember
import BCHM.Session4.ExDimension
import BCHM.Session4.StageIdeal
import BCHM.Session5.MovContractions
import BCHM.Session3.GMainConnected
import BCHM.Session2.DilutionRegular
import BCHM.Session2.ResolutionGraph
import BCHM.Session1.BaseEquations
import BCHM.Session1.ProjectiveAmple
import BCHM.Resolution
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.Tactic.Linarith

/-!
The centre of a prime is principalized on one resolution. Over its
generic point, the divisors in this principalization cover the fibre.
This allows the bound to propagate even if the other exceptional
divisors have larger centres.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Session4.FullProgram
open Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y W : Variety k}
    {a : Modification Y X} {p : ℕ} [CharP k p]

private theorem coveredResolution (hp : p.Prime) (a : Modification Y X)
    (hy : IsNormal Y.S) (E : Prime Y) :
    ∃ (W : Variety k) (r : Modification W Y) (S : Finset (Prime W)),
      IsNormal W.S ∧ (∀ P : Prime W, Cartier P.divisor) ∧
      (∀ P ∈ S, (r.f ≫ a.f) P.val = a.f E.val) ∧
      (r.f ≫ a.f) ⁻¹' {a.f E.val} ⊆ ⋃ P ∈ S, P.locus := by
  let : Fact p.Prime := ⟨hp⟩
  have hfrob : (frobenius k p).Finite :=
    RingHom.Finite.of_surjective _ (surjective_frobenius k p)
  let z := a.f E.val
  let I := (Scheme.IdealSheafData.vanishingIdeal (Closeds.closure {z})).comap a.f
  have hI : (I.support : Set Y.S) = a.f ⁻¹' closure {z} := by
    rw [show I = _ from rfl,Scheme.IdealSheafData.support_comap,Closeds.coe_preimage,
      Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have hne : I.support ≠ ⊤ := by
    intro h
    have hm : genericPoint Y.S ∈ (I.support : Set Y.S) := by rw [h]; trivial
    rw [hI] at hm
    exact prime_non_dominant hy a E ((specializes_iff_mem_closure.mpr hm).antisymm
      ((genericPoint_specializes E.val).map a.f.continuous)).eq
  let M : Markings Y := ⟨∅,by simp,{I},by simpa using hne,∅,∅,by simp⟩
  obtain ⟨W,r,_,hw,_,_,hI',⟨_,_,_,hstrict⟩,_⟩ :=
    simultaneousResolution hfrob hy M ⊥ (by simp [Markings.GoodOn,M])
  obtain ⟨D,hD⟩ := idealDivisorExists _ (hI' I (Finset.mem_singleton_self _))
  have hs : support D = (r.f ≫ a.f) ⁻¹' closure {z} := by
    rw [(idealSupport hw hD).2,Scheme.IdealSheafData.support_comap,Closeds.coe_preimage,hI]
    rfl
  let S := D.support.filter (fun P => (r.f ≫ a.f) P.val = z)
  refine ⟨W,r,S,hw,Dilution.primeCartierOnRegular hw (fun x => (hstrict x).1),
    fun P hP => (Finset.mem_filter.mp hP).2,fun w hw' => ?_⟩
  have hwz : (r.f ≫ a.f) w = z := hw'
  have hws : w ∈ support D := by rw [hs,Set.mem_preimage,hwz]; exact subset_closure rfl
  obtain ⟨P,hP,hwP⟩ := Set.mem_iUnion₂.mp hws
  have hzP := (specializes_iff_mem_closure.mpr hwP).map (r.f ≫ a.f).continuous
  rw [hwz] at hzP
  have hPz : P.val ∈ support D := Set.mem_iUnion₂.mpr ⟨P,hP,subset_closure rfl⟩
  rw [hs,Set.mem_preimage] at hPz
  exact Set.mem_iUnion₂.mpr ⟨P,Finset.mem_filter.mpr
    ⟨hP,(hzP.antisymm (specializes_iff_mem_closure.mpr hPz)).eq⟩,hwP⟩

private theorem descendOrderBound (a : Modification Y X)
    (hy : IsNormal Y.S) (hf : QFactorial Y)
    (r : Modification W Y) (hw : IsNormal W.S)
    {E Q : Prime Y} {E' Q' : Prime W} (hE : r.f E'.val = E.val) (hQ : r.f Q'.val = Q.val)
    {A : Divisor Y} {J : Divisor W} (hJ : PullsTo r A J)
    (h : OrderBound (r.f ≫ a.f) J E' Q') : OrderBound a.f A E Q := by
  obtain ⟨M,hM⟩ := h
  refine ⟨M,fun D hd hn hz => ?_⟩
  obtain ⟨F,hF,_,hpush⟩ := pullbackExists hy hw r D (realCartierOfFactorial hf _)
  rw [← hpush Q Q' hQ]
  apply hM F (effectivePullback r hy hw D F (realCartierOfFactorial hf _) hd hF)
  · have hp := pullsSub r hF hJ
    exact ⟨pullRCartier r hy hw hn.1 hp,
      degreePullOfVertical r hy hw hn.1 hp (fun x => x = 0) rfl hn.2⟩
  rw [hpush E E' hE,hz]

/-- For an effective divisor in a fixed numerical class, a zero
coefficient bounds all coefficients whose centres contain the image
of that zero prime. -/
theorem orderBoundAtCentre (hp : p.Prime) (a : Modification Y X) (hx : IsNormal X.S)
    (hy : IsNormal Y.S) (hf : QFactorial Y)
    {A : Divisor Y} (hA : Cartier A) {E Q : Prime Y}
    (h : a.f E.val ∈ closure {a.f Q.val}) : OrderBound a.f A E Q := by
  obtain ⟨W,r,S,hw,hc,hS,hcov⟩ := coveredResolution hp a hy E
  let b := composeModification r a
  obtain ⟨E',hE⟩ := (r.primeOver hy E).exists
  obtain ⟨Q',hQ⟩ := (r.primeOver hy Q).exists
  obtain ⟨J,hJ,_,_⟩ := pullbackExists hy hw r A (realCartier hA)
  have hJ' := cartierPull r hy hw hA hJ
  have hE' : b.f E'.val = a.f E.val := congrArg a.f hE
  have hQ' : b.f Q'.val = a.f Q.val := congrArg a.f hQ
  have := isProper_of_isProjectiveMorphism _ b.projective.1
  have hcl : IsClosed (b.f '' Q'.locus) := b.f.isClosedMap _ isClosed_closure
  obtain ⟨x,hxQ,hx'⟩ := closure_minimal (Set.singleton_subset_iff.mpr
    (show a.f Q.val ∈ b.f '' Q'.locus from ⟨Q'.val,subset_closure rfl,hQ'⟩)) hcl h
  obtain ⟨P,hP,hxP⟩ := Set.mem_iUnion₂.mp (hcov (show b.f x = a.f E.val from hx'))
  have hconn := (Session3.connected_singleton (NV.contractionOfModification b hx) (a.f E.val)).isPreconnected
  have hb := orderBoundOnFibre hw b.projective hc hJ' (a.f E.val) hconn S hS hcov E' hE' P (hS P hP)
  exact descendOrderBound a hy hf r hw hE hQ hJ (orderBoundOfMeeting hw b.projective
    hc hJ' hb hxP hxQ (hx'.trans (hS P hP).symm))

theorem negativeAlongCentre (hp : p.Prime) (a : Modification Y X) (hx : IsNormal X.S)
    (hy : IsNormal Y.S) (hf : QFactorial Y) {D F : Divisor Y}
    (hm : Movable a.f D) (he : 0 ≤ F) (hn : NumEq a.f (D+F) 0)
    {E Q : Prime Y} (h : a.f E.val ∈ closure {a.f Q.val}) (hQ : 0 < F Q) :
    0 < F E := by
  by_contra! hzero
  obtain ⟨A,ha,_⟩ := effectiveAmple hy a.projective
  obtain ⟨M,hM⟩ := orderBoundAtCentre hp a hx hy hf ha.1 h
  obtain ⟨r,hr⟩ := exists_gt (max 0 (M/F Q))
  have hr' := (max_lt_iff.mp hr).1
  obtain ⟨G,hG,hnum,hz⟩ := effectiveInFixedClass a.projective hy hf hm hn
    (le_antisymm hzero (he E)) (ampleOfCartier ha) r hr'
  have hle := (hG Q).trans (hM G ((smul_nonneg hr'.le he).trans hG) hnum hz)
  rw [Finsupp.smul_apply,smul_eq_mul] at hle
  exact ((div_lt_iff₀ hQ).mp (max_lt_iff.mp hr).2).not_ge hle

end BCHM.Session4.FullProgram
end
