module
public import BCHM.Types.Comparison
import BCHM.Divisors
import BCHM.Adjunction
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith

/-! Choose frames for both axes using the local parameters at the cut.
The first nonzero lattice relation is read directly from the order
of the given principal multiple along the first floor. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.CrossingFrame
variable {k : Type u} [Field k] {X W : Variety k}

theorem avoid {x : X.S} {L : Prime X} {t : X.F} (he : LocalEquation L.divisor x t) :
    ∃ P : Divisor X, x ∉ support P ∧ Principal (L.divisor - P) t := by
  obtain ⟨U,hx,ht,ho⟩ := he
  obtain ⟨Z,hZ,_⟩ := principalExists t ht
  refine ⟨L.divisor-Z,?_,by rwa [sub_sub_cancel]⟩
  intro h
  obtain ⟨P,hP,hxP⟩ := Set.mem_iUnion₂.mp h
  apply Finsupp.mem_support_iff.mp hP
  rw [Finsupp.sub_apply,hZ.2,ho P ((specializes_iff_mem_closure.mpr hxP).mem_open U.isOpen hx),
    sub_self]

theorem unitFloors (D : TwoFloors X W) :
    (D.S.divisor+D.A.divisor+D.B) D.S = 1 ∧
    (D.S.divisor+D.A.divisor+D.B) D.A = 1 := by
  simp [Prime.divisor,D.distinct,D.distinct.symm,D.floor.2.1,D.floor.2.2.1]

theorem ofSnc (D : TwoFloors X W) (x : X.S) (hx : Order.coheight x = 2)
    (hc : D.S.locus ∩ D.A.locus = closure {x})
    (hs : SNCAt (D.S.divisor+D.A.divisor+D.B) x) : ∃ C : Crossing D, C.x = x := by
  have hm : x ∈ D.S.locus ∩ D.A.locus := hc.symm ▸ subset_closure (Set.mem_singleton x)
  have eq (L : Prime X) (hL : (D.S.divisor+D.A.divisor+D.B) L = 1) (hl : x ∈ L.locus) :
      ∃ (P : Divisor X) (t : X.F), x ∉ support P ∧ Principal (L.divisor-P) t := by
    obtain ⟨_,_,_,_,_,_,_,he⟩ := hs
    obtain ⟨P,hP,hp⟩ := avoid (he ⟨L,hL.trans_ne one_ne_zero,hl⟩)
    exact ⟨P,_,hP,hp⟩
  obtain ⟨P,t,hP,ht⟩ := eq _ (unitFloors D).1 hm.1
  obtain ⟨Q,u,hQ,hu⟩ := eq _ (unitFloors D).2 hm.2
  obtain ⟨m,f,hm',hf,ho⟩ := D.relation
  let l := ord D.S f
  have he : (m : ℝ) * (D.ρ : ℝ) = (l : ℝ) := by
    simpa [l,Finsupp.smul_apply,nsmul_eq_mul,Prime.divisor,D.distinct.symm] using ho D.S
  have hslope : D.ρ = (l : ℚ) / m := by
    rw [eq_div_iff (Nat.cast_ne_zero.mpr hm'.ne'),mul_comm]
    exact_mod_cast he
  let z := f/(u^m*t^l)
  have hdiv : Principal (m • Q + l • P) z := by
    have hu' := pow_ne_zero m hu.1
    have ht' := zpow_ne_zero l ht.1
    refine ⟨div_ne_zero hf (mul_ne_zero hu' ht'),fun E => ?_⟩
    have hf' := ho E
    have htE := ht.2 E
    have huE := hu.2 E
    simp only [Finsupp.smul_apply,Finsupp.add_apply,Finsupp.sub_apply,smul_eq_mul,
      nsmul_eq_mul,zsmul_eq_mul] at hf' htE huE ⊢
    unfold z ord
    rw [Scheme.ord_div _ hf (mul_ne_zero hu' ht'),Scheme.ord_mul hu' ht',
      Scheme.ord_pow,Scheme.ord_zpow]
    push_cast
    unfold ord at hf' htE huE
    rw [← hf',← htE,← huE,← he]
    ring
  exact ⟨⟨x,hx,hc,hs,P,Q,⟨hP,hQ⟩,t,u,z,m,l,hm',hslope,ht,hu,hdiv⟩,rfl⟩

theorem inRange [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime) (hr : InRange p X)
    (D : TwoFloors X W) (x : X.S) (hx : Order.coheight x = 2)
    (hc : D.S.locus ∩ D.A.locus = closure {x}) : ∃ C : Crossing D, C.x = x := by
  obtain ⟨V,hV,hz⟩ := D.dlt.2
  have hm : x ∈ D.S.locus ∩ D.A.locus := hc.symm ▸ subset_closure (Set.mem_singleton x)
  exact ofSnc D x hx hc (hV _ (doubleInOpen hp hr D.dlt.1 (V := V) hz x hx D.S D.A
    (unitFloors D).1 (unitFloors D).2 hm.1 hm.2 D.distinct))

end BCHM.Comparison.CrossingFrame
end
