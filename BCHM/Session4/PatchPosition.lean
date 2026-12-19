module

public import BCHM.Session4.PatchField
public import BCHM.Session4.StageRestrict
public import BCHM.Session3.Weil
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF.Patch
variable {k : Type u} [Field k] {X Y : Variety k}
    {e : Y.F ≃+* X.F} {P : Prime X} {y : Y.S}

/-- The valuation of a source prime dominates the indicated target stalk. -/
def Centre (e : Y.F ≃+* X.F) (P : Prime X) (y : Y.S) : Prop :=
  ∀ a : Y.S.presheaf.stalk y, ∃ b : X.S.presheaf.stalk P.val,
    algebraMap _ X.F b = e (algebraMap _ Y.F a) ∧ (IsUnit a ↔ IsUnit b)

private theorem stalkSquare {R F : CommRingCat.{u}} [IsLocalRing R]
    (f : Spec R ⟶ Y.S) (v : R ⟶ F) (a : Y.S.functionField ⟶ F)
    (h : Spec.map v ≫ f = Spec.map a ≫ Y.S.fromSpecStalk (genericPoint Y.S)) :
    Scheme.stalkClosedPointTo f ≫ v =
      Y.S.presheaf.stalkSpecializes ((genericPoint_spec Y.S).specializes
        (Set.mem_univ (f (IsLocalRing.closedPoint R)))) ≫ a := by
  apply Spec.map_injective
  rw [← cancel_mono (Y.S.fromSpecStalk (f (IsLocalRing.closedPoint R))),
    Spec.map_comp, Category.assoc, Scheme.Spec_stalkClosedPointTo_fromSpecStalk,
    Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
  exact h

theorem centreOfMap (e : Y.F ≃+* X.F) (P : Prime X)
    (f : Spec (X.S.presheaf.stalk P.val) ⟶ Y.S)
    (h : Spec.map (CommRingCat.ofHom (algebraMap (X.S.presheaf.stalk P.val) X.F)) ≫ f =
      Spec.map (CommRingCat.ofHom e.toRingHom) ≫ Y.S.fromSpecStalk (genericPoint Y.S)) :
    Centre e P (f (IsLocalRing.closedPoint (X.S.presheaf.stalk P.val))) := by
  have he := stalkSquare (Y := Y) f (CommRingCat.ofHom (algebraMap (X.S.presheaf.stalk P.val) X.F))
    (CommRingCat.ofHom e.toRingHom) h
  intro a
  exact ⟨Scheme.stalkClosedPointTo f a,
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) a,
    (isUnit_map_iff (Scheme.stalkClosedPointTo f).hom a).symm⟩

theorem Centre.nonnegative (h : Centre e P y) (hy : IsNormal Y.S)
    {V : Y.S.Opens} (hv : y ∈ V) {s : Y.F} (hs : s ≠ 0)
    (ha : ∀ Q : Prime Y, Q.val ∈ V → 0 ≤ ord Q s) : 0 ≤ ord P (e s) := by
  obtain ⟨a,ha⟩ := Session1.germ_of_order_nonneg hy hv s ha
  obtain ⟨b,hb,_⟩ := h a
  rw [ha] at hb
  rw [← hb]
  exact Scheme.ord_algebraMap_nonneg (fun h0 => (map_ne_zero e).mpr hs
    (by rw [← hb,h0,map_zero]))

theorem Centre.positive (h : Centre e P y) (hx : IsNormal X.S) (hy : IsNormal Y.S)
    {D : Divisor Y} (hd : 0 ≤ D) (hm : y ∈ support D) {a : Y.F}
    (ha : LocalEquation D y a) : 0 < ord P (e a) := by
  obtain ⟨V,hv,ha0,he⟩ := ha
  obtain ⟨u,hu⟩ := Session1.germ_of_order_nonneg hy hv a (fun Q hQ => by
    have hQ' : (0 : ℝ) ≤ D Q := hd Q
    rw [he Q hQ] at hQ'
    exact_mod_cast hQ')
  obtain ⟨b,hb,hunit⟩ := h u
  rw [hu] at hb
  have hn : b ≠ 0 := fun h0 => (map_ne_zero e).mpr ha0 (by rw [← hb,h0,map_zero])
  have : IsDiscreteValuationRing (X.S.presheaf.stalk P.val) := primeStalkDVR hx P
  rw [← hb]
  apply (Scheme.mem_maximalIdeal_iff_one_le_ord hn).mp
  rw [IsLocalRing.mem_maximalIdeal,mem_nonunits_iff,← hunit,
    unitOfFrame hy hu (show LocalEquation D y a from ⟨V,hv,ha0,he⟩)]
  exact not_not.mpr hm

theorem sectionOrders {D : Divisor Y} {V : Y.S.Opens} {s : Y.F} (hs : s ≠ 0) :
    IsSection D V 1 s ↔ ∀ Q : Prime Y, Q.val ∈ V → 0 ≤ (ord Q s : ℝ) + D Q := by
  rw [IsSection,or_iff_right hs]
  refine forall_congr' fun Q => forall_congr' fun _ => ?_
  rw [Nat.cast_one,one_mul,add_comm (ord Q s),← neg_le_iff_add_nonneg,Int.le_floor,Int.cast_neg,
    neg_le_iff_add_nonneg, add_comm]

theorem Centre.sectionBound (h : Centre e P y) (hy : IsNormal Y.S)
    {D : Divisor Y} {V : Y.S.Opens} (hv : y ∈ V) {n : ℕ} {s a : Y.F}
    (hs : s ≠ 0) (ht : IsSection (n • D) V 1 s) (ha : LocalEquation D y a) :
    0 ≤ (ord P (e s) : ℝ) + n * (ord P (e a) : ℝ) := by
  obtain ⟨O,ho,ha0,he⟩ := ha
  have hb := h.nonnegative hy (V := V ⊓ O) ⟨hv,ho⟩ (mul_ne_zero hs (pow_ne_zero n ha0))
    (fun Q hQ => by
      have hc := (sectionOrders hs).mp ht Q hQ.1
      rw [Finsupp.smul_apply,nsmul_eq_mul,he Q hQ.2] at hc
      rw [ord,Scheme.ord_mul hs (pow_ne_zero _ ha0),Scheme.ord_pow]
      exact_mod_cast hc)
  rw [map_mul,map_pow,ord,Scheme.ord_mul ((map_ne_zero e).mpr hs)
    (pow_ne_zero _ ((map_ne_zero e).mpr ha0)),Scheme.ord_pow] at hb
  exact_mod_cast hb

end BCHM.BPF.Patch
end
