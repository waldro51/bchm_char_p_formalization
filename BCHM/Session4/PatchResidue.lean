module

public import BCHM.Session4.PatchBounds
public import BCHM.Divisors
import BCHM.Session2.ResolutionStalk
import Mathlib.RingTheory.LocalRing.Basic

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF.Patch
variable {k : Type u} [Field k] {X Y W : Variety k}

theorem residueSubtract {y : Y.S} {p : Prop} {s t : Y.F}
    (hs : Value y s p) (ht : Value y t False) : Value y (s-t) p := by
  obtain ⟨a,rfl,ha⟩ := hs
  obtain ⟨b,rfl,hb⟩ := ht
  have hb' : ¬ IsUnit b := fun h => hb.mpr h
  refine ⟨a-b,map_sub _ _ _,ha.trans ⟨fun h => ?_,fun h => ?_⟩⟩
  · have hh : IsUnit ((a-b)+b) := by simpa using h
    exact (IsLocalRing.isUnit_or_isUnit_of_isUnit_add hh).resolve_right hb'
  · rw [sub_eq_add_neg] at h
    exact (IsLocalRing.isUnit_or_isUnit_of_isUnit_add h).resolve_right (by simpa using hb')

theorem germSection (hy : IsNormal Y.S) {D : Divisor Y} {V : Y.S.Opens} {y : Y.S} (hv : y ∈ V)
    {a s : Y.F} (ha : LocalEquation D y a) (hs : IsSection D V 1 s) :
    ∃ b : Y.S.presheaf.stalk y, algebraMap _ Y.F b = s*a := by
  by_cases h0 : s = 0
  · exact ⟨0,by rw [h0,zero_mul,map_zero]⟩
  obtain ⟨U,hu,ha0,he⟩ := ha
  apply Session1.germ_of_order_nonneg hy (V := V ⊓ U) ⟨hv,hu⟩
  intro Q hQ
  have hc := (sectionOrders h0).mp hs Q hQ.1
  rw [he Q hQ.2] at hc
  rw [ord,Scheme.ord_mul h0 ha0]
  exact_mod_cast hc

theorem residueZero (hy : IsNormal Y.S) {D S : Divisor Y} (hc : Cartier S) (he : 0 ≤ S)
    {V : Y.S.Opens} {y : Y.S} (hv : y ∈ V) (hyS : y ∈ support S)
    {a s : Y.F} (ha : LocalEquation D y a) {d : ℕ} (hd : 0 < d)
    (hs : IsSection (d • (D-S)) V 1 s) : Value y (s*a^d) False := by
  obtain ⟨A,t,hA,ht,ht'⟩ := hc y
  have hloc : LocalEquation S y t := ⟨A,hA,ht,ht'⟩
  obtain ⟨b,hb⟩ := germSection hy hv (framePower (frameSubtract ha hloc) d) hs
  have he' : IsSection S V 1 1 := by
    apply (sectionOrders one_ne_zero).mpr
    intro Q _
    simpa [ord] using (show (0:ℝ) ≤ S Q from he Q)
  obtain ⟨c,hc'⟩ := germSection hy hv hloc he'
  rw [one_mul] at hc'
  have hn : ¬ IsUnit c := by rw [unitOfFrame hy hc' hloc]; exact not_not.mpr hyS
  refine ⟨b*c^d,?_,⟨False.elim,fun h => hn ((isUnit_pow_iff hd.ne').mp
    (IsUnit.mul_iff.mp h).2)⟩⟩
  rw [map_mul,map_pow,hb,hc',div_pow,mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ ht)]

theorem pushSection (hx : IsNormal X.S) (r : Modification W X)
    {D : Divisor X} {G : Divisor W} (h : PushesTo r G D)
    {d : ℕ} {s : X.F} (hs : IsSection (d • G) ⊤ 1 (r.pull s)) :
    IsSection (d • D) ⊤ 1 s := by
  by_cases h0 : s = 0
  · exact .inl h0
  apply (sectionOrders h0).mpr
  intro P _
  obtain ⟨Q,hQ⟩ := (r.primeOver hx P).exists
  have he := (sectionOrders ((map_ne_zero _).mpr h0)).mp hs Q trivial
  have hp : Order.coheight (r.f Q.val) = 1 := by rw [hQ]; exact P.property
  rw [Finsupp.smul_apply,h P Q hQ,ord,Resolution.ord_pull r hx Q.val hp,hQ] at he
  rw [Finsupp.smul_apply]
  exact he

theorem nonzeroFromValue {y : Y.S} {s t : Y.F} {p : Prop} (hp : p)
    (h : Value y (s*t) p) : s ≠ 0 := by
  obtain ⟨a,ha,hunit⟩ := h
  exact left_ne_zero_of_mul (ha ▸ Scheme.algebraMap_functionField_ne_zero (hunit.mp hp).ne_zero)

end BCHM.BPF.Patch
end
