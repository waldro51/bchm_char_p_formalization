module

public import BCHM.Session1.DualDetector
import BCHM.Session1.ChartClearing
import BCHM.Session1.IntegralChange
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-! Recovering a Weil divisor from a dual pairing on inverse images
of opens. At a prescribed prime, clear all other poles on an affine chart. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical TensorProduct
universe u
namespace BCHM.Session1.Duality
variable {k : Type u} [Field k] {X P : Variety k}


theorem frame (hx : IsNormal X.S) {D : Divisor X} (hd : IntegralDiv D) (Q : Prime X) :
    ∃ t : X.F, t ≠ 0 ∧ D Q = (ord Q t : ℝ) := by
  obtain ⟨m,hm⟩ := hd Q
  have := primeStalkDVR hx Q
  obtain ⟨u,hu⟩ := IsDiscreteValuationRing.exists_irreducible (X.S.presheaf.stalk Q.val)
  refine ⟨_,zpow_ne_zero m (Scheme.algebraMap_functionField_ne_zero hu.ne_zero),?_⟩
  rw [ord,Scheme.ord_zpow_algebraMap_irreducible hu,hm]

theorem attains (hx : IsNormal X.S) {D : Divisor X} (hd : IntegralDiv D) (Q : Prime X)
    {A : X.S.Opens} (ha : IsAffineOpen A) (hxA : Q.val ∈ A) :
    ∃ z : X.F, z ≠ 0 ∧ IsSection D A 1 z ∧ ord Q z + ⌊D Q⌋ = 0 := by
  obtain ⟨u,hu,hq⟩ := frame hx hd Q
  obtain ⟨B,hxB,_,he⟩ := eqn_at_prime hu hq
  obtain ⟨q,hqb,hxq⟩ := ha.exists_basicOpen_le (V := B) ⟨Q.val,hxB⟩ hxA
  obtain ⟨g,hg,hz,hp⟩ := basic_boundary hx q Q.val hxq
  obtain ⟨n,hn⟩ := clear_poles (V := X.S.basicOpen q) (W := A) D 0 u⁻¹ g
    (inv_ne_zero hu) hg (fun P h => by simp [he P (hqb h),ord])
    (fun P h => by simp [hz P h]) (fun P h h' => by
      rw [Finsupp.zero_apply,add_zero]
      exact_mod_cast hp P h h')
  refine ⟨_,mul_ne_zero (inv_ne_zero hu) (pow_ne_zero n hg),.inr fun P h => ?_,?_⟩
  · have h' := hn P h
    obtain ⟨m,hm⟩ := hd P
    simp only [smul_zero,add_zero,hm,Nat.cast_one,one_mul,Int.floor_intCast] at h' ⊢
    exact_mod_cast h'
  · have e : Scheme.ord g Q.val = 0 := hz Q hxq
    rw [hq,Int.floor_intCast,ord,Scheme.ord_mul (inv_ne_zero hu) (pow_ne_zero _ hg),
      Scheme.ord_inv,Scheme.ord_pow,e]
    simp [ord]

namespace Projection

variable (a : Projection X P)

def Relates (K : Divisor P) (D : Divisor X) (b : X.F) : Prop :=
  b ≠ 0 ∧ ∀ Q : Prime X, ∀ t : P.F, t ≠ 0 → K (a.image Q) = (ord (a.image Q) t : ℝ) →
    D Q = (ord Q (a.i t * b) : ℝ)

theorem make {K : Divisor P} (hK : IntegralDiv K) {b : X.F} (hb : b ≠ 0) :
    ∃ D, IntegralDiv D ∧ a.Relates K D b := by
  choose t ht he using frame (normal_smooth a.smooth) hK
  let g := fun Q : Prime X => (ord Q (a.i (t (a.image Q))*b) : ℝ)
  have heq (Q : Prime X) (v : P.F) (hv : v ≠ 0)
      (ho : K (a.image Q) = (ord (a.image Q) v : ℝ)) :
      g Q = (ord Q (a.i v*b) : ℝ) := by
    obtain ⟨e,_,hm⟩ := ramification_index (normal_smooth a.smooth) a.normal
      (i := a.i) a.generic Q (a.image Q).property
    have eq : Scheme.ord (t (a.image Q)) (a.f Q.val) = Scheme.ord v (a.f Q.val) :=
      Int.cast_injective (α := ℝ) ((he (a.image Q)).symm.trans ho)
    unfold g ord
    rw [Scheme.ord_mul ((map_ne_zero a.i).mpr (ht _)) hb,Scheme.ord_mul ((map_ne_zero a.i).mpr hv) hb,
      hm _ (ht _),hm _ hv,eq]
  have hs : (Function.support g).Finite := by
    have := a.finite
    have hf := a.f.finite_preimage (K.support.finite_toSet.image (fun W => W.val))
    refine ((finiteOrderSupport b).union (hf.preimage (Subtype.val_injective
      (p := fun x : X.S => Order.coheight x = 1)).injOn)).subset ?_
    intro Q h
    by_cases ho : ord Q b = 0
    · refine Or.inr ⟨a.image Q,Finsupp.mem_support_iff.mpr ?_,rfl⟩
      intro hz
      apply h
      rw [heq Q 1 one_ne_zero (by simp [ord,hz]),map_one,one_mul,ho,Int.cast_zero]
    · exact .inl ho
  exact ⟨Finsupp.ofSupportFinite g hs,fun Q => ⟨_,rfl⟩,hb,heq⟩

theorem determines {D E : Divisor X} (hd : IntegralDiv D) (he : IntegralDiv E)
    (h : ∀ V : P.S.Opens, Nonempty V → ∀ z : X.F,
      IsSection D (a.f ⁻¹ᵁ V) 1 z ↔ IsSection E (a.f ⁻¹ᵁ V) 1 z) : D = E := by
  ext Q
  obtain ⟨V,hv,hw,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (a.f Q.val))
  have := a.finite
  have hu := hv.preimage a.f
  have hm : Q.val ∈ a.f ⁻¹ᵁ V := hw
  obtain ⟨z,hz,hs,ho⟩ := attains a.normal hd Q hu hm
  obtain ⟨t,ht,hs',ho'⟩ := attains a.normal he Q hu hm
  have hi := h V ⟨⟨_,hw⟩⟩
  have h₁ := ((hi z).mp hs |>.resolve_left hz) Q hm
  have h₂ := ((hi t).mpr hs' |>.resolve_left ht) Q hm
  obtain ⟨m,hm'⟩ := hd Q
  obtain ⟨n,hn⟩ := he Q
  simp only [Nat.cast_one,one_mul,hm',hn,Int.floor_intCast] at h₁ h₂ ho ho' ⊢
  exact congrArg Int.cast (show m = n by omega)

end Projection

end BCHM.Session1.Duality
end
