module

public import BCHM.Session2.LatticeClear
public import BCHM.Session2.TraceSheaf
import BCHM.Session5.SectionCharts
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Divisorial lattices, including non-Cartier residue degrees. On an
affine open, one common denominator embeds the sections into an ideal.
Localization of its generators is checked by clearing a basic open. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison
open Frobenius
variable {k : Type u} [Field k] {X : Variety k} {x : X.S} {D H : Divisor X} {b t : X.F}

theorem localAdd (hx : IsNormal X.S) {a : X.F} (ha : Local D x a) (hb : Local D x b) :
    Local D x (a+b) := by
  have hn : Local D x (-b) := by simpa [Local,ord] using hb
  simpa only [sub_neg_eq_add] using localSub hx ha hn

theorem localSum (hx : IsNormal X.S) {ι : Type*} (s : Finset ι) (f : ι → X.F)
    (h : ∀ i, Local D x (f i)) : Local D x (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => exact .inl Finset.sum_empty
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact localAdd hx (h _) ih

theorem localShift (he : LocalEquation H x t) : Local (D+H) x b ↔ Local D x (t*b) := by
  have ht : Local (-H) x t := by
    obtain ⟨V,hv,_,h⟩ := he
    exact .inr fun P hp => by simp [h P (hp.mem_open V.isOpen hv)]
  constructor
  · intro hb
    simpa only [add_comm D H,neg_add_cancel_left] using localMul ht hb
  · intro hb
    simpa only [add_comm H D,inv_mul_cancel_left₀ (Lattice.eqn_ne he)] using
      localMul (Lattice.invertLocal he) hb

namespace Lattice

theorem localFamily (hx : IsNormal X.S) (D : Divisor X) {U : X.S.Opens} [Nonempty U]
    (hu : IsAffineOpen U) :
    ∃ (m : ℕ) (v : Fin m → X.F), (∀ i, On D U (v i)) ∧
    ∀ x ∈ U, ∀ z, Local D x z → ∃ c : Fin m → X.F, (∀ i, Reg x (c i)) ∧
      z = ∑ i, c i * v i := by
  obtain ⟨t,ht,ht'⟩ := Residues.clearDivisor hx hu D 1
  have : IsNoetherianRing Γ(X.S,U) := IsLocallyNoetherian.component_noetherian ⟨U,hu⟩
  let φ := X.S.germToFunctionField U
  let I : Ideal Γ(X.S,U) := {
    carrier := {f | On D U (φ f/t)}
    zero_mem' := fun _ _ => .inl (by simp)
    add_mem' := fun {f g} hf hg y hy => by
      rw [map_add,add_div]; exact localAdd hx (hf y hy) (hg y hy)
    smul_mem' := fun s f hf y hy => by
      rw [smul_eq_mul,map_mul,mul_div_assoc]
      simpa using localMul (onSection s y hy) (hf y hy) }
  obtain ⟨m,v,hv⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian I)
  refine ⟨m,fun i => φ (v i)/t,fun i => ?_,fun x hx' z hz => ?_⟩
  · change v i ∈ I
    rw [← hv]
    exact Submodule.subset_span (Set.mem_range_self i)
  obtain ⟨V,hxV,hV⟩ := onNear hz
  obtain ⟨f,hle,hf⟩ := hu.exists_basicOpen_le (V := V) ⟨x,hxV⟩ hx'
  have hf0 : f ≠ 0 := fun h => by simp [h] at hf
  obtain ⟨n,hn⟩ := clearInput hx one_pos f hf0 (D := D) (b := z) (fun y hy => hV y (hle hy))
  rw [pow_one] at hn
  let s := φ f ^ n
  have hs : s ≠ 0 := pow_ne_zero _ ((map_ne_zero_iff _
    (X.S.germToFunctionField_injective U)).mpr hf0)
  have hreg : On 0 U (s*z*t) := by
    by_cases h0 : s*z = 0
    · exact fun _ _ => .inl (by rw [h0,zero_mul])
    apply onOfOrd
    intro P hp
    have h := (hn _ hp).resolve_left h0 P (specializes_refl _)
    have h' := ht' P hp
    simp only [Nat.cast_one,one_mul] at h'
    rw [Finsupp.zero_apply,add_zero,ord,Scheme.ord_mul h0 ht,Int.cast_nonneg_iff]
    apply neg_le_iff_add_nonneg'.mp
    exact (show -(ord P (s*z)) ≤ ord P t by
      apply le_trans _ h'
      rw [Int.le_floor,Int.cast_neg]
      exact neg_le_iff_add_nonneg'.mpr h)
  obtain ⟨a,ha⟩ := onRegular hx hreg
  have hi : a ∈ I := by
    change On D U (X.S.germToFunctionField U a/t)
    rw [ha,mul_div_cancel_right₀ _ ht]
    exact hn
  rw [← hv] at hi
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hi
  have hs' : Reg x s⁻¹ := by
    dsimp only [s]
    rw [← inv_pow]
    exact (ringAt x).pow_mem (regInv hf) _
  refine ⟨fun i => s⁻¹*φ (c i),fun i => (ringAt x).mul_mem hs' (regSection hx' _),?_⟩
  calc
    z = s⁻¹ * (φ a/t) := by rw [ha,mul_div_cancel_right₀ _ ht,inv_mul_cancel_left₀ hs]
    _ = _ := by
      rw [← hc,map_sum,Finset.sum_div,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul,map_mul,mul_div_assoc,mul_assoc]

def divisorial (hx : IsNormal X.S) (D : Divisor X) : Lattice X 1 where
  stalk y := {z | Local D y (z 0)}
  finite := by
    intro x
    obtain ⟨U,hu,hx',_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
    have : Nonempty U := ⟨⟨x,hx'⟩⟩
    obtain ⟨m,b,hb,h⟩ := localFamily hx D hu
    refine ⟨U,m,fun i _ => b i,hx',fun y hy z => ?_⟩
    constructor
    · intro hz
      obtain ⟨c,hc,he⟩ := h _ hy _ hz
      refine ⟨c,hc,?_⟩
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using he
    · rintro ⟨c,hc,rfl⟩
      change Local D y ((∑ i, c i • (fun _ : Fin 1 => b i)) 0)
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      apply localSum hx
      intro i
      simpa using localMul (localOfReg (hc i)) (hb i y hy)

theorem divisorial_twist (hx : IsNormal X.S) (hc : Cartier H) (v : Fin 1 → X.F) :
    Twist (divisorial hx D) H x v ↔ Local (D+H) x (v 0) := by
  obtain ⟨t,ht⟩ := eqnAt hc x
  rw [twist_iff _ hx ht,localShift ht]
  rfl

end Lattice
end BCHM.Comparison
end
