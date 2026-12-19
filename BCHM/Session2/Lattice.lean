module

public import BCHM.Session2.LocalOrders
import BCHM.Divisors
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Stalk and twist operations for lattices in rational vector spaces. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison
variable {k : Type u} [Field k] {X : Variety k} {r : ℕ} {x : X.S}
    {D H : Divisor X} {t a : X.F} {v w : Fin r → X.F}

namespace Lattice

abbrev ringAt (x : X.S) : Subring X.F :=
  (algebraMap (X.S.presheaf.stalk x) X.S.functionField).range

variable (M : Lattice X r)

theorem zero (x : X.S) : 0 ∈ M.stalk x := by
  obtain ⟨U,m,b,hx,hb⟩ := M.finite x
  exact (hb x hx _).mpr ⟨fun _ => 0,fun _ => (ringAt x).zero_mem,by simp⟩

theorem add (hv : v ∈ M.stalk x) (hw : w ∈ M.stalk x) : v+w ∈ M.stalk x := by
  obtain ⟨U,m,b,hx,hb⟩ := M.finite x
  obtain ⟨c,hc,rfl⟩ := (hb x hx _).mp hv
  obtain ⟨d,hd,rfl⟩ := (hb x hx _).mp hw
  exact (hb x hx _).mpr ⟨fun i => c i+d i,fun i => (ringAt x).add_mem (hc i) (hd i),
    by simp only [add_smul,Finset.sum_add_distrib]⟩

theorem mul (ha : Reg x a) (hv : v ∈ M.stalk x) : a • v ∈ M.stalk x := by
  obtain ⟨U,m,b,hx,hb⟩ := M.finite x
  obtain ⟨c,hc,rfl⟩ := (hb x hx _).mp hv
  exact (hb x hx _).mpr ⟨fun i => a*c i,fun i => (ringAt x).mul_mem ha (hc i),
    by simp only [Finset.smul_sum,smul_smul]⟩

theorem sub (hv : v ∈ M.stalk x) (hw : w ∈ M.stalk x) : v-w ∈ M.stalk x := by
  simpa only [sub_eq_add_neg,neg_one_smul] using M.add hv
    (M.mul (a := -1) ((ringAt x).neg_mem (ringAt x).one_mem) hw)

theorem sum {ι : Type*} (s : Finset ι) {f : ι → Fin r → X.F}
    (hf : ∀ i, f i ∈ M.stalk x) : ∑ i ∈ s, f i ∈ M.stalk x := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact M.zero _
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact M.add (hf i) ih

theorem near {v : Fin r → X.F} (hv : v ∈ M.stalk x) :
    ∃ U : X.S.Opens, x ∈ U ∧ ∀ y ∈ U, v ∈ M.stalk y := by
  obtain ⟨U,m,b,hx,hb⟩ := M.finite x
  obtain ⟨c,hc,rfl⟩ := (hb x hx _).mp hv
  have hex (i : Fin m) : ∃ V : X.S.Opens, x ∈ V ∧ ∀ y ∈ V, Reg y (c i) := by
    obtain ⟨z,hz⟩ := hc i
    obtain ⟨V,hv,f,hf⟩ := X.S.presheaf.exists_germ_eq z
    have : Nonempty V := ⟨⟨x,hv⟩⟩
    rw [← hf,X.S.algebraMap_germ_eq_germToFunctionField hv] at hz
    exact ⟨V,hv,fun y hy => ⟨_,(X.S.algebraMap_germ_eq_germToFunctionField hy f).trans hz⟩⟩
  choose V hV hc' using hex
  let W : X.S.Opens := ⟨⋂ i, (V i : Set X.S),isOpen_iInter_of_finite (fun i => (V i).isOpen)⟩
  exact ⟨U ⊓ W,⟨hx,Set.mem_iInter.mpr hV⟩,fun y hy => (hb y hy.1 _).mpr
    ⟨c,fun i => hc' i y (Set.mem_iInter.mp hy.2 i),rfl⟩⟩

theorem localOfReg (h : Reg x a) : Local 0 x a := by
  obtain ⟨u,rfl⟩ := h
  exact .inr fun P hp => by
    rw [Finsupp.zero_apply,add_zero]
    exact (Modification.identity X).pull_germ_nonneg P hp u

theorem invertLocal (he : LocalEquation D x t) : Local D x t⁻¹ := by
  obtain ⟨V,hv,_,hf⟩ := he
  exact .inr fun P hp => by simp [ord,hf P (hp.mem_open V.isOpen hv)]

theorem eqn_ne (he : LocalEquation D x t) : t ≠ 0 := by
  obtain ⟨_,_,h,_⟩ := he
  exact h

theorem localEqn (hx : IsNormal X.S) (he : LocalEquation D x t) :
    Local D x a ↔ Reg x (t*a) := by
  constructor
  · intro ha
    rw [mul_comm]
    exact regFromEquation hx ha t he
  · intro ha
    simpa only [add_zero,inv_mul_cancel_left₀ (eqn_ne he)] using
      localMul (invertLocal he) (localOfReg ha)

theorem twist_iff (hx : IsNormal X.S) (he : LocalEquation D x t) :
    Twist M D x v ↔ t • v ∈ M.stalk x := by
  constructor
  · rintro ⟨m,a,b,h,rfl⟩
    rw [Finset.smul_sum]
    apply M.sum
    intro i
    rw [smul_smul]
    exact M.mul ((localEqn hx he).mp (h i).1) (h i).2
  · intro hv
    exact ⟨1,fun _ => t⁻¹,fun _ => t • v,fun _ => ⟨invertLocal he,hv⟩,
      by simp [inv_smul_smul₀ (eqn_ne he)]⟩

theorem eqnAdd {u : X.F} (he : LocalEquation D x t) (hf : LocalEquation H x u) :
    LocalEquation (D+H) x (t*u) := by
  obtain ⟨V,hv,ht,hv'⟩ := he
  obtain ⟨W,hw,hu,hw'⟩ := hf
  refine ⟨V ⊓ W,⟨hv,hw⟩,mul_ne_zero ht hu,fun P hp => ?_⟩
  rw [Finsupp.add_apply,hv' P hp.1,hw' P hp.2,ord,ord,ord,Scheme.ord_mul ht hu,Int.cast_add]

theorem eqnPow (he : LocalEquation D x t) (m : ℕ) :
    LocalEquation (m • D) x (t^m) := by
  obtain ⟨V,hv,ht,hv'⟩ := he
  refine ⟨V,hv,pow_ne_zero _ ht,fun P hp => ?_⟩
  simp only [Finsupp.smul_apply,nsmul_eq_mul,hv' P hp,ord,Scheme.ord_pow,Int.cast_mul,Int.cast_natCast]

theorem eqnGen (he : GeneratesAt D 1 t x) : LocalEquation D x t⁻¹ := by
  obtain ⟨ht,V,hv,h⟩ := he
  refine ⟨V,hv,inv_ne_zero ht,fun P hp => ?_⟩
  have h' := h P hp
  rw [Nat.cast_one,one_mul] at h'
  rw [ord,Scheme.ord_inv,Int.cast_neg]
  exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans h')

theorem eqnAt (hc : Cartier D) (x : X.S) : ∃ t, LocalEquation D x t := by
  obtain ⟨V,t,hv,ht,h⟩ := hc x
  exact ⟨t,V,hv,ht,h⟩

def twist (hx : IsNormal X.S) (D : Divisor X) (hc : Cartier D) : Lattice X r where
  stalk x := {v | Twist M D x v}
  finite := by
    intro x
    obtain ⟨V,t,hv,ht,h⟩ := hc x
    obtain ⟨U,m,b,hu,hb⟩ := M.finite x
    refine ⟨U ⊓ V,m,fun i => t⁻¹ • b i,⟨hu,hv⟩,fun y hy z => ?_⟩
    have he : LocalEquation D y t := ⟨V,hy.2,ht,h⟩
    change Twist M D y z ↔ _
    rw [M.twist_iff hx he,hb y hy.1]
    constructor
    · rintro ⟨c,hc,hz⟩
      refine ⟨c,hc,?_⟩
      rw [← inv_smul_smul₀ ht z,hz,Finset.smul_sum]
      exact Finset.sum_congr rfl (fun _ _ => smul_comm _ _ _)
    · rintro ⟨c,hc,rfl⟩
      refine ⟨c,hc,?_⟩
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [smul_comm t (c i),smul_inv_smul₀ ht]

theorem twist_add (hx : IsNormal X.S) (hc : Cartier D) (hh : Cartier H) :
    Twist M (D+H) x v ↔ Twist (M.twist hx D hc) H x v := by
  obtain ⟨t,ht⟩ := eqnAt hc x
  obtain ⟨u,hu⟩ := eqnAt hh x
  rw [M.twist_iff hx (eqnAdd ht hu),(M.twist hx D hc).twist_iff hx hu]
  change _ ↔ Twist M D x (u • v)
  rw [M.twist_iff hx ht,smul_smul]

end Lattice
end BCHM.Comparison
end
