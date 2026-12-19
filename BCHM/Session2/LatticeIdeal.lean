module

public import BCHM.Session2.Lattice
import BCHM.Session2.ResolutionTransport
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Finiteness.Defs

/-! Ideals as rank one rational lattices. All coefficients are taken in
the local ring inside the function field. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison
variable {k : Type u} [Field k] {X : Variety k} {I : X.S.IdealSheafData}
    {x : X.S} {D : Divisor X} {s t : X.F}

theorem InIdeal.reg (hs : InIdeal I x s) : Reg x s := by
  obtain ⟨U,h,f,_,rfl⟩ := hs
  exact ⟨_,rfl⟩

private theorem germShrink (I : X.S.IdealSheafData) {U V : X.S.affineOpens}
    (hle : V.val ≤ U.val) (hx : x ∈ V.val) (f : Γ(X.S,U.val)) (hf : f ∈ I.ideal U) :
    ∃ b ∈ I.ideal V, X.S.presheaf.germ V.val x hx b =
      X.S.presheaf.germ U.val x (hle hx) f := by
  refine ⟨X.S.presheaf.map (homOfLE hle).op f,?_,X.S.presheaf.germ_res_apply _ _ _ _⟩
  rw [← I.map_ideal hle]
  exact Ideal.mem_map_of_mem _ hf

theorem InIdeal.add (hs : InIdeal I x s) (ht : InIdeal I x t) : InIdeal I x (s+t) := by
  obtain ⟨U,hu,f,hf,rfl⟩ := hs
  obtain ⟨V,hv,g,hg,rfl⟩ := ht
  obtain ⟨W,hw,hx,h⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ U.val ⊓ V.val from ⟨hu,hv⟩)
  obtain ⟨a,ha,he⟩ := germShrink I (V := ⟨W,hw⟩) (fun _ hy => (h hy).1) hx f hf
  obtain ⟨b,hb,he'⟩ := germShrink I (V := ⟨W,hw⟩) (fun _ hy => (h hy).2) hx g hg
  exact ⟨⟨W,hw⟩,hx,a+b,(I.ideal _).add_mem ha hb,by rw [map_add,he,he',map_add]⟩

theorem InIdeal.mul (hs : InIdeal I x s) (ht : Reg x t) : InIdeal I x (t*s) := by
  obtain ⟨U,hu,f,hf,rfl⟩ := hs
  obtain ⟨v,rfl⟩ := ht
  obtain ⟨V,hv,g,rfl⟩ := X.S.presheaf.exists_germ_eq v
  obtain ⟨W,hw,hx,h⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ U.val ⊓ V from ⟨hu,hv⟩)
  obtain ⟨a,ha,he⟩ := germShrink I (V := ⟨W,hw⟩) (fun _ hy => (h hy).1) hx f hf
  let j : W ⟶ V := homOfLE (fun _ hy => (h hy).2)
  refine ⟨⟨W,hw⟩,hx,X.S.presheaf.map j.op g*a,(I.ideal _).mul_mem_left _ ha,?_⟩
  rw [map_mul,he,X.S.presheaf.germ_res_apply,map_mul]

theorem idealSum {m : ℕ} {a : Fin m → X.F} (ha : ∀ i, InIdeal I x (a i)) :
    InIdeal I x (∑ i, a i) := by
  suffices ∀ J : Finset (Fin m), InIdeal I x (∑ i ∈ J, a i) from this _
  intro J
  induction J using Finset.induction_on with
  | empty =>
    obtain ⟨W,hw,hx,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
    exact ⟨⟨W,hw⟩,hx,0,(I.ideal _).zero_mem,by simp⟩
  | @insert i J hi ih => rw [Finset.sum_insert hi]; exact (ha i).add ih

namespace Lattice

theorem product_iff (hx : IsNormal X.S) (he : LocalEquation D x t) :
    ProductAt I D x s ↔ InIdeal I x (t*s) := by
  constructor
  · rintro ⟨r,a,b,h,rfl⟩
    rw [Finset.mul_sum]
    apply idealSum
    intro i
    rw [mul_comm (a i),← mul_assoc]
    exact (h i).1.mul ((localEqn hx he).mp (h i).2)
  · intro h
    refine ⟨1,fun _ => t*s,fun _ => t⁻¹,fun _ => ⟨h,invertLocal he⟩,?_⟩
    rw [Fin.sum_univ_one,mul_comm,inv_mul_cancel_left₀ (eqn_ne he)]

def ideal (I : X.S.IdealSheafData) : Lattice X 1 where
  stalk y := {v | InIdeal I y (v 0)}
  finite := by
    intro x
    obtain ⟨W,hw,hx,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
    let W' : X.S.affineOpens := ⟨W,hw⟩
    have : Nonempty W := ⟨⟨x,hx⟩⟩
    have : IsNoetherianRing Γ(X.S,W) := IsLocallyNoetherian.component_noetherian W'
    obtain ⟨l,f,he⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
      (IsNoetherian.noetherian (I.ideal W'))
    let b (i : Fin l) := X.S.germToFunctionField W (f i)
    have h (i : Fin l) : f i ∈ I.ideal W' := by
      rw [← he]
      exact Submodule.subset_span (Set.mem_range_self i)
    refine ⟨W,l,fun i _ => b i,hx,fun y hy v => ?_⟩
    constructor
    · rintro ⟨U,hu,g,hg,hv⟩
      let φ := (X.S.presheaf.germ W y hy).hom
      have hm : X.S.presheaf.germ U.val y hu g ∈ (I.ideal W').map φ := by
        rw [← Resolution.ideal_germ I y U W' hu hy]
        exact Ideal.mem_map_of_mem _ hg
      rw [← he,Ideal.map_span,← Set.range_comp] at hm
      obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hm
      refine ⟨fun i => algebraMap (X.S.presheaf.stalk y) X.S.functionField (c i),
        fun _ => ⟨_,rfl⟩,?_⟩
      funext j
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      rw [← hv,← hc,map_sum,Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_eq_mul,map_mul,Pi.smul_apply,smul_eq_mul]
      exact congrArg (_ * ·) (X.S.algebraMap_germ_eq_germToFunctionField hy (f i))
    · rintro ⟨c,hc,rfl⟩
      change InIdeal I y ((∑ i, c i • (fun _ : Fin 1 => b i)) 0)
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      apply idealSum
      intro i
      exact InIdeal.mul ⟨W',hy,f i,h i,X.S.algebraMap_germ_eq_germToFunctionField hy _⟩ (hc i)

theorem ideal_twist (hx : IsNormal X.S) (hd : Cartier D) (v : Fin 1 → X.F) :
    Twist (ideal I) D x v ↔ ProductAt I D x (v 0) := by
  obtain ⟨t,ht⟩ := eqnAt hd x
  rw [twist_iff _ hx ht,product_iff hx ht]
  rfl

theorem generateIdeal (hx : IsNormal X.S) (hd : Cartier D)
    (hg : TwistedGeneration (ideal I) D) : GeneratedProduct I D := by
  intro x s hs
  obtain ⟨m,a,b,h,hb⟩ := hg x (fun _ => s) ((ideal_twist hx hd _).mpr hs)
  refine ⟨m,a,fun i => b i 0,fun i => ⟨(h i).1,fun y =>
    (ideal_twist hx hd _).mp ((h i).2 y)⟩,?_⟩
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun hb 0

end Lattice
end BCHM.Comparison
end
