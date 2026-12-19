module

public import BCHM.Session2.LatticeClear
import BCHM.Divisors
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Intersecting a coherent lattice with a rational linear subspace.
On a trivializing chart it is enough to take generators of the inverse
image of that subspace in the free module of coefficients. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Lattice
variable {k : Type u} [Field k] {X : Variety k} {r m d : ℕ}
    {x : X.S} {v : Fin r → X.F}

private theorem kernelFamily {R : Type u} [CommRing R] [IsNoetherianRing R]
    (φ : R →+* X.F) (b : Fin m → Fin r → X.F)
    (K : Submodule X.F (Fin r → X.F)) :
    ∃ (l : ℕ) (v : Fin l → Fin r → X.F),
      (∀ j, v j ∈ K ∧ ∃ a : Fin m → R, v j = ∑ i, φ (a i) • b i) ∧
      ∀ a : Fin m → R, (∑ i, φ (a i) • b i) ∈ K →
        ∃ c : Fin l → R, (∑ i, φ (a i) • b i) = ∑ j, φ (c j) • v j := by
  let f (a : Fin m → R) := ∑ i, φ (a i) • b i
  have hz : f 0 = 0 := by simp [f]
  have ha (a c) : f (a+c) = f a + f c := by
    simp only [f,Pi.add_apply,map_add,add_smul,Finset.sum_add_distrib]
  have hm (t : R) (a) : f (t • a) = φ t • f a := by
    simp only [f,Pi.smul_apply,smul_eq_mul,map_mul,Finset.smul_sum,smul_smul]
  let P : Submodule R (Fin m → R) := {
    carrier := {a | f a ∈ K}
    zero_mem' := by rw [Set.mem_ofPred_eq,hz]; exact K.zero_mem
    add_mem' := fun {a c} h h' => by rw [Set.mem_ofPred_eq,ha]; exact K.add_mem h h'
    smul_mem' := fun t a h => by rw [Set.mem_ofPred_eq,hm]; exact K.smul_mem _ h }
  obtain ⟨l,z,hz'⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian P)
  have hsum (a : Fin l → Fin m → R) (s : Finset (Fin l)) :
      f (∑ i ∈ s, a i) = ∑ i ∈ s, f (a i) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty,hz]
    | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,ha,ih]
  refine ⟨l,fun j => f (z j),fun j => ⟨?_,z j,rfl⟩,fun a h => ?_⟩
  · change z j ∈ P
    rw [← hz']
    exact Submodule.subset_span (Set.mem_range_self _)
  · obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp
      (show a ∈ Submodule.span R (Set.range z) from hz'.symm ▸ (show a ∈ P from h))
    exact ⟨c,by change f a = _; rw [← hc,hsum]; simp only [hm]⟩

variable (M : Lattice X r)

def cut (K : Submodule X.F (Fin r → X.F)) : Lattice X r where
  stalk y := M.stalk y ∩ (K : Set (Fin r → X.F))
  finite := by
    intro x
    obtain ⟨V,m,b,hV,hb⟩ := M.finite x
    obtain ⟨W,hW,hx,hsub⟩ := exists_isAffineOpen_mem_and_subset hV
    have : Nonempty W := ⟨⟨x,hx⟩⟩
    let φ := (X.S.germToFunctionField W).hom
    have : IsNoetherianRing Γ(X.S,W) :=
      IsLocallyNoetherian.component_noetherian (⟨W,hW⟩ : X.S.affineOpens)
    obtain ⟨l,v,hv,ha⟩ := kernelFamily φ b K
    refine ⟨W,l,v,hx,fun y hy z => ?_⟩
    constructor
    · rintro ⟨hz,hk⟩
      obtain ⟨c,hc,he⟩ := (hb y (hsub hy) z).mp hz
      obtain ⟨s,hs,hs'⟩ := clearTuple hW hy c hc
      choose a h using hs'
      have hmul : φ s • z = ∑ i, φ (a i) • b i := by
        rw [he,Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [smul_smul,h]
      have hs0 : φ s ≠ 0 := by
        change X.S.germToFunctionField W s ≠ 0
        rw [← X.S.algebraMap_germ_eq_germToFunctionField hy]
        exact Scheme.algebraMap_functionField_ne_zero ((X.S.mem_basicOpen s y hy).mp hs).ne_zero
      obtain ⟨d,hd⟩ := ha a (hmul ▸ K.smul_mem (φ s) hk)
      refine ⟨fun j => (φ s)⁻¹ * φ (d j),fun j =>
        (ringAt y).mul_mem (regInv hs) (regSection hy _),?_⟩
      rw [← inv_smul_smul₀ hs0 z,hmul,hd,Finset.smul_sum]
      simp only [smul_smul]
    · rintro ⟨c,hc,rfl⟩
      refine ⟨M.sum _ (fun j => M.mul (hc j) ?_), K.sum_mem (fun j _ => K.smul_mem _ (hv j).1)⟩
      obtain ⟨a,ha'⟩ := (hv j).2
      exact (hb y (hsub hy) _).mpr ⟨fun i => φ (a i),fun i => regSection hy _,ha'⟩

theorem cut_twist (hx : IsNormal X.S) (K : Submodule X.F (Fin r → X.F))
    {D : Divisor X} (hc : Cartier D) :
    Twist (M.cut K) D x v ↔ Twist M D x v ∧ v ∈ K := by
  obtain ⟨t,ht⟩ := eqnAt hc x
  rw [(M.cut K).twist_iff hx ht,M.twist_iff hx ht]
  refine ⟨fun h => ⟨h.1,?_⟩,fun h => ⟨h.1,K.smul_mem _ h.2⟩⟩
  simpa only [inv_smul_smul₀ (eqn_ne ht)] using K.smul_mem t⁻¹ (show t • v ∈ K from h.2)

/-- Lift a rational vector through a fixed linear map by vanishing for its
kernel, with both lattices twisted by the same Cartier divisor. -/
theorem lift (hx : IsNormal X.S) {D : Divisor X} (hc : Cartier D)
    (τ : (Fin r → X.F) →ₗ[X.F] (Fin d → X.F)) (hz : H1Zero (M.cut (LinearMap.ker τ)) D)
    (f : Fin d → X.F) (hl : ∀ x, ∃ z, Twist M D x z ∧ τ z = f) :
    ∃ z, (∀ y, Twist M D y z) ∧ τ z = f := by
  let N := M.twist hx D hc
  have h (x : X.S) : ∃ (U : X.S.affineOpens) (z : Fin r → X.F), x ∈ U.val ∧
      (∀ y ∈ U.val, z ∈ N.stalk y) ∧ τ z = f := by
    obtain ⟨z,hz',he⟩ := hl x
    obtain ⟨V,hv,hV⟩ := N.near (x := x) (v := z) hz'
    obtain ⟨U,hU,hu,hsub⟩ := exists_isAffineOpen_mem_and_subset hv
    exact ⟨⟨U,hU⟩,z,hu,fun y hy => hV y (hsub hy),he⟩
  choose U z hu hv he using h
  have := X.compact
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover
    (fun y => ((U y).val : Set X.S)) (fun y => (U y).val.isOpen)
    (fun y _ => Set.mem_iUnion.mpr ⟨y,hu y⟩)
  let e := (Fintype.equivFin s).symm
  let V (i) := U (e i).val
  let a (i) := z (e i).val
  have hcov (x : X.S) : ∃ i, x ∈ (V i).val := by
    obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact ⟨e.symm ⟨y,hy⟩,by simpa [V]⟩
  have ha (i) (x : X.S) (h : x ∈ (V i).val) : a i ∈ N.stalk x := hv _ _ h
  have hτ (i) : τ (a i) = f := he _
  obtain ⟨b,hb,heq⟩ := hz _ V (fun _ => ⟨⟨_,hu _⟩⟩) hcov (fun i j => a j - a i)
    (fun i j x hi hj => (M.cut_twist hx _ hc).mpr
      ⟨N.sub (ha j x hj) (ha i x hi),LinearMap.mem_ker.mpr (by rw [map_sub,hτ,hτ,sub_self])⟩)
    (fun _ _ _ => by abel)
  obtain ⟨i,hi⟩ := hcov (genericPoint X.S)
  refine ⟨a i - b i,fun x => ?_,?_⟩
  · obtain ⟨j,hj⟩ := hcov x
    rw [show a i - b i = a j - b j by
      have h' := heq i j
      change a j - a i = b j - b i at h'
      calc
        _ = a j - b j - (a j - a i) + (b j - b i) := by abel
        _ = _ := by rw [h']; abel]
    exact N.sub (ha _ _ hj) ((M.cut_twist hx _ hc).mp (hb j x hj)).1
  · rw [map_sub,hτ,LinearMap.mem_ker.mp ((M.cut_twist hx _ hc).mp (hb i _ hi)).2,sub_zero]

end BCHM.Comparison.Lattice
end
