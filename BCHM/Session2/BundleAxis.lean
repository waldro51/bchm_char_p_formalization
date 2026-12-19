module

public import BCHM.Session2.BundleVanish
import BCHM.Session2.Lattice
import BCHM.Session2.Primitive
import BCHM.Session2.LocalOrders
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Ring

/-! The prime at either end fills the entire complement of the other
chart. A polynomial with zero constant term is divisible by the
coordinate over the generic point of the base. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.BundleModel
open Lattice Primitive
variable {k : Type u} [Field k] {S Y : Variety k} {N : Divisor S}

theorem vanGerm (y : Y.S) (a : Y.S.presheaf.stalk y) :
    algebraMap _ Y.S.functionField a ∈ van y ↔ ¬IsUnit a := by
  constructor
  · rintro ⟨b,hb,he⟩
    have h : b = a := IsFractionRing.injective (Y.S.presheaf.stalk y) Y.S.functionField he
    exact (IsLocalRing.mem_maximalIdeal a).mp (h ▸ (show b ∈ IsLocalRing.maximalIdeal _ from hb))
  exact fun h => ⟨a,(IsLocalRing.mem_maximalIdeal a).mpr h,rfl⟩

structure Axis (B : Prebundle N) (σ : Bool) where
  P : Prime B.T
  center : B.π P.val = genericPoint S.S
  outside : P.val ∉ B.chart (!σ)
  pos : 0 < ord P (B.t σ)

namespace Axis
variable {B : Prebundle N} {σ : Bool} (A : Axis B σ)

theorem inside : A.P.val ∈ B.chart σ := B.covers σ A.outside

theorem scalar (c : S.F) : ord A.P (B.ι c) = 0 := by
  have h := nonnegative (B.regularBase A.center c) (P := A.P) (specializes_refl _)
  have h' := nonnegative (B.regularBase A.center c⁻¹) (P := A.P) (specializes_refl _)
  rw [map_inv₀,ord,Scheme.ord_inv] at h'
  unfold ord at h ⊢
  omega

theorem constantOnly {c : S.F} (h : B.ι c ∈ van A.P.val) : c = 0 := by
  by_contra hc
  have ht := (atPrime B.normal ((map_ne_zero _).mpr hc)).mp h
  rw [A.scalar] at ht
  omega

def openChart (B : Prebundle N) (σ : Bool) (V : S.S.affineOpens) :=
  B.chart σ ⊓ (B.π ⁻¹ᵁ V.val)

theorem mem (V : S.S.affineOpens) (hv : Nonempty V.val) :
    A.P.val ∈ openChart B σ V := by
  obtain ⟨y,hy⟩ := Classical.choice hv
  refine ⟨A.inside,?_⟩
  change B.π A.P.val ∈ V.val
  rw [A.center]
  exact (genericPoint_specializes y).mem_open V.val.isOpen hy

theorem constantTerm (hn : IsNormal S.S) (V : S.S.affineOpens) (hv : Nonempty V.val)
    (f : B.T.F) (hf : ∀ y ∈ openChart B σ V, Reg y f) :
    ∃ a : S.F, (∀ x ∈ V.val, Reg x a) ∧
      (∀ y : B.T.S, y ∉ B.chart (!σ) → B.π y ∈ V.val → f - B.ι a ∈ van y) ∧
      Reg A.P.val ((f-B.ι a) / B.t σ) := by
  obtain ⟨m,c,hc,he⟩ := B.polynomialOn σ V hv f (fun y hy h => hf y ⟨hy,h⟩)
  let z (j : Fin m) := if j.val = 0 then c j else 0
  let b (j : Fin m) := B.ι (c j) * B.t σ ^ j.val - B.ι (z j)
  have hh : f - B.ι (∑ j, z j) = ∑ j, b j := by
    rw [he,map_sum,← Finset.sum_sub_distrib]
  refine ⟨∑ j, z j,fun x hx => (ringAt x).sum_mem (fun j _ => ?_),?_,?_⟩
  · by_cases hj : j.val = 0
    · rw [show z j = c j from if_pos hj]
      apply regOfLocal hn
      simpa [hj] using hc j x hx
    · rw [show z j = 0 from if_neg hj]
      exact (ringAt x).zero_mem
  · intro y hy hy'
    rw [hh]
    apply (van y).sum_mem
    intro j _
    by_cases hj : j.val = 0
    · simp [b,z,hj]
    simpa [b,z,hj] using B.termVanish σ hn hy (Nat.pos_of_ne_zero hj) (hc j _ hy')
  rw [hh,Finset.sum_div]
  apply (ringAt A.P.val).sum_mem
  intro j _
  by_cases hj : j.val = 0
  · simp [b,z,hj]
  have hpow : B.t σ ∈ ringAt A.P.val :=
    regular ((atPrime B.normal (B.nz σ)).mpr A.pos)
  have heq : b j / B.t σ = B.ι (c j) * B.t σ ^ (j.val-1) := by
    unfold b z
    rw [if_neg hj,map_zero,sub_zero,div_eq_iff (B.nz σ),
      mul_assoc,← pow_succ,Nat.sub_add_cancel (Nat.pos_of_ne_zero hj)]
  rw [heq]
  exact (ringAt _).mul_mem (B.regularBase A.center _) ((ringAt _).pow_mem hpow _)

theorem sectionTerm (hn : IsNormal S.S) (V : S.S.affineOpens) (hv : Nonempty V.val)
    (s : Γ(B.T.S,openChart B σ V)) :
    ∃ a : S.F, (∀ x ∈ V.val, Reg x a) ∧
      (∀ y : B.T.S, y ∉ B.chart (!σ) → B.π y ∈ V.val →
        algebraMap _ B.T.S.functionField (B.T.S.presheaf.germ _ A.P.val (A.mem V hv) s) -
          B.ι a ∈ van y) ∧
      Reg A.P.val ((algebraMap _ B.T.S.functionField
        (B.T.S.presheaf.germ _ A.P.val (A.mem V hv) s) - B.ι a) / B.t σ) := by
  have : Nonempty (openChart B σ V) := ⟨⟨_,A.mem V hv⟩⟩
  rw [B.T.S.algebraMap_germ_eq_germToFunctionField (A.mem V hv)]
  exact A.constantTerm hn V hv _ fun y hy =>
    ⟨_,B.T.S.algebraMap_germ_eq_germToFunctionField hy s⟩

theorem locus (hn : IsNormal S.S) :
    A.P.locus = (B.chart (!σ) : Set B.T.S)ᶜ := by
  apply Set.Subset.antisymm
  · exact closure_minimal (Set.singleton_subset_iff.mpr A.outside) (B.chart (!σ)).isOpen.isClosed_compl
  intro y hy
  obtain ⟨U,hu,hyU,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (B.π y))
  let V : S.S.affineOpens := ⟨U,hu⟩
  have hv : Nonempty V.val := ⟨⟨_,hyU⟩⟩
  let W := openChart B σ V
  have hw : IsAffineOpen W := (B.signed σ V hv).1
  have hyW : y ∈ W := ⟨B.covers σ hy,hyU⟩
  have : Nonempty W := ⟨⟨_,hyW⟩⟩
  apply specializes_iff_mem_closure.mp
  apply specializes_iff_forall_open.mpr
  intro O ho h
  obtain ⟨s,hsub,hs⟩ := hw.exists_basicOpen_le (V := ⟨O,ho⟩) ⟨y,h⟩ hyW
  apply hsub
  rw [B.T.S.mem_basicOpen _ _ (A.mem V hv)]
  by_contra hnon
  have hvan := (vanGerm _ _).mpr hnon
  obtain ⟨a,_,ha,_⟩ := A.sectionTerm hn V hv s
  have hz : a = 0 := A.constantOnly (by
    simpa only [sub_sub_cancel] using sub_mem hvan (ha _ A.outside (A.mem V hv).2))
  have ht := ha y hy hyU
  rw [hz,map_zero,sub_zero,B.T.S.algebraMap_germ_eq_germToFunctionField (A.mem V hv),
    ← B.T.S.algebraMap_germ_eq_germToFunctionField hyW] at ht
  exact (vanGerm _ _).mp ht ((B.T.S.mem_basicOpen _ _ hyW).mp hs)

end Axis
end BCHM.Comparison.BundleModel
end
