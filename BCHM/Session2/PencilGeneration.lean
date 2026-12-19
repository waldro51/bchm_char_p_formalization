module
import BCHM.Session1.FrameRelations
public import BCHM.Session2.PencilTranscendence
public import BCHM.Session2.PencilTerm
import BCHM.Session2.Residues
import BCHM.Session1.Restriction
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith

/-! Divide a weighted expansion by a pure power of the first parameter.
All terms of higher weight restrict to zero. The surviving powers of the
primitive monomial belong to any subfield containing the coordinate and
the coefficient field. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.PencilExpansion
open Primitive
variable {k : Type u} [Field k] {X W Y : Variety k} {D : TwoFloors X W}
  {C : Crossing D} {G : Cut C} {J : PencilWeights C} {B : Pencil J}
  {ν : Normalization B.E Y}

namespace Root
variable (L : Root G B ν) {K : Subfield Y.F}

def Inside (ν : Normalization B.E Y) (K : Subfield Y.F) (f : B.Y.F) :=
  ∃ s, RestrictsFunction ν.ι f s ∧ s ∈ K

theorem zero : Inside ν K 0 :=
  ⟨0,⟨0,map_zero _,map_zero (ν.ι.stalkMap _).hom⟩,K.zero_mem⟩

theorem sumInside {ι : Type*} (s : Finset ι) {v : ι → B.Y.F}
    (h : ∀ i, Inside ν K (v i)) : Inside ν K (∑ i ∈ s, v i) := by
  choose u hu hm using h
  exact ⟨_,restrictSum s hu,K.sum_mem (fun i _ => hm i)⟩

theorem termInside (A : Data B) (hc : ∀ a, L.ι a ∈ K) (ht : L.t ∈ K)
    {f : X.F} {s : G.G.F} (hf : G.reduces f s) {i j l : ℕ}
    (hl : J.a*i+J.b*j < J.a*l → f = 0) :
    Inside ν K (B.r.pull f * (term B i j / term B l 0)) := by
  rcases lt_trichotomy (J.a*i+J.b*j) (J.a*l) with h|h|h
  · rw [hl h,map_zero,zero_mul]
    exact zero
  · obtain ⟨z,h₁,h₂⟩ := index (i := i) (j := j) (l := l) (r := 0) J (by simpa using h)
    have he : term B i j / term B l 0 = (variableOn B)^z := by
      rw [variableOn,map_div₀,map_pow,map_pow]
      exact quotient ((map_ne_zero _).mpr C.divt.1) ((map_ne_zero _).mpr C.divu.1) h₁ h₂
    rw [he]
    have hr : RestrictsFunction ν.ι (variableOn B ^ z) (L.t ^ z) := by
      cases z with
      | ofNat m => simpa using restrictPow L.root m
      | negSucc m => simpa only [zpow_negSucc] using
          Session1.restrict_inv (restrictPow L.root (m+1)) (pow_ne_zero _ L.nz)
    exact ⟨_,restrictMul (L.res hf) hr,K.mul_mem (hc _) (K.zpow_mem ht _)⟩
  have hr : RestrictsFunction ν.ι (term B i j / term B l 0) 0 := by
    apply (restrictZeroIff B.gx.1 ν (div_ne_zero (term_ne B i j) (term_ne B l 0))).mpr
    rw [ord,Scheme.ord_div _ (term_ne B i j) (term_ne B l 0)]
    change 1 ≤ ord B.E (term B i j) - ord B.E (term B l 0)
    rw [termE A,termE A,mul_zero,add_zero]
    omega
  exact ⟨_,restrictMul (L.res hf) hr,by simp⟩

theorem inside (hb : B.Properties) (hc : ∀ a, L.ι a ∈ K) (ht : L.t ∈ K)
    {f : X.F} (hf : Reg C.x f) (l : ℕ) (ho : ((J.a*l : ℕ):ℤ) ≤ ord B.E (B.r.pull f)) :
    Inside ν K (B.r.pull f / term B l 0) := by
  obtain ⟨A⟩ := data B hb
  obtain ⟨_,N,w,_,hw,he⟩ := expand B hb G hf _ ho
  rw [he,map_sum,Finset.sum_div]
  refine sumInside _ fun i => ?_
  rw [map_sum,Finset.sum_div]
  refine sumInside _ fun j => ?_
  rw [map_mul,map_mul,map_pow,map_pow,mul_assoc,mul_div_assoc]
  exact L.termInside A hc ht (hw i j).1 (hw i j).2

end Root
end BCHM.Comparison.PencilExpansion
end
