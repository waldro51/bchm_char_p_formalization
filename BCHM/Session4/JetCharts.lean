module
public import BCHM.Session4.StageIdeal
public import BCHM.Session4.Lines
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierWeilDivisor
import BCHM.Session3.Weil
import StacksFrontier.AlgebraicGeometry.NormalExtension.Basic
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BPF.Jets
variable {k : Type u} [Field k] {X Z : Variety k}
  {I : X.S.IdealSheafData} {D : Divisor X} {q : Modification Z X} {c : ℕ}

theorem frame_ne_zero {x : Z.S} {s : Z.F} (h : JetFrame q I D c x s) : s ≠ 0 := by
  obtain ⟨a,A,hx,t,⟨V,_,ha,_⟩,ht,_,rfl⟩ := h
  exact div_ne_zero ((map_ne_zero _).mpr ha) (pow_ne_zero _
    (Scheme.algebraMap_functionField_ne_zero
      ((map_ne_zero_iff _ (germ_injective_of_isIntegral _ _ _)).mpr ht)))

theorem localFrames (hq : BlowupOf I q.f) (hd : Cartier D) (c : ℕ) (x : Z.S) :
    ∃ (W : Z.S.Opens) (s : Z.F), x ∈ W ∧ ∀ y ∈ W, JetFrame q I D c y s := by
  obtain ⟨A,hx,t,ht,he⟩ := hq.1 x
  obtain ⟨V,a,hv,ha⟩ := hd (q.f x)
  have : Nonempty A.1 := ⟨⟨x,hx⟩⟩
  have : IsDomain Γ(Z.S,A.1) := IsIntegral.component_integral _
  refine ⟨A.1 ⊓ q.f ⁻¹ᵁ V,q.pull a / (Z.S.germToFunctionField A.1 t)^c,⟨hx,hv⟩,?_⟩
  intro y hy
  exact ⟨a,A,hy.1,t,⟨V,hy.2,ha⟩,mem_nonZeroDivisors_iff_ne_zero.mp ht,he,
    by rw [Z.S.algebraMap_germ_eq_germToFunctionField hy.1]⟩

private theorem ratioOnBase (hx : IsNormal X.S) {x : X.S} {a b : X.F}
    (ha : LocalEquation D x a) (hb : LocalEquation D x b) :
    ∃ t : X.S.presheaf.stalk x, algebraMap _ X.F t = a/b := by
  obtain ⟨V,hv,hf⟩ := ha
  obtain ⟨W,hw,hg⟩ := hb
  have : Nonempty (V ⊓ W : X.S.Opens) := ⟨⟨x,hv,hw⟩⟩
  obtain ⟨s,hs⟩ := quotientUnit hx hf hg
  exact ⟨X.S.presheaf.germ (V ⊓ W) x ⟨hv,hw⟩ s.val,
    (X.S.algebraMap_germ_eq_germToFunctionField (x := x) (U := V ⊓ W) ⟨hv,hw⟩ _).trans hs⟩

/-- This works on the blowup itself, including at its nonnormal points. -/
theorem ratioStalk (hx : IsNormal X.S) {x : Z.S} {s t : Z.F}
    (hs : JetFrame q I D c x s) (ht : JetFrame q I D c x t) :
    ∃ r : Z.S.presheaf.stalk x, algebraMap _ Z.F r = s/t := by
  obtain ⟨a,A,ha,u,h₁,hu,hA,rfl⟩ := hs
  obtain ⟨b,B,hb,v,h₂,hv,hB,rfl⟩ := ht
  obtain ⟨r,hr⟩ := ratioOnBase hx h₁ h₂
  have H : Ideal.span {Z.S.presheaf.germ A.1 x ha u} =
      Ideal.span {Z.S.presheaf.germ B.1 x hb v} :=
    (IdealSheafData.stalk_eq_span_germ_of_ideal_eq_span (U := A) ha hA).symm.trans
      (IdealSheafData.stalk_eq_span_germ_of_ideal_eq_span (U := B) hb hB)
  obtain ⟨w,hw⟩ := Ideal.span_singleton_eq_span_singleton.mp H
  have hu' := Scheme.algebraMap_functionField_ne_zero
    (show Z.S.presheaf.germ A.1 x ha u ≠ 0 from
      (map_ne_zero_iff _ (germ_injective_of_isIntegral _ _ _)).mpr hu)
  have hw' := Scheme.algebraMap_functionField_ne_zero
    (show (w : Z.S.presheaf.stalk x) ≠ 0 from w.isUnit.ne_zero)
  have hb' : q.pull b ≠ 0 := (map_ne_zero _).mpr (by obtain ⟨_,_,h,_⟩ := h₂; exact h)
  refine ⟨q.f.stalkMap x r * w.val^c,?_⟩
  rw [map_mul,map_pow,q.pull_stalk,hr,map_div₀,← hw,map_mul,mul_pow]
  field_simp

private theorem regularRatio (hx : IsNormal X.S) {V : Z.S.Opens} [Nonempty V]
    {s t : Z.F} (hs : ∀ y ∈ V, JetFrame q I D c y s) (ht : ∀ y ∈ V, JetFrame q I D c y t) :
    ∃ r : Γ(Z.S,V), Z.S.germToFunctionField V r = s/t :=
  exists_germToFunctionField_eq_of_forall_mem_range Z.S V _ fun y =>
    ratioStalk hx (hs _ y.property) (ht _ y.property)

theorem ratioUnit (hx : IsNormal X.S) {V : Z.S.Opens}
    {s t : Z.F} (hs : ∀ y ∈ V, JetFrame q I D c y s) (ht : ∀ y ∈ V, JetFrame q I D c y t) :
    ∃ r : Γ(Z.S,V)ˣ, ∀ [Nonempty V], Z.S.germToFunctionField V r.val = s/t := by
  by_cases hv : Nonempty V
  · obtain ⟨r,hr⟩ := regularRatio hx hs ht
    obtain ⟨v,hv'⟩ := regularRatio hx ht hs
    obtain ⟨y,hy⟩ := Classical.choice hv
    have hrv : r * v = 1 := by
      apply Z.S.germToFunctionField_injective V
      rw [map_mul,hr,hv',map_one,div_mul_div_cancel₀ (frame_ne_zero (ht y hy)),
        div_self (frame_ne_zero (hs y hy))]
    exact ⟨⟨r,v,hrv,(mul_comm _ _).trans hrv⟩,fun [_] => hr⟩
  exact ⟨1,by intro h'; exact (hv h').elim⟩

/-- The transition functions are units on the original scheme because
the actual ideal generators agree up to a unit in every local ring. -/
theorem charts (hx : IsNormal X.S) (hq : BlowupOf I q.f) (hd : Cartier D) (c : ℕ) :
    ∃ (P : Line Z.S) (s : P.I → Z.F),
      (∀ i, Nonempty (P.V i)) ∧
      (∀ i, ∀ y ∈ P.V i, JetFrame q I D c y (s i)) ∧
      ∀ i j, ∀ [Nonempty ((P.V i ⊓ P.V j) : Z.S.Opens)],
        Z.S.germToFunctionField _ (P.u i j).val = s i / s j := by
  choose V s hV hs using localFrames hq hd c
  choose u hu using fun i j => ratioUnit hx (V := V i ⊓ V j)
    (fun y hy => hs i y hy.1) (fun y hy => hs j y hy.2)
  have cover : iSup V = ⊤ := top_unique fun x _ => Opens.mem_iSup.mpr ⟨x,hV x⟩
  refine ⟨⟨Z.S,V,cover,u,?_⟩,s,fun i => ⟨⟨i,hV i⟩⟩,hs,hu⟩
  intro i j x h l hl
  have : Nonempty (V i ⊓ V j : Z.S.Opens) := ⟨⟨x,h⟩⟩
  have : Nonempty (V j ⊓ V l : Z.S.Opens) := ⟨⟨x,h.2,hl⟩⟩
  have : Nonempty (V i ⊓ V l : Z.S.Opens) := ⟨⟨x,h.1,hl⟩⟩
  apply IsFractionRing.injective (Z.S.presheaf.stalk x) Z.S.functionField
  rw [map_mul,Z.S.algebraMap_germ_eq_germToFunctionField h,
    Z.S.algebraMap_germ_eq_germToFunctionField (x := x) (U := V j ⊓ V l) ⟨h.2,hl⟩,
    Z.S.algebraMap_germ_eq_germToFunctionField (x := x) (U := V i ⊓ V l) ⟨h.1,hl⟩,
    hu i j,hu j l,hu i l,div_mul_div_cancel₀ (frame_ne_zero (hs j x h.2))]

end BCHM.BPF.Jets
end
