module

public import BCHM.Session4.QuotientTwist
public import BCHM.Session5.MovBases
import BCHM.Session5.DesProper
import BCHM.Session5.DesDominant
import BCHM.Session4.StageRestrict
import BCHM.Session4.Perturb
import BCHM.Session4.PointDegrees
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Abel

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF.Face
open Session1 Session4 NV
variable {k : Type u} [Field k] {X Y U : Variety k}
    {f : X.S ⟶ Y.S} {D : Divisor X} {P : Divisor Y}

/-- A rational function with effective horizontal divisor is the pullback
of a rational function. Retain the actual principal divisor downstairs. -/
private theorem principalDescent (hf : Contraction f) (hx : IsNormal X.S)
    {t : X.F} (h : Principal D t)
    (he : ∀ F : Prime X, f F.val = genericPoint Y.S → 0 ≤ D F) :
    ∃ (A : Divisor Y) (s : Y.F), Principal A s ∧ ProperRestriction f A D := by
  let B := {F : Prime X | ord F t < 0}
  have hb : B.Finite := (finiteOrderSupport t).subset fun _ h => ne_of_lt h
  let E := ⋃ F ∈ B, closure ({f F.val} : Set Y.S)
  have hE : IsClosed E := hb.isClosed_biUnion fun _ _ => isClosed_closure
  let V : Y.S.Opens := ⟨Eᶜ,hE.isOpen_compl⟩
  have hv : genericPoint Y.S ∈ V := by
    intro h'
    obtain ⟨Q,hQ,hg⟩ := Set.mem_iUnion₂.mp h'
    have hq : f Q.val = genericPoint Y.S :=
      ((specializes_iff_mem_closure.mpr hg).antisymm (genericPoint_specializes _)).eq
    have hneg := he Q hq
    rw [h.2] at hneg
    exact hneg.not_gt (by exact_mod_cast (show ord Q t < 0 from hQ))
  have : Nonempty V := ⟨⟨_,hv⟩⟩
  obtain ⟨x,hx'⟩ := hf.2.2.1 (genericPoint Y.S)
  have hu : f x ∈ V := hx'.symm ▸ hv
  have : Nonempty (f ⁻¹ᵁ V) := ⟨⟨x,hu⟩⟩
  have hreg (F : Prime X) (hF : F.val ∈ f ⁻¹ᵁ V) : 0 ≤ ord F t := by
    by_contra! hn
    exact hF (Set.mem_iUnion₂.mpr ⟨F,hn,subset_closure (Set.mem_singleton _)⟩)
  obtain ⟨u,hv',_⟩ := regularInCodimensionOne hx _ _ hreg
  obtain ⟨v,heq⟩ := ((ConcreteCategory.isIso_iff_bijective _).mp (hf.2.2.2 V)).surjective u
  obtain ⟨a,ha,ha'⟩ := surjectiveFieldMap hf.2.2.1
  let s := Y.S.germToFunctionField V v
  have ht : a s = t := by
    rw [← hv',← heq,← X.S.algebraMap_germ_eq_germToFunctionField (U := f ⁻¹ᵁ V)
      (x := x) hu,← f.germ_stalkMap_apply V x hu,← ha',
      Y.S.algebraMap_germ_eq_germToFunctionField (x := f x) hu]
  have hs : s ≠ 0 := (map_ne_zero a).mp (by rw [ht]; exact h.1)
  obtain ⟨A,hA,_⟩ := principalExists s hs
  exact ⟨A,s,hA,properPrincipal hA h ((ha _ _).mpr ht)⟩

/-- Descend the canonical section of an effective weight, so that the
inverse image of its zero locus is the original support, including at
exceptional centres. -/
theorem effectiveImage (hf : Contraction f) (hx : IsNormal X.S)
    (hd : 0 ≤ D) (hp : QPull f D P) :
    ∃ A : Divisor Y, QCartier A ∧ 0 ≤ A ∧ QLin A P ∧ support D = f ⁻¹' support A := by
  obtain ⟨n,hn,hr⟩ := hp.exact
  have hs := hf.2.2.1
  have hy := hf.2.1
  obtain ⟨G,_,hg⟩ := properCartierExists hs hy hr.1
  have hl := restrict_add hr (restrict_neg (properRestricts hs hy hg hr.1))
  rw [← sub_eq_add_neg,sub_self,← sub_eq_add_neg] at hl
  obtain ⟨t,ht⟩ := restrict_principal hy hl
  obtain ⟨A,s,ha,hm⟩ := principalDescent hf hx ht (by
    intro F hF
    let O : Y.S.Opens := ⟨(support (n • P))ᶜ,(isClosedDivisorSupport _).isOpen_compl⟩
    have ho : f F.val ∈ O := by rw [hF]; exact genericOutside _
    have hzero : G F = 0 := by
      apply properAtZero hs hy hg F O ho
      intro Q hQ
      by_contra hq
      exact hQ (Set.mem_iUnion₂.mpr ⟨Q,Finsupp.mem_support_iff.mpr hq,subset_closure rfl⟩)
    rw [Finsupp.sub_apply,hzero,sub_zero]
    exact nsmul_nonneg hd n F)
  let T := A + n • P
  have hT : Cartier T := cartier_add (cartierPrincipal ha) hr.1
  have hrT : ProperRestriction f T (n • D) := by
    simpa only [T,sub_add_cancel] using properAdd hm hg
  have hpos := properReflects hs hy hx hrT (nsmul_nonneg hd n)
  have hη : f (genericPoint X.S) ∉ support T := by
    obtain ⟨x,hx'⟩ := hs (genericPoint Y.S)
    intro h
    exact genericOutside T (hx' ▸ (((genericPoint_specializes x).map f.continuous).mem_closed
      (isClosedDivisorSupport T) h))
  obtain ⟨H,_,hH,_,he⟩ := properEffectiveCartier hx hy hT hpos hη
  let R := (n : ℝ)⁻¹ • T
  have heq : n • R = T := by
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact smul_inv_smul₀ (Nat.cast_ne_zero.mpr hn.ne') _
  refine ⟨R,⟨n,hn,heq.symm ▸ hT⟩,smul_nonneg (by positivity) hpos,
    ⟨n,hn,s,?_⟩,?_⟩
  · rwa [heq,show T - n • P = A from add_sub_cancel_right _ _]
  · rw [← supportNsmul (D := R) hn,heq,← he,properUnique hs hy hH hrT,supportNsmul hn]

end BCHM.BPF.Face
end
