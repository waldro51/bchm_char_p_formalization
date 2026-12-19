module

public import BCHM.Session5.DivisorIso
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith

/-! Recovering a local equation from a generating section of a rational line bundle. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped Classical
universe u
namespace BCHM.NR.Line
open Foundations.Rational
variable {k : Type u} [Field k] {X : Variety k} {D : Divisor X}
  {U V : X.S.Opens} {hx : IsNormal X.S}

def Spans (s : space hx D U) : Prop :=
  ∀ (V : X.S.Opens) (h : V ≤ U), Function.Surjective fun c : Γ(X.S,V) => c • restrict hx D h s

theorem divide (s : space hx D U) (hs : Spans s) (h : V ≤ U) (a : space hx D V)
    (hV : Nonempty V) (hU : Nonempty U) :
    ∃ c : Γ(X.S,V), X.S.germToFunctionField V c * s.val ⟨hU⟩ = a.val ⟨hV⟩ := by
  obtain ⟨c,hc⟩ := hs V h a
  exact ⟨c,congrArg (fun z : space hx D V => z.val ⟨hV⟩) hc⟩

theorem equation (hd : Cartier D) (hU : Nonempty U) (s : space hx D U) (hs : Spans s) :
    EquationOn D U (s.val ⟨hU⟩)⁻¹ := by
  let z := s.val ⟨hU⟩
  have aux (x : X.S) (hxU : x ∈ U) :
      ∃ (V : X.S.Opens) (_ : Nonempty V) (t : X.F) (c : Γ(X.S,V)),
        x ∈ V ∧ EquationOn D V t ∧ X.S.germToFunctionField V c * z = t⁻¹ := by
    obtain ⟨A,t,ha,ht,he⟩ := hd x
    let V := U ⊓ A
    have hV : x ∈ V := ⟨hxU,ha⟩
    have hv : Nonempty V := ⟨⟨_,hV⟩⟩
    have h : EquationOn D V t := ⟨ht,fun P hp => he P hp.2⟩
    obtain ⟨c,hc⟩ := divide s hs (show V ≤ U from inf_le_left)
      (frame hx D h.1 h.2) hv hU
    exact ⟨V,hv,t,c,hV,h,hc⟩
  have hz : z ≠ 0 := by
    obtain ⟨⟨x,hx'⟩⟩ := hU
    obtain ⟨V,hv,t,c,hxV,ht,hc⟩ := aux x hx'
    exact fun he => inv_ne_zero ht.1 (hc.symm.trans (by rw [he,mul_zero]))
  refine ⟨inv_ne_zero hz,fun P hp => ?_⟩
  obtain ⟨V,hv,t,c,hP,ht,hc⟩ := aux P.val hp
  have hcn : X.S.germToFunctionField V c ≠ 0 :=
    fun he => inv_ne_zero ht.1 (hc.symm.trans (by rw [he,zero_mul]))
  have hl := (unroundedSectionTest D U 1 z hz).mp (s.property ⟨hU⟩) P hp
  have ho := congrArg (ord P) hc
  have hnon : (0 : ℤ) ≤ ord P (X.S.germToFunctionField V c) :=
    Scheme.ord_algebraMap_section_nonneg (U := V) ⟨P.val,hP⟩
      (fun he => hcn (by rw [he,map_zero]))
  rw [ht.2 P hP,Nat.cast_one,one_mul] at hl
  change D P = (ord P z⁻¹ : ℝ)
  rw [ht.2 P hP]
  unfold ord at *
  rw [Scheme.ord_mul hcn hz,Scheme.ord_inv] at ho
  rw [Scheme.ord_inv,Int.cast_neg]
  have hh : ((Scheme.ord (X.S.germToFunctionField V c) P.val : ℤ) : ℝ) +
      (Scheme.ord z P.val : ℝ) = -(Scheme.ord t P.val : ℝ) := by exact_mod_cast ho
  linarith [Int.cast_nonneg (R := ℝ) hnon]

end BCHM.NR.Line
end
