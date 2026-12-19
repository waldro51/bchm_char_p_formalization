module
public import BCHM.Session2.PencilGeneration
import BCHM.Session2.Residues
import BCHM.Session2.CutPoint
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith

/-! A common denominator with order divisible by the first weight
lets us divide both expansions by the very same pure power. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.PencilExpansion
open Primitive
variable {k : Type u} [Field k] {X W Y : Variety k} {D : TwoFloors X W}
  {C : Crossing D} {G : Cut C} {J : PencilWeights C} {B : Pencil J}
  {ν : Normalization B.E Y}

theorem denominator (B : Pencil J) (f : B.Y.F) :
    ∃ (v : X.F) (d : ℕ), Reg C.x v ∧ Reg C.x (B.r.pull.symm f * v) ∧
      B.r.pull v ≠ 0 ∧ ord B.E (B.r.pull v) = ((J.a*d:ℕ):ℤ) := by
  let R := X.S.presheaf.stalk C.x
  let φ := algebraMap R X.S.functionField
  obtain ⟨x,y,hy,he⟩ := IsFractionRing.div_surjective R (B.r.pull.symm f)
  have hy' : φ y ≠ 0 := Scheme.algebraMap_functionField_ne_zero (nonZeroDivisors.ne_zero hy)
  have h : B.r.pull (φ y) ≠ 0 := (map_ne_zero _).mpr hy'
  have hr : Reg B.E.val (B.r.pull (φ y)) := by
    exact ⟨_,(Cuts.pull_at B.r B.E.val B.exceptional y).symm⟩
  have ho := nonnegative hr (P := B.E) (specializes_refl _)
  let d := (ord B.E (B.r.pull (φ y))).toNat
  have hd : (d:ℤ) = ord B.E (B.r.pull (φ y)) := Int.toNat_of_nonneg ho
  have hg : 0 < J.g := Nat.gcd_pos_of_pos_left _ J.pos.1
  have ha : 0 < J.a := Nat.div_pos (Nat.le_of_dvd J.pos.2 (Nat.gcd_dvd_right _ _)) hg
  refine ⟨φ y ^ J.a,d,⟨y^J.a,map_pow φ _ _⟩,?_,?_,?_⟩
  · refine ⟨x*y^(J.a-1),?_⟩
    change φ (x*y^(J.a-1)) = _
    rw [map_mul,map_pow,← he]
    change φ x * _ = φ x / φ y * _
    conv_rhs => rhs; rw [← Nat.sub_add_cancel ha,pow_succ']
    rw [← mul_assoc,div_mul_cancel₀ _ hy']
  · rw [map_pow]
    exact pow_ne_zero _ h
  rw [map_pow,ord,Scheme.ord_pow,Nat.cast_mul,hd]
  rfl

theorem Root.generates (L : Root G B ν) (hb : B.Properties) {K : Subfield Y.F}
    (hc : ∀ a, L.ι a ∈ K) (ht : L.t ∈ K) (s : Y.F) : s ∈ K := by
  obtain ⟨f,hf⟩ := ν.birational s
  by_cases hz : f = 0
  · have hh : s = 0 := restrictUnique hf ⟨0,(map_zero _).trans hz.symm,
      map_zero (ν.ι.stalkMap _).hom⟩
    rw [hh];exact K.zero_mem
  obtain ⟨v,d,hv,hu,hv0,ho⟩ := denominator B f
  obtain ⟨t,hr,hk⟩ := L.inside hb hc ht hv d ho.ge
  have ht' : t ≠ 0 := by
    intro e
    rw [e] at hr
    obtain ⟨A⟩ := data B hb
    have h := (restrictZeroIff B.gx.1 ν (div_ne_zero hv0 (term_ne B d 0))).mp hr
    rw [ord,Scheme.ord_div _ hv0 (term_ne B d 0)] at h
    change 1 ≤ ord B.E (B.r.pull v) - ord B.E (term B d 0) at h
    rw [termE A,ho,mul_zero,add_zero,sub_self] at h
    omega
  have he : B.r.pull (B.r.pull.symm f * v) = f * B.r.pull v := by
    rw [map_mul,B.r.pull.apply_symm_apply]
  have hf' : Reg B.E.val f := by
    rw [← ν.generic]
    obtain ⟨a,ha,_⟩ := hf
    exact ⟨a,ha⟩
  have hu' : ((J.a*d : ℕ):ℤ) ≤ ord B.E (B.r.pull (B.r.pull.symm f * v)) := by
    rw [he,ord,Scheme.ord_mul hz hv0]
    exact le_add_of_nonneg_of_le (nonnegative hf' (P := B.E) (specializes_refl _)) ho.ge
  obtain ⟨u,hr',hk'⟩ := L.inside hb hc ht hu d hu'
  rw [he,mul_div_assoc] at hr'
  rw [restrictUnique hr' (restrictMul hf hr)] at hk'
  simpa only [mul_div_cancel_right₀ _ ht'] using K.div_mem hk' hk

end BCHM.Comparison.PencilExpansion
end
