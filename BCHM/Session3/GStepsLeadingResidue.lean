module

public import BCHM.Session3.GStepsLeadingRing
import BCHM.Session2.Residues
import BCHM.Session2.Shifts
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Module

/-! Leading sections are restrictions after multiplying by a fixed
rational function. Extend linearly outside the order filtration. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.SystemGap
open Inversion Comparison Bounded
variable {k : Type u} [Field k] {T : Variety k} {Y : Chart T}
    {p n : ℕ} {C : ChartFrame Y} {V : Target C.setup}

attribute [local instance] Variety.scalars

def Leads (V : Target C.setup) (z : Y.Y.F) (L : T.F →ₗ[k] V.T.F) : Prop :=
  ∀ (f : T.F) (s : C.N.T.F), RestrictsFunction C.N.ν (Y.ι f*z) s → L f = V.transport s

theorem leads_exists (V : Target C.setup) (z : Y.Y.F) :
    ∃ L : T.F →ₗ[k] V.T.F, Leads V z L := by
  have hi : C.N.ν ≫ Y.Y.toSpec = C.N.T.toSpec := by
    rw [PrimeNormalization.ν,Category.assoc,C.N.overK,C.N.n.projective.2]
  have hsmul (c : k) (f : T.F) (s : C.N.T.F)
      (h : RestrictsFunction C.N.ν (Y.ι f*z) s) :
      RestrictsFunction C.N.ν (Y.ι (c • f)*z) (c • s) := by
    rw [Algebra.smul_def,Algebra.smul_def,map_mul,mul_assoc,
      show Y.ι (algebraMap k T.F c) = scalar Y.Y c from Y.const c]
    exact restrictMul (scalar_residue _ hi c) h
  let S : Submodule k T.F :=
    { carrier := {f | ∃ s, RestrictsFunction C.N.ν (Y.ι f*z) s}
      zero_mem' := by
        rw [Set.mem_setOf_eq,map_zero,zero_mul]
        exact ⟨0,0,map_zero _,map_zero (C.N.ν.stalkMap _).hom⟩
      add_mem' := by
        rintro f g ⟨s,hs⟩ ⟨t,ht⟩
        rw [Set.mem_setOf_eq,map_add,add_mul]
        exact ⟨s+t,restrictAdd hs ht⟩
      smul_mem' := by
        rintro c f ⟨s,hs⟩
        exact ⟨c • s,hsmul c f s hs⟩ }
  choose s hs using fun f : S =>
    (show ∃ s, RestrictsFunction C.N.ν (Y.ι f.val*z) s from f.property)
  let l : S →ₗ[k] C.N.T.F :=
    { toFun := s
      map_add' := by
        intro f g
        refine restrictUnique (hs (f+g)) ?_
        rw [Submodule.coe_add,map_add,add_mul]
        exact restrictAdd (hs f) (hs g)
      map_smul' := fun c f => restrictUnique (hs (c • f)) (hsmul c _ _ (hs f)) }
  obtain ⟨e,he⟩ := transport_linear V
  obtain ⟨L,hL⟩ := (e.comp l).exists_extend
  refine ⟨L,fun f v hv => ?_⟩
  let g : S := ⟨f,v,hv⟩
  have h : L f = e (s g) := LinearMap.congr_fun hL g
  rw [h,he,restrictUnique (hs g) hv]

theorem Leads.test {z : Y.Y.F} {L : T.F →ₗ[k] V.T.F}
    (h : Leads V z L) {f : T.F} (hf : f ≠ 0) (hz : z ≠ 0)
    (ho : 0 ≤ ord Y.S (Y.ι f*z)) :
    (L f = 0 ↔ 0 < ord Y.S (Y.ι f*z)) ∧
      (ord Y.S (Y.ι f*z) = 0 →
        ∃ s, RestrictsFunction C.N.ν (Y.ι f*z) s ∧ s ≠ 0 ∧ L f = V.transport s) := by
  have hn := mul_ne_zero ((map_ne_zero Y.ι).mpr hf) hz
  have hx := Y.data.2.1.1.2.1.1
  rcases ho.eq_or_lt with he|he
  · obtain ⟨s,hs,hs0⟩ := Adjunction.restrictionOfOrder hx C.setup.ν.generic hn he.symm
    have hne : L f ≠ 0 := by rw [h f s hs]; exact (map_ne_zero _).mpr hs0
    exact ⟨iff_of_false hne (not_lt.mpr he.ge),fun _ => ⟨s,hs,hs0,h f s hs⟩⟩
  · have he' : RestrictsFunction C.N.ν (Y.ι f*z) 0 :=
      (restrictZeroIff hx C.setup.ν hn).mpr (show 1 ≤ ord Y.S (Y.ι f*z) by omega)
    exact ⟨iff_of_true ((h f _ he').trans (map_zero _)) he,fun e => (he.ne' e).elim⟩

theorem order_uniformizer (C : ChartFrame Y) : ord Y.S C.t = 1 := by
  simpa [C.avoids,Prime.divisor] using (C.equation.2 Y.S).symm

theorem Transform.periodic (R : Transform V) {m : ℕ} {L : T.F →ₗ[k] V.T.F}
    (h : Leads V (C.t^m) L) {f : T.F} (hf : f ∈ Y.C) (hf0 : f ≠ 0)
    (ho : -(m:ℤ) ≤ ord Y.S (Y.ι f)) :
    (L f = 0 ↔ -(m:ℤ) < ord Y.S (Y.ι f)) ∧
      (ord Y.S (Y.ι f) = -(m:ℤ) → Principal (R.G f-m • V.H) (L f)) := by
  have he : ord Y.S (Y.ι f*C.t^m) = ord Y.S (Y.ι f)+m := by
    simp only [ord,Scheme.ord_mul ((map_ne_zero _).mpr hf0) (pow_ne_zero _ C.equation.1),
      Scheme.ord_pow,show Y.Y.S.ord C.t Y.S.val = 1 from order_uniformizer C,mul_one]
  obtain ⟨h₁,h₂⟩ := h.test hf0 (pow_ne_zero _ C.equation.1) (by omega)
  refine ⟨h₁.trans (by omega),fun ha => ?_⟩
  obtain ⟨s,hs,hs0,hL⟩ := h₂ (by omega)
  have hd := (R.residual _ hf hf0).2
  rw [Chart.v,ha,Int.cast_neg,Int.cast_natCast,neg_smul,Nat.cast_smul_eq_nsmul] at hd
  have hp := principalMul hd (principalPow C.equation m)
  rw [smul_sub,show R.M f + -(m • Y.S.divisor) + (m • Y.S.divisor - m • C.P) =
    R.M f - m • C.P by abel] at hp
  have hr := corresponding (R.shift _ hf hf0)
  rw [ha,Rat.cast_neg,Rat.cast_intCast,Int.cast_neg,Int.cast_natCast,neg_neg,
    Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul] at hr
  rw [hL]
  exact hr.equation hp hs hs0

end BCHM.Graphs.SystemGap
end
