module

public import BCHM.Session2.LocalOrders
import BCHM.Divisors
import BCHM.Session3.Frames
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Compatibility of trace with a birational map. The two frames can
differ by a global unit. The input to the trace changes by its (q-1)st
power, while the output does not change. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison
variable {k : Type u} [Field k] {X Y : Variety k} {n : ℕ}
attribute [local instance] Variety.scalars

theorem sectionPull {D : Divisor X} {G : Divisor Y} (a : Modification Y X)
    (hx : IsNormal X.S) (h : PullsTo a D G) {b : X.F} (hb : b ∈ Sections D) :
    a.pull b ∈ Sections G := by
  by_cases h0 : b = 0
  · exact fun _ => .inl (by rw [h0,map_zero])
  obtain ⟨F,hF,_⟩ := principalExists b h0
  have hn : 0 ≤ F + D := fun P => by
    rw [Finsupp.add_apply,hF.2]
    exact sectionAtPrime hb h0 P
  have he : EquationOn F ⊤ b := ⟨h0,fun P _ => hF.2 P⟩
  exact fun _ => .inr fun P _ => (coeffAdd (he.pullCoeff a P trivial) (h P)).nonneg hx hn

theorem liftTrace [PerfectField k] (a : Modification Y X)
    (hx : IsNormal X.S) (hy : IsNormal Y.S) (K : Frame X n) (R : Frame Y n)
    (hr : PushesTo a R.K K.K) {D : Divisor X} {G : Divisor Y} (h : PullsTo a D G)
    {q : ℕ} (hq : 0 < q) {b f : X.F} (hb : b ∈ Sections D) (hf : Trace K q b f) :
    ∃ c ∈ Sections G, Trace R q c (a.pull f) := by
  obtain ⟨hd,ω,hω,hg,hord⟩ := a.liftFrame hx hy K.dim K.ω K.nz
  obtain ⟨L,hL⟩ := canonicalFromFrame hy hd ω hω
  have hh : PushesTo a L K.K := by
    intro P E he
    obtain ⟨m,hm,hs⟩ := hL E
    obtain ⟨z,hz,ht⟩ := K.coeff P
    rw [hord E P he] at hs
    rw [hm,hz,neg_inj.mp (hs.unique ht)]
  have eL := (canonicalLift a hx hy K.K ⟨n,K.dim,K.ω,K.nz,K.coeff⟩).unique
    ⟨⟨n,hd,ω,hω,hL⟩,hh⟩ ⟨⟨n,R.dim,R.ω,R.nz,R.coeff⟩,hr⟩
  obtain ⟨u,hu⟩ := exists_smul_eq_of_finrank_eq_one (Y.topLine n hd) hω R.ω
  have hu0 : u ≠ 0 := fun h => R.nz (by rw [← hu,h,zero_smul])
  have hu' (E) : ord E u = 0 := by
    obtain ⟨m,hm,hmin⟩ := hL E
    obtain ⟨l,hl,hmin'⟩ := R.coeff E
    rw [eL,hl] at hm
    have heq : l = m := by exact_mod_cast hm
    have hi : IsLeast (frameOrders E R.ω) (-m-ord E u) := by
      rw [← hu]
      exact frameLeast_smul E ω u hu0 hmin
    have := hi.unique hmin'
    omega
  have hsec : u ∈ Sections (0 : Divisor Y) := fun x => .inr fun P _ => by simp [hu']
  refine ⟨u^(q-1) * a.pull b, fun x => by
    simpa using localMul (localPow (hsec x) (q-1)) (sectionPull a hx h hb x),?_⟩
  obtain ⟨x,v,c,j,hj,hv,hb',hf'⟩ := hf
  have hv0 : v ≠ 0 := fun he => K.nz (by rw [hv,he,zero_smul])
  have hform : wedge Y (a.pull ∘ x) = a.pull v⁻¹ • ω :=
    hg x _ (by change wedge X x = _; rw [hv,inv_smul_smul₀ hv0])
  refine ⟨a.pull ∘ x,u*a.pull v,fun i => u*a.pull (c i),j,hj,?_,?_,?_⟩
  · rw [hform,smul_smul,mul_assoc,← map_mul,mul_inv_cancel₀ hv0,map_one,mul_one,hu]
  · calc
      _ = u^q * a.pull (v*b) := by
        rw [map_mul,show u^q = u*u^(q-1) by rw [← pow_succ', Nat.sub_add_cancel hq]]
        ring
      _ = _ := by
        rw [hb',map_sum,Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul,map_pow,map_prod,mul_pow,mul_assoc]
        simp only [Function.comp_apply,map_pow]
  · rw [mul_assoc,← map_mul,hf']

end BCHM.Comparison
end
