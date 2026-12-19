module

public import BCHM.Session2.WallTransferred
import BCHM.Session2.WallPolar
import BCHM.Session2.WallFirst
import BCHM.Session2.LocalOrders
import BCHM.Session2.FiniteCover
import BCHM.Session2.Residues
import BCHM.Session2.Sections
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith

/-! Clearing the old pole with the second equation. After subtracting
a regular lift of the residue, the first equation divides the numerator.
This gains the entire first coordinate of the neighboring ray. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart
variable {k : Type u} [Field k] {X W Y Z : Variety k} {D : TwoFloors X W}
  {C : Crossing D} {n d : ℕ} {ν : Normalization D.S Z} {s : Z.F} {f g : X.F}

theorem numerator (h : Away C n f) (hf : RestrictsFunction ν.ι f s)
    (hg : RestrictsFunction ν.ι g s) (hl : Local (n • C.P) C.x g)
    (hd : -(ord D.A f) ≤ (d : ℤ)) : Reg C.x ((f-g)*C.u^d/C.t) := by
  have hx := D.dlt.1.2.1.1
  have hg' : Local 0 C.x g := by
    rcases hl with rfl|hl
    · exact .inl rfl
    exact .inr fun P hP => by simpa [avoidsAt C.avoids.1 hP] using hl P hP
  have hl' : Local (d • D.A.divisor) C.x f := by
    refine .inr fun P hp => ?_
    by_cases he : P = D.A
    · subst P
      simp [Prime.divisor]
      exact_mod_cast (neg_le_iff_add_nonneg'.mp hd)
    simpa [avoidsAt C.avoids.1 hp,Prime.divisor,Ne.symm he] using h P he
  have hdiff := localSub hx hl' (localMono (smul_nonneg (Nat.zero_le d) (primeEffective D.A)) hg')
  apply regOfLocal hx
  by_cases he : f-g = 0
  · exact .inl (by rw [he,zero_mul,zero_div])
  have hs : 1 ≤ ord D.S (f-g) := (restrictZeroIff hx ν he).mp (by simpa using restrictSub hf hg)
  refine .inr fun P hp => ?_
  rw [Finsupp.zero_apply,add_zero,ord,Scheme.ord_div _ (mul_ne_zero he (pow_ne_zero _ C.divu.1))
    C.divt.1,Scheme.ord_mul he (pow_ne_zero _ C.divu.1),Scheme.ord_pow]
  push_cast
  have ht := C.divt.2 P
  have hu := C.divu.2 P
  rw [Finsupp.sub_apply,avoidsAt C.avoids.1 hp,sub_zero] at ht
  rw [Finsupp.sub_apply,avoidsAt C.avoids.2 hp,sub_zero] at hu
  unfold ord at ht hu
  rw [← ht,← hu]
  by_cases hP : P = D.S
  · subst P
    simp [Prime.divisor,D.distinct.symm]
    exact_mod_cast hs
  have hh := (hdiff.resolve_left he) P hp
  rw [Finsupp.smul_apply,nsmul_eq_mul] at hh
  rw [show D.S.divisor P = 0 by simp [Prime.divisor,Ne.symm hP],sub_zero]
  exact hh

theorem clearPole (h : Away C n f) (hf : RestrictsFunction ν.ι f s)
    (hl : s ∈ LocalImage ν (n • C.P) C.x) (hd : -(ord D.A f) ≤ (d:ℤ))
    (p : Modification Y X) (hy : IsNormal Y.S) (Q : Prime Y) (hq : p.f Q.val ⤳ C.x)
    (ht : (d:ℤ) ≤ ord Q (p.pull C.t)) (hu : ord Q (p.pull C.u) = 1) :
    0 ≤ ord Q (p.pull f) := by
  have hx := D.dlt.1.2.1.1
  obtain ⟨g,hg,hg'⟩ := hl
  have hr (u : X.F) (h : Reg C.x u) : 0 ≤ ord Q (p.pull u) := by
    have h' : Reg (p.f Q.val) u := hq.mem_open (FiniteCover.regOpen u) h
    obtain ⟨b,rfl⟩ := h'
    exact_mod_cast p.pull_germ_nonneg Q (specializes_refl _) b
  have hv : 0 ≤ ord Q (p.pull g) := by
    apply hr
    apply regOfLocal hx
    rcases hg with rfl|hg
    · exact .inl rfl
    exact .inr fun P hP => by simpa [avoidsAt C.avoids.1 hP] using hg P hP
  by_cases hfg : f-g = 0
  · rwa [sub_eq_zero.mp hfg]
  have ho := hr _ (numerator h hf hg' hg hd)
  rw [map_div₀,map_mul,map_pow,ord,Scheme.ord_div _
      (mul_ne_zero ((map_ne_zero _).mpr hfg) (pow_ne_zero _ ((map_ne_zero _).mpr C.divu.1)))
      ((map_ne_zero _).mpr C.divt.1),Scheme.ord_mul ((map_ne_zero _).mpr hfg)
      (pow_ne_zero _ ((map_ne_zero _).mpr C.divu.1)),Scheme.ord_pow] at ho
  unfold ord at hu ht hv
  rw [hu,mul_one] at ho
  have := primeDVR hy Q
  by_cases hz : p.pull f = 0
  · simp [hz,ord]
  have he : p.pull (f-g) + p.pull g = p.pull f := by rw [map_sub,sub_add_cancel]
  have hmin := Scheme.ord_add (x := Q.val) (he.symm ▸ hz : p.pull (f-g) + p.pull g ≠ 0)
  rw [he] at hmin
  exact (le_min (by linarith) hv).trans hmin

end BCHM.Comparison.WallChart
end
