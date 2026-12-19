module

public import BCHM.Session2.Residues
public import BCHM.Session2.Coefficients
import BCHM.Session1.Restriction
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Passing unrounded section inequalities through a morphism. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison
variable {k : Type u} [Field k] {X Y : Variety k}
    {D : Divisor X} {x : X.S} {f : X.F}

theorem regOfLocal (hx : IsNormal X.S) (h : Local 0 x f) : Reg x f := by
  rcases h with rfl | h
  · exact ⟨0, map_zero _⟩
  let S := {P : Prime X | ord P f < 0}
  have hf : S.Finite := (finiteOrderSupport f).subset (fun P hp => (show ord P f < 0 from hp).ne)
  let U : X.S.Opens := ⟨(⋃ P ∈ S, P.locus)ᶜ,
    (hf.isClosed_biUnion fun P _ => isClosed_closure).isOpen_compl⟩
  have hu : x ∈ U := by
    intro ht
    obtain ⟨P, hp⟩ := Set.mem_iUnion.mp ht
    obtain ⟨hn, he⟩ := Set.mem_iUnion.mp hp
    exact (show ord P f < 0 from hn).not_ge
      (by simpa using h P (specializes_iff_mem_closure.mpr he))
  exact Session1.germ_of_order_nonneg hx hu f fun P hp => le_of_not_gt fun hn =>
    hp (Set.mem_iUnion.mpr ⟨P, Set.mem_iUnion.mpr ⟨hn, subset_closure (Set.mem_singleton _)⟩⟩)

theorem regFromEquation (hx : IsNormal X.S) (hf : Local D x f) (t : X.F)
    (h : LocalEquation D x t) : Reg x (f*t) := by
  obtain ⟨V, hv, ht, he⟩ := h
  have hl : Local (-D) x t := .inr fun P hp => by
    simp [he P (hp.mem_open V.isOpen hv)]
  exact regOfLocal hx (by simpa using localMul hf hl)

theorem restrictionOrder (hx : IsNormal X.S) (ι : Y.S ⟶ X.S) (P : Prime Y)
    (s : Y.F) (hs : s ≠ 0) (hf : Local D (ι P.val) f) (h : RestrictsFunction ι f s)
    {G : Divisor Y} (hr : Restriction ι D G) : 0 ≤ (ord P s : ℝ) + G P := by
  obtain ⟨d, hd, _, _, he⟩ := hr
  obtain ⟨t, u, ht, hu, hu0, heq⟩ := he P
  obtain ⟨a, ha⟩ := regFromEquation hx (localPow hf d) t ht
  have hg := Session1.restrict_germ ι P.val a
  rw [ha] at hg
  have hu' := restrictUnique (restrictMul (restrictPow h d) hu) hg
  have hne : ι.stalkMap P.val a ≠ 0 := fun hz =>
    mul_ne_zero (pow_ne_zero d hs) hu0 (by rw [hu', hz, map_zero])
  have hp : 0 ≤ ord P (s^d*u) := by rw [hu']; exact Scheme.ord_algebraMap_nonneg hne
  unfold ord at hp heq ⊢
  rw [Scheme.ord_mul (pow_ne_zero _ hs) hu0, Scheme.ord_pow] at hp
  have hp' : (0 : ℝ) ≤ (d : ℝ) * Scheme.ord s P.val + Scheme.ord u P.val := by exact_mod_cast hp
  apply nonneg_of_mul_nonneg_right _ (by exact_mod_cast hd : (0 : ℝ) < d)
  linarith only [hp', heq]

theorem pulledSectionOrder (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (g : Modification Y X) (P : Prime Y) (d : ℝ) (hc : QCartier D) (hd : PullbackCoeff g D P d)
    (m : ℕ) (hf : Local (m • D) (g.f P.val) f) (hf0 : f ≠ 0) :
    0 ≤ (ord P (g.pull f) : ℝ) + m*d := by
  obtain ⟨a, ha, hac⟩ := hc
  obtain ⟨V, t, hv, ht, he⟩ := hac (g.f P.val)
  have h' : PullbackCoeff g (a • D) P (ord P (g.pull t)) :=
    ⟨V, 1, fun _ => 1, fun _ => t, hv, fun _ => ht,
      fun Q hQ => by simp [he Q hQ], by simp⟩
  have hd' := coeffSmul hd a
  rw [Nat.cast_smul_eq_nsmul] at hd'
  have heq := (pullbackCoeffUnique hx hy g P _ (Session1.realCartier hac)).unique hd' h'
  have hl := localPow hf a
  rw [smul_comm] at hl
  have he' : LocalEquation (m • a • D) (g.f P.val) (t^m) := by
    refine ⟨V, hv, pow_ne_zero _ ht, fun Q hQ => ?_⟩
    simp [Finsupp.smul_apply, he Q hQ, nsmul_eq_mul, ord]
  obtain ⟨b, hb⟩ := regFromEquation hx hl _ he'
  have hb' := g.pull_stalk P.val b
  rw [hb, map_mul, map_pow, map_pow] at hb'
  have := primeDVR hy P
  have hle := (Scheme.exists_algebraMap_eq_iff_ord_nonneg
    (x := P.val) _).mp ⟨_, hb'⟩
  rw [Scheme.ord_mul (pow_ne_zero _ ((map_ne_zero _).mpr hf0))
    (pow_ne_zero _ ((map_ne_zero _).mpr ht)), Scheme.ord_pow, Scheme.ord_pow] at hle
  have hle' := Int.cast_nonneg (R := ℝ) hle
  push_cast at hle'
  unfold ord at heq ⊢
  rw [← heq] at hle'
  apply nonneg_of_mul_nonneg_right _ (by exact_mod_cast ha : (0 : ℝ) < a)
  linarith only [hle']

end BCHM.Comparison
end
end
