module

public import BCHM.Session1.SystemsIndexDominates
public import BCHM.Session1.BoundedResolve
import BCHM.Session1.SystemsIndexAtlas
import BCHM.Session1.BoundedApproximation
import BCHM.Divisors
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
/-! A regular bounded model from an anticanonical birational system.
The number of coordinates and the degree of its image are controlled
independently by the jet and volume estimates. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical Pointwise
universe u
namespace BCHM.Bounded.Index
open Session1
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] [IsAlgClosed k] {X Z : Variety k} {π : X.S ⟶ Z.S}
    {d p R r D N : ℕ} [CharP k p] {K : Divisor X} {α ε v : ℝ}

theorem perfect_bound (k : Type u) [Field k] [IsAlgClosed k] [CharP k p] (hp : p.Prime) :
    pRankBound k p 0 := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨fun _ => 1,fun z => ?_⟩
  obtain ⟨a,ha⟩ := surjective_frobenius k p z
  refine ⟨fun _ => a,?_⟩
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,pow_zero,one_smul,mul_one]
  exact ha.symm

theorem Model.from_resolution (hx : IsNormal X.S)
    (g : ∀ (n : ℕ) (_ : n ≤ D) (U : Resolve.Input k n 0 D), Resolve.Good U N)
    (hr : 0 < r) (hr' : r ≤ R)
    {n : ℕ} (hn : n ≤ D) (s : Fin n → X.F) (hs : Set.range s ⊆ complete (r • (-K)) 1)
    (Y : Variety k) (e : X.F ≃ₐ[k] Y.F) (H : Divisor Y)
    (hy : IsHProjective Y.toSpec) (he : EmbeddedDegree H (e ∘ s) D) :
    Nonempty (Model K (max N (N*R))) := by
  let U : Resolve.Input k n 0 D := ⟨Y,H,e ∘ s,Fin.elim0,hy,hn,he,fun i => Fin.elim0 i⟩
  obtain ⟨W,a,m,G,_,S,t,c,hW,_,⟨hG,j,w,hj,hv,hle⟩,_,_,hS,_,_,_,hc,hc',_,_,ht⟩ := g n hn U
  let f : X.F ≃ₐ[k] W.F := e.trans (AlgEquiv.ofCommutes a.pull a.pull_constants)
  have ht' : ∀ i, t i ∈ (Submodule.span k (Set.range (f ∘ s)))^c := ht
  refine ⟨⟨W,f,fun w => (hS w).1,hW,m,G,t,
    ⟨hG,j,w,hj,hv,hle.trans (Nat.cast_le.mpr (le_max_left _ _))⟩,
    c*r,mul_pos hc hr,(Nat.mul_le_mul hc' hr').trans (le_max_right _ _),?_⟩⟩
  rw [mul_smul]
  exact transformed_sections f hx hs ht'

def complexity (d R : ℕ) (α : ℝ) : ℕ :=
  max ((⌊(d:ℝ) / α * R⌋₊ + d).choose d) ⌈(R:ℝ)^d*((d:ℝ)/α)^d⌉₊

set_option maxHeartbeats 1300000 in
theorem Model.from_degree (hx : IsNormal X.S)
    (g : ∀ (n : ℕ) (_ : n ≤ complexity d R α) (U : Resolve.Input k n 0 (complexity d R α)),
      Resolve.Good U N)
    (hd : topologicalKrullDim X.S = d) (hd' : 0 < d)
    (hr : FirstDegree K r) (hr' : r ≤ R)
    (hf : ∀ j : ℕ, 0 < j → Module.Finite k (Submodule.span k (complete (j • (-K)) 1)) ∧
      hZero (j • (-K)) ≤ (⌊(d:ℝ)/α*j⌋₊ + d).choose d)
    (hv : Volume (-K) d v) (hv' : v ≤ ((d:ℝ)/α)^d) (ha : 0 < α) :
    Nonempty (Model K (max N (N*R))) := by
  obtain ⟨hr,hg⟩ := hr.1
  rw [← GrowthBound.nsmul_complete] at hg
  obtain ⟨t,hn,ht,hsub,hg'⟩ := tuple_generates hx hd hd' hg (hf r hr).1
  have hn' : hZero (r • (-K)) ≤ complexity d R α := by
    refine (hf r hr).2.trans ((Nat.choose_le_choose d ?_).trans (le_max_left _ _))
    gcongr
  obtain ⟨Y,e,H,hy,he⟩ := projective_model k t ht hg' hn
  have hdy : topologicalKrullDim Y.S = ↑d := by
    rw [Y.genericDimension.2,← e.trdeg_eq,← X.genericDimension.2,hd]
  obtain ⟨w,hw⟩ := Moving.exist_degree hdy (Set.range (e ∘ t))
    (Module.Finite.span_of_finite _ (Set.finite_range _))
  refine Model.from_resolution hx g hr hr' hn' t hsub Y e H hy ⟨he,d,w,hdy,hw,?_⟩
  refine (moving_le e t hsub (fun j hj => (hf _ (mul_pos hj hr)).1) hr hw hv).trans ?_
  refine le_trans ?_ ((Nat.le_ceil ((R:ℝ)^d*((d:ℝ)/α)^d)).trans (Nat.cast_le.mpr (le_max_right _ _)))
  exact (mul_le_mul_of_nonneg_left hv' (by positivity)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hr') _)
      (by positivity))
end BCHM.Bounded.Index
end
