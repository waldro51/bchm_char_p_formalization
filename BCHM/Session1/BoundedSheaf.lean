module

public import BCHM.Types.Bounded
import BCHM.Session1.BoundedPairing
import BCHM.Session1.BoundedChart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! Trace-surjective systems contain free embeddings. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Bounded
variable {k : Type u} [Field k] {X : Variety k}
attribute [local instance] Variety.scalars

theorem traceEmbeddingFromPairing (p e n : ℕ) [CharP k p] (hp : p.Prime)
    (K J H S Z : Divisor X) (hreg : ∀ x : X.S, IsRegularLocalRing (X.S.presheaf.stalk x))
    (hk : Cartier K) (hj : Cartier J) (hc : Cartier (n • S + Z))
    (he : 0 ≤ n • S + Z) (hh : CanEmbed (complete H 1) H)
    (T : X.F →+ X.F) (ht : PerfectTrace K (p^e) T)
    (hs : ∀ x : X.S, ∃ z : X.S.presheaf.stalk x,
      LocalEquation (n • S + Z) x (algebraMap (X.S.presheaf.stalk x) X.S.functionField z) ∧
      z ∉ Ideal.span {w | ∃ y ∈ IsLocalRing.maximalIdeal (X.S.presheaf.stalk x), w = y^(p^e)})
    (hg : ∀ x : X.S,
      let D := cutTrace K J S Z (p^e) n - (p^e) • H
      let R := X.S.presheaf.stalk x
      ∀ t, LocalEquation D x t → ∀ u : R,
        ∃ (m : ℕ) (a : Fin m → R) (z : Fin m → X.F), (∀ i, z i ∈ complete D 1) ∧
          algebraMap R X.S.functionField u =
            ∑ i, (algebraMap R X.S.functionField (a i))^(p^e) * (t * z i)) :
    CanEmbed (T '' complete (cutTrace K J S Z (p^e) n) 1) J := by
  obtain ⟨m,a,ha,_⟩ := hh
  have hx := Pairing.normal hreg
  let E := n • S + Z
  let D := J - H
  let q := p^e
  let B := ((1 : ℤ)-q) • K + q • D - E
  have hq : 0 < q := pow_pos hp.pos _
  have heq : cutTrace K J S Z (p^e) n - (p^e) • H = B := by
    unfold B q D E cutTrace
    rw [smul_sub]
    abel
  have hD : Cartier D := Pairing.sub_cartier hj ha.1
  have h' : H + D = J := by unfold D; rw [add_comm,sub_add_cancel]
  have hall := Pairing.trace_sections hx hq ht hk hD
    (E := E) (fun x => by obtain ⟨z,hz,_⟩ := hs x; exact ⟨z,hz⟩)
  simp only [heq] at hg
  have hgen := Pairing.trace_generates hx hq ht hk hD (E := E) hs hg
  suffices CanEmbed (T '' complete (cutTrace K J S Z q n) 1) (H+D) by rwa [h'] at this
  refine ProductChart.product hx ha (by rwa [h']) _ hall hgen ?_
  rintro i _ ⟨z,hz,rfl⟩
  refine ⟨(a i)^q * z,?_,ht.1 _ _⟩
  by_cases hz0 : z = 0
  · exact Or.inl (by rw [hz0,mul_zero])
  have hai := ha.2.1 i
  apply (unroundedSectionTest _ _ _ _ (mul_ne_zero (pow_ne_zero _ hai.1) hz0)).mpr
  intro P _
  have h₁ := (unroundedSectionTest _ _ _ _ hai.1).mp hai.2 P trivial
  have h₂ := (unroundedSectionTest B ⊤ 1 z hz0).mp hz P trivial
  have hB : B = cutTrace K J S Z q n - q • H := heq.symm
  rw [hB,Finsupp.sub_apply,Finsupp.smul_apply,nsmul_eq_mul] at h₂
  unfold ord at *
  rw [Scheme.ord_mul (pow_ne_zero _ hai.1) hz0,Scheme.ord_pow]
  push_cast at *
  linarith [mul_nonneg (Nat.cast_nonneg q : 0 ≤ (q : ℝ)) h₁]

end BCHM.Bounded
