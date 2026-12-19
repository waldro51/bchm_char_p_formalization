module

public import BCHM.Session2.LocalOrders
import BCHM.Session1.Restriction
import BCHM.Divisors
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The restricted weight bounds the negatives of all normalized section orders. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison
variable {k : Type u} [Field k] {X Y S : Variety k} {n : ℕ}
  {L : Prime X} {D : Divisor X} {G : Divisor S}

/-- The auxiliary frame in the restriction of a line bundle can be
replaced by the fixed rational frame whenever D avoids the prime. -/
theorem restrictionExists (hx : IsNormal X.S) (ν : Normalization L S)
    (hc : QCartier D) (h : D L = 0) :
    ∃ G, Restriction ν.ι D G ∧ QCartier G ∧ RCartier G := by
  obtain ⟨d, hd, hc⟩ := hc
  obtain ⟨B, _, hB, t, s, ⟨V, hv, ht, he⟩, hs, hl⟩ :=
    Session1.restrictCartier_exists hx ν.ι hc
  rw [ν.generic] at hv
  have hz : ord L t = 0 := by
    have ho := he L hv
    simp [h] at ho
    exact_mod_cast ho.symm
  have := primeDVR hx L
  obtain ⟨u, hu⟩ := restrictOfReg ν (show Reg L.val t from
    (Scheme.exists_algebraMap_eq_iff_ord_nonneg t).mpr hz.ge)
  have hu0 := (restrictInvOfOrdZero hx ht hz hu).1
  obtain ⟨F, hF, _⟩ := principalExists (u/s) (div_ne_zero hu0 hs)
  have hC := cartierAdd hB (show Cartier F from
    fun _ => ⟨⊤, _, trivial, hF.1, fun P _ => hF.2 P⟩)
  let G := (d : ℝ)⁻¹ • (B+F)
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hG : d • G = B+F := by
    unfold G
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hd0, one_smul]
  have hg : Cartier (d • G) := hG.symm ▸ hC
  refine ⟨G, ⟨d, hd, hc, hg, fun P => ?_⟩, ⟨d, hd, hg⟩,
    Session1.realSmul (Session1.realCartier hC) _⟩
  obtain ⟨a, b, ha, hb, hb0, hb'⟩ := hl P
  refine ⟨a, b*u, ha, by simpa only [div_mul_cancel₀ _ ht] using restrictMul hb hu,
    mul_ne_zero hb0 hu0, ?_⟩
  rw [← smul_eq_mul, ← Finsupp.smul_apply, Nat.cast_smul_eq_nsmul, hG,
    Finsupp.add_apply, hb', hF.2, ord, ord, ord, Scheme.ord_mul hs hb0,
    Scheme.ord_div _ hu0 hs, Scheme.ord_mul hb0 hu0]
  push_cast
  ring

theorem restrictionNat {ι : S.S ⟶ X.S} (hr : Restriction ι D G) (m : ℕ) :
    Restriction ι (m • D) (m • G) := by
  obtain ⟨d, hd, hc, hg, he⟩ := hr
  refine ⟨d, hd, by rw [smul_comm]; exact cartierNat hc m,
    by rw [smul_comm]; exact cartierNat hg m, fun Q => ?_⟩
  obtain ⟨a, b, ⟨V, hv, ha, heq⟩, hb, hb0, hQ⟩ := he Q
  refine ⟨a^m, b^m, ⟨V, hv, pow_ne_zero _ ha, fun P hp => ?_⟩, restrictPow hb m,
    pow_ne_zero _ hb0, ?_⟩
  · rw [smul_comm, Finsupp.smul_apply, heq P hp]
    simp [ord, nsmul_eq_mul]
  · simp only [Finsupp.smul_apply, nsmul_eq_mul, ord, Scheme.ord_pow, Int.cast_mul,
      Int.cast_natCast]
    unfold ord at hQ
    rw [← hQ]
    ring

theorem normalizedBound (A : Setup k n) (hy : IsNormal Y.S) (g : Modification Y A.S) :
    ∃ H : Divisor Y, ∀ (E : Prime Y) (m : ℕ), 0 < m →
      ∀ a ∈ Orders A (fun s => ord E (g.pull s)) m, -H E ≤ (a : ℝ) / m := by
  obtain ⟨P, hr, hc, hp⟩ := restrictionExists A.normalX A.ν A.index A.Pavoids
  obtain ⟨H, hh, _⟩ := pullbackExists A.ν.normal hy g P hp
  refine ⟨H, fun E m hm a ha => ?_⟩
  obtain ⟨s, ⟨f, hf, hs⟩, hs0, rfl⟩ := ha
  have hloc : Local (m • P) (g.f E.val) s := .inr fun Q _ =>
    restrictionOrder A.normalX A.ν.ι Q s hs0 (hf _) hs (restrictionNat hr m)
  have hle := pulledSectionOrder A.ν.normal hy g E _ hc (hh E) m hloc hs0
  rw [le_div_iff₀ (by exact_mod_cast hm : (0 : ℝ) < m)]
  linarith

end BCHM.Comparison
end
end

