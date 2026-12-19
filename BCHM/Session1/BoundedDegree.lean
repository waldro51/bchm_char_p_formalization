module

public import BCHM.Types.Bounded
import BCHM.Session2.DilutionRegular
import BCHM.Session1.BoundedHilbert
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Mixed degrees and integral cut costs on a regular model. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Bounded.Cost
variable {k : Type u} [Field k] {X : Variety k} {K D G : Divisor X}
  {f h : ℕ}

/-- Mixed degree is linear and nonnegative on every effective real divisor. -/
theorem monotone_degree (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hr : ∀ x : X.S, IsRegularLocalRing (X.S.presheaf.stalk x))
    (I : IntersectionForm X (f+1)) (H : Divisor X)
    (he : CanEmbed (complete H 1) H) :
    ∃ d : Divisor X →ₗ[ℝ] ℝ, Monotone d ∧ ∀ E, d E = I.value (Fin.cons E (fun _ => H)) := by
  let g := fun E => I.value (Fin.cons E (fun _ => H))
  have lin (A B : Divisor X) (r : ℝ) : g (A + r • B) = g A + r * g B := by
    have hc := Dilution.realCartierOnRegular hx hr
    let Z : Fin (f+1) → Divisor X := Fin.cons 0 (fun _ => H)
    simpa only [Z,g,Fin.update_cons_zero] using I.linear Z 0 A B r (fun i => hc _) (hc A) (hc B)
  have hz : g 0 = 0 := by simpa using (lin 0 0 1).symm
  let d : Divisor X →ₗ[ℝ] ℝ := {
    toFun := g
    map_add' := by intro a b; simpa using lin a b 1
    map_smul' := by intro a b; simpa [hz] using lin 0 b a }
  have hd (P : Prime X) : 0 ≤ d P.divisor := by
    have hn : 0 ≤ P.divisor := by
      intro Q
      simp [Prime.divisor,Finsupp.single_apply]
      split <;> norm_num
    exact GrowthBound.nonnegative hx hp hr I he (Dilution.primeCartierOnRegular hx hr P) hn
  have hpos (E : Divisor X) (h : 0 ≤ E) : 0 ≤ d E := by
    have he : (∑ i ∈ E.support, E i • i.divisor) = E := by
      ext P
      rw [Finset.sum_apply',Finset.sum_eq_single P]
      · simp [Prime.divisor]
      · intro Q _ he
        simp [Prime.divisor,he]
      · intro hP
        simp [Prime.divisor,Finsupp.notMem_support_iff.mp hP]
    conv_rhs => rw [← he,map_sum]
    exact Finset.sum_nonneg fun i _ => by rw [map_smul,smul_eq_mul]; exact mul_nonneg (h i) (hd i)
  refine ⟨d,fun A B h => ?_,fun _ => rfl⟩
  exact sub_nonneg.mp (by rw [← map_sub]; exact hpos _ (sub_nonneg.mpr h))

theorem integral_cartier (h : Cartier D) : IntegralDiv D := by
  intro P
  obtain ⟨_,z,hz,_,h⟩ := h P.val
  exact ⟨_,h P hz⟩

theorem integral_mark (hk : Cartier K) (he : Cartier (embeddingDiv K D h)) :
    IntegralDiv D := by
  intro P
  obtain ⟨a,ha⟩ := integral_cartier hk P
  obtain ⟨b,hb⟩ := integral_cartier he P
  refine ⟨-((h : ℤ)*a) - b,?_⟩
  rw [embeddingDiv,Finsupp.sub_apply,Finsupp.neg_apply,Finsupp.smul_apply,nsmul_eq_mul,ha] at hb
  push_cast
  linarith

theorem integral_cost {S P : Divisor X} (hk : Cartier K) (hd : IntegralDiv D)
    (hg : IntegralDiv G) (hs : ∀ E : Prime X, S E = 0 ∨ S E = 1)
    {z : X.F} (hp : Principal P z) (u m q n : ℕ) :
    IntegralDiv ((u • D + P - m • K - q • G - n • S) ⊔ 0) := by
  intro E
  obtain ⟨a,ha⟩ := integral_cartier hk E
  obtain ⟨b,hb⟩ := hd E
  obtain ⟨c,hc⟩ := hg E
  have he : ∃ r : ℤ, S E = (r : ℝ) := by
    rcases hs E with h|h
    · exact ⟨0,by simp [h]⟩
    · exact ⟨1,by simp [h]⟩
  obtain ⟨r,hr⟩ := he
  refine ⟨((u : ℤ)*b + ord E z - m*a - q*c - n*r) ⊔ 0,?_⟩
  simp [Finsupp.sup_apply,nsmul_eq_mul,ha,hb,hc,hr,hp.2 E]

end BCHM.Bounded.Cost
