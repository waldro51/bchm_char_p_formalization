module

public import BCHM.Session1.SystemsACC
import BCHM.Session1.SystemsShift
import BCHM.Session4.FibreDimensions
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IsLUB
import Mathlib.Algebra.Group.Submonoid.Pointwise
import Mathlib.Data.Finset.MulAntidiagonal
import Mathlib.Data.Nat.Nth

import Mathlib.Data.Fintype.Pigeonhole

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Bounded.OrdinaryMarks
variable {k : Type u} [Field k] {X : Variety k} {K B : Divisor X}
  {p d : ℕ} {I J : Set ℚ}

private theorem test [IsAlgClosed k] {n : ℕ} {D : Fin n → Divisor X}
    (h : RationalPair K B) (hD : ∀ i, 0 ≤ D i ∧ QCartier (D i))
    {w : Fin n → ℝ} (hk : KltPair K (B + ∑ i, w i • D i)) :
    TestSystems K B (fun i => divisorMark (hD i)) w true := by
  intro W hw a E
  obtain ⟨δ,hδ,hδ'⟩ := discPositive h.1 hw a E
  choose v hv using fun i =>
    (pullbackCoeffUnique h.1.1.1 hw a E (D i) (qCartierReal (hD i).2)).exists
  obtain ⟨d,hd,hd'⟩ := discPositive hk hw a E
  have e := discUnique hk.1 hw hd' (discSub hδ'
    (coeffSum Finset.univ fun i => coeffSmul (hv i) (w i)))
  rw [e] at hd
  exact ⟨δ,v,hδ',fun i => divisorOrder h.1.1.1 hw (hD i) (hv i),sub_pos.mp hd⟩

/-- A system consisting entirely of single effective rational divisors. -/
def Row (p l : ℕ) {n : ℕ} (w : Fin n → ℝ) (t : ℝ) : Prop :=
  ∃ (k : Type u) (_ : Field k), ∃ (_ : IsAlgClosed k) (_ : CharP k p)
    (X : Variety k) (K B : Divisor X) (R : Fin (n+1) → Divisor X)
    (hR : ∀ i, 0 ≤ R i ∧ QCartier (R i)),
    topologicalKrullDim X.S = l ∧ RationalPair K B ∧ Fractions B (K+B) R ∧
    TestSystems K B (fun i => divisorMark (hR i)) (Fin.cons 0 w) true ∧
    IsGreatest {s : ℝ | 0 ≤ s ∧ TestSystems K B (fun i => divisorMark (hR i))
      (Fin.cons s w) false} t

theorem Row.toSystem {n : ℕ} {w : Fin n → ℝ} {t : ℝ} (h : Row.{u} p d w t) :
    SystemThreshold.{u} p d w t := by
  obtain ⟨k,hk,ha,hp,X,K,B,R,hR,hd,h,hf,h0,ht⟩ := h
  exact ⟨k,hk,ha,hp,X,K,B,fun i => divisorMark (hR i),hd,h,hf,h0,ht⟩

set_option maxHeartbeats 1300000 in
private theorem convert {n : ℕ} {w : Fin n → ℝ} {t : ℝ}
    (hw : ∀ i, 0 < w i) (h : DivisorThreshold.{u} p d w t) :
    ∃ j : Fin (d+1), 0 < j.val ∧ Row.{u} p j.val w t := by
  obtain ⟨k,hk,ha,hp,X,K,B,D,G,hd,h,hD,hD',hG,hf,hK,ht⟩ := h
  obtain ⟨j,hj⟩ := Session4.dimensionNatural X
  have hjle : j ≤ d := by rw [hj] at hd; exact_mod_cast hd
  let R : Fin (n+1) → Divisor X := Fin.cons D G
  have hR (i) : 0 ≤ R i ∧ QCartier (R i) := by
    cases i using Fin.cases
    · simpa [R] using And.intro hD hD'
    · rename_i i
      simpa [R] using hG i
  have e (s : ℝ) : B + ∑ i, (Fin.cons s w : Fin (n+1) → ℝ) i • R i =
      B + (∑ i, w i • G i) + s • D := by
    simp only [R,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
    abel
  have h0 : TestSystems K B (fun i => divisorMark (hR i)) (Fin.cons 0 w) true :=
    test h hR (by rw [e]; simpa using hK)
  have hiff (s : ℝ) (hs : 0 ≤ s) :
      LC K (B + (∑ i,w i • G i) + s • D) ↔
      TestSystems K B (fun i => divisorMark (hR i)) (Fin.cons s w) false := by
    rw [← e]
    exact lcDivisorTest h hR (fun i => by
      cases i using Fin.cases
      · simpa
      · rename_i i
        simpa using (hw i).le)
  refine ⟨⟨j,Nat.lt_succ_of_le hjle⟩,?_,k,hk,ha,hp,X,K,B,R,hR,hj,h,hf,h0,
    ⟨ht.1.1,(hiff _ ht.1.1).mp ht.1.2⟩,fun s hs => ht.2 ⟨hs.1,(hiff _ hs.1).mpr hs.2⟩⟩
  change 0 < j
  by_contra! h
  have hzero : D = 0 := by
    ext P
    have h' := Order.coheight_le_krullDim P.val
    rw [P.property,← Order.krullDim_eq_of_orderIso
      (irreducibleSetEquivPoints (α := X.S))] at h'
    change (1 : WithBot ℕ∞) ≤ topologicalKrullDim X.S at h'
    rw [hj,Nat.eq_zero_of_le_zero h] at h'
    norm_num at h'
  have hlc := ht.1.2
  simp only [hzero,smul_zero,add_zero] at hlc
  exact (lt_add_one t).not_ge (ht.2
    ⟨add_nonneg ht.1.1 zero_le_one,by simpa [hzero] using hlc⟩)

/-- A strictly increasing ordinary sequence has a strictly increasing
subsequence of single-member systems in one fixed positive dimension. -/
theorem fixRows {n : ℕ} {w : ℕ → Fin n → ℝ} {t : ℕ → ℝ}
    (hw : ∀ j i, 0 < w j i) (ht : ∀ j, DivisorThreshold.{u} p d (w j) (t j)) :
    ∃ (l : ℕ) (a : ℕ → ℕ), 0 < l ∧ l ≤ d ∧ StrictMono a ∧
      ∀ j, Row.{u} p l (w (a j)) (t (a j)) := by
  choose l hl h using fun j => convert (hw j) (ht j)
  obtain ⟨u,hu⟩ := Finite.exists_infinite_fiber l
  have ha (N : ℕ) : ∃ i > N, l i = u := by
    by_contra! hn
    have hf : Set.Finite (l ⁻¹' {u}) :=
      (Set.finite_Iic N).subset (fun i hi => le_of_not_gt fun he => hn i he hi)
    exact Set.infinite_coe_iff.mp hu hf
  obtain ⟨a,ha',ha⟩ := Nat.exists_strictMono_subsequence ha
  refine ⟨u.val,a,?_,Nat.le_of_lt_succ u.isLt,ha',fun j => ?_⟩
  · rw [← ha 0]
    exact hl (a 0)
  rw [← ha j]
  exact h (a j)

/-- A strictly increasing ordinary sequence has a strictly increasing
subsequence of single-member systems in one fixed positive dimension. -/
theorem fixDimension {n : ℕ} {w : ℕ → Fin n → ℝ} {t : ℕ → ℝ}
    (hw : ∀ j i, 0 < w j i) (ht : ∀ j, DivisorThreshold.{u} p d (w j) (t j)) :
    ∃ (l : ℕ) (a : ℕ → ℕ), 0 < l ∧ l ≤ d ∧ StrictMono a ∧
      ∀ j, SystemThreshold.{u} p l (w (a j)) (t (a j)) := by
  obtain ⟨l,a,hl,hle,ha,h⟩ := fixRows hw ht
  exact ⟨l,a,hl,hle,ha,fun j => (h j).toSystem⟩

end BCHM.Bounded.OrdinaryMarks
end
