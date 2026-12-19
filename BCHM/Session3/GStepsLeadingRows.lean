module

public import BCHM.Session3.GStepsLeadingTests
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-! Re-indexing the earlier marked tests into one triangular matrix
on the final leading chart. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.SystemGap
open Inversion Comparison Bounded
variable {k : Type u} [Field k] {T : Variety k} {Y : Chart T}
    {p n : ℕ} {C : ChartFrame Y} {V : Target C.setup}

attribute [local instance] Variety.scalars

variable {m r : ℕ} {j : Fin (m+1)} {X : Variety k}

def slot (j : Fin (m+1)) (e : Fin r ≃ Fin j.val) (i : Fin r) : Fin m :=
  Fin.castLE (Nat.le_of_lt_succ j.isLt) (e i)

private theorem row_value (c a : ℕ → ℚ) (j : Fin (m+1)) (e : Fin r ≃ Fin j.val)
    (v : Fin (m+1) → ℝ) :
    (∑ i, rowWeights (fun x y => if y = 0 then c x else a (y-1)) j i * v i) =
      (c j.val:ℝ) * v 0 + ∑ i, (a (e i).val:ℝ)*v (slot j e i).succ := by
  rw [Fin.sum_univ_succ]
  congr 1
  simp [rowWeights]
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun i _ => slot j e i) ?_ ?_ ?_ ?_
  · intro i _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,show (e i).val + 1 ≤ j.val from (e i).isLt⟩
  · intro i _ k _ h
    have h' : (slot j e i).val = (slot j e k).val := congrArg Fin.val h
    exact e.injective (Fin.ext h')
  · intro i hi
    have hi' : i.val < j.val := (Finset.mem_filter.mp hi).2
    refine ⟨e.symm ⟨i.val,hi'⟩,Finset.mem_univ _,?_⟩
    simp [slot,Fin.ext_iff]
  · intro i _
    simp [slot]

theorem test_prefix {K B : Divisor X} (hx : IsNormal X.S)
    (M : Fin (m+1) → Mark X) (c a : ℕ → ℚ) (j : Fin (m+1))
    (e : Fin r ≃ Fin j.val) (w : Fin r → ℚ) (hw : ∀ i, w i = a (e i).val)
    (ht : TestSystems K B (Fin.cons (M 0) (fun i => M (slot j e i).succ))
      (Fin.cons (c j.val:ℝ) (fun i => (w i:ℝ))) false) :
    TestSystems K B M (rowWeights (fun x y => if y = 0 then c x else a (y-1)) j) false := by
  intro W hW b P
  choose v hv using fun i => order_exists hx hW b P (M i)
  obtain ⟨d,z,hd,hz,he⟩ := ht W hW b P
  have hzero : z 0 = v 0 := by
    have h := hz 0
    rw [Fin.cons_zero] at h
    exact h.unique hx hW (hv _)
  have hsuc (i : Fin r) : z i.succ = v (slot j e i).succ := by
    have h := hz i.succ
    rw [Fin.cons_succ] at h
    exact h.unique hx hW (hv _)
  refine ⟨d,v,hd,hv,?_⟩
  rw [row_value c a j e]
  simpa only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,hzero,hsuc,hw] using he

theorem last_value (c a : ℕ → ℚ) (w : ℕ → ℝ) (v : Fin (m+1) → ℝ)
    (hv : ∀ i : Fin m, v i.succ = w i.val) :
    (∑ i, rowWeights (fun x y => if y = 0 then c x else a (y-1))
      (Fin.last m) i * v i) =
      (∑ i ∈ Finset.range m, (a i:ℝ)*w i) + (c m:ℝ)*v 0 := by
  rw [row_value c a (Fin.last m) (Equiv.refl (Fin m)),add_comm,
    Finset.sum_range (fun i => (a i:ℝ)*w i)]
  simp [slot,hv]

variable {Z : Chart T} {l : ℕ} {Λ : Divisor V.T} {I : Finset T.F}

set_option maxHeartbeats 900000 in
theorem prefix_test [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (hd : InRange p Y.Y) (hl : topologicalKrullDim V.T.S = l)
    (hΛ : RationalPair V.K.K Λ) (hgraph : Related V (C.R.K+C.Δ) (V.K.K+Λ) Y.q)
    (snc : ∀ (F : Divisor Y.Y) (P : Prime Y.Y),
      ∃ U : Y.Y.S.Opens, P.val ∈ U ∧ ∀ x ∈ U, SNCAt F x)
    (R : Transform V) (M : Fin (m+1) → Mark V.T)
    (hcol : CompleteColumn R I (M 0))
    (hone : ∀ i : Fin m, (1 : V.T.F) ∈ (M i.succ).V)
    (hfrac : ∀ n (D : Fin n → Divisor V.T), (∀ i, marked V (D i)) →
      Fractions Λ (V.K.K+Λ) D)
    (hm : ∀ i, marked V (M i).G)
    (c a : ℕ → ℚ) (f : ℕ → T.F) (j : Fin (m+1)) (hc : 0 < c j.val)
    (hmark : ∀ i : Fin m, (M i.succ).G = R.G (f i.val))
    (B : Marks Z) (e : Fin B.count ≃ Fin j.val)
    (he : ∀ i, B.f i = f (e i).val ∧ B.e i = a (e i).val)
    (hrow : ∃ t : ℚ, 0 < t ∧ MarkedPair Y B I t ∧
      B.val Y.v + (t:ℝ) * idealOrder I Y.v < Y.q ∧
      ∀ s, SystemThreshold.{u} p l (fun i => (B.e i:ℝ)) s →
        (t:ℝ) ≤ s → (c j.val:ℝ) ≤ s) :
    TestSystems V.K.K Λ M (rowWeights (fun x y => if y = 0 then c x else a (y-1)) j) false := by
  obtain ⟨t,ht,h,hlt,hgap⟩ := hrow
  let M' : Fin (B.count+1) → Mark V.T := Fin.cons (M 0) (fun i => M (slot j e i).succ)
  refine test_prefix V.normal M c a j e B.e (fun i => (he i).2)
    (raised_row (R := R) hp hd hl hΛ hgraph snc M' ?_ ?_ ?_ ?_ h ht hlt hc hgap)
  · simpa only [M',Fin.cons_zero] using hcol
  · intro i
    simpa only [M',Fin.cons_succ] using hone (slot j e i)
  · intro i
    rw [show M' i.succ = M (slot j e i).succ by simp [M'],hmark,(he i).1]
    rfl
  · apply hfrac
    intro i
    cases i using Fin.cases
    · simpa only [M',Fin.cons_zero] using hm 0
    · rename_i i; simpa only [M',Fin.cons_succ] using hm (slot j e i).succ

end BCHM.Graphs.SystemGap
end
