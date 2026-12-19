module

public import BCHM.Session1.SystemsIncidence
import BCHM.Session1.SystemsResolution
import BCHM.Session1.SystemsOrders
import BCHM.Session1.Linear
import BCHM.Session2.DilutionChoice
import BCHM.Session2.DilutionTotal
import BCHM.Session2.DilutionRegular
public import BCHM.Dilution
import BCHM.Divisors
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith


/-! Checking an incidence row against the reduced boundary on a smooth
model. The coefficient estimate is uniform in the number of columns. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Bounded.Incidence
open Dilution Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p]
    {X Y W : Variety k} {K B : Divisor X} {J G T : Divisor Y} {n l N : ℕ}
    {D : Fin n → Divisor X} {F : Fin n → Divisor Y} {A : Fin n → Fin N → Divisor Y}

theorem offSupport (a : Modification W Y) {H : Divisor Y} (P : Prime W)
    (hp : a.f P.val ∉ support H) : PullbackCoeff a H P 0 := by
  have hc : IsClosed (support H) := isClosed_biUnion_finset fun _ _ => isClosed_closure
  refine ⟨⟨_,hc.isOpen_compl⟩,0,0,0,hp,fun i => Fin.elim0 i,fun Q hQ => ?_,by simp⟩
  rw [Fin.sum_univ_zero]
  exact Finsupp.notMem_support_iff.mp fun hm =>
    hQ (Set.mem_iUnion₂.mpr ⟨Q,hm,subset_closure (Set.mem_singleton _)⟩)

def GoodList (T : Divisor Y) (l : ℕ) (A : Fin n → Fin N → Divisor Y) : Prop :=
  (∀ i j, Cartier (A i j) ∧ 0 ≤ A i j ∧ PointOrderBound T (A i j) l) ∧
  ∀ x : Y.S, ((Finset.univ : Finset (Fin n × Fin N)).filter
    fun t => x ∈ support (A t.1 t.2)).card ≤ l+1

set_option maxHeartbeats 900000 in
theorem GoodList.subLC (h : GoodList T l A) (hp : p.Prime)
    (hl : 0 < l) (hn : l*(l+1)*(2*l+1) < N)
    (hs : Smooth Y.toSpec) (hJ : IsCanonical J) (ht : ReducedSNC T)
    (hG : G ≤ T) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 2*(l:ℝ)+1) :
    SubLC J (G+∑ i, (w i/N) • ∑ j, A i j) := by
  have hr : Graphs.Regular Y := fun x => (ht.2 x).1
  have hy := hr.normal
  have hb : SubPair J T := ⟨hy,hJ,hr.realCartier _⟩
  have hs' := (sncSubLC J T hb ht.2).mpr (fun P => by
    rcases ht.1 P with h|h <;> simp [h])
  refine ⟨⟨hy,hJ,hr.realCartier _⟩,fun W hw' a E => ?_⟩
  obtain ⟨d,hd,hd'⟩ := hs'.2 W hw' a E
  obtain ⟨z,hz⟩ := (pullbackCoeffUnique hy hw' a E _ (hr.realCartier (T-G))).exists
  have hz' := coeffNonneg hy hw' (hr.realCartier (T-G)) (sub_nonneg.mpr hG) hz
  have he : LogDiscrepancy a J G E (d+z) := by
    simpa only [neg_one_smul,neg_one_mul,sub_neg_eq_add,← sub_eq_add_neg,sub_sub_cancel] using
      discSub hd (coeffSmul hz (-1))
  choose v hv using fun i j =>
    (pullbackCoeffUnique hy hw' a E _ (hr.realCartier (A i j))).exists
  have hle (i j) : v i j ≤ l*d := by
    obtain ⟨hc,ha,hb⟩ := h.1 i j
    exact limitBound hp hl (divisorialTraceBound hp hs J T _ hJ ht hc ha _ hl hb hw' a E
      d _ hd (hv i j))
  have hbound := estimate hn hd' w hw v hle _ (h.2 (a.f E.val)) (fun i j hn => by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    by_contra hm
    exact hn ((hv i j).unique (offSupport a E hm) hy))
  exact ⟨_,discSub he (coeffSum Finset.univ fun i =>
    coeffSmul (coeffSum Finset.univ (hv i)) (w i/N)),
    sub_nonneg.mpr (hbound.trans (le_add_of_nonneg_right hz'))⟩


theorem weightedPull (a : Modification Y X) (hN : 0 < N)
    (hb : PullsTo a (K+B) (J+G))
    (hd : ∀ i, PullsTo a (D i) (N • F i+∑ j, A i j)) (w : Fin n → ℝ) :
    PullsTo a (K+(B+∑ i, (w i/N) • D i))
      (J+((G+∑ i, w i • F i)+∑ i, (w i/N) • ∑ j, A i j)) := by
  have hn : (N:ℝ) ≠ 0 := by positivity
  intro P
  rw [← add_assoc K]
  convert coeffAdd (hb P) (coeffSum Finset.univ fun i => coeffSmul (hd i P) (w i/N)) using 1
  simp only [Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,smul_eq_mul,
    Finsupp.finsetSum_apply,mul_add,← mul_assoc,div_mul_cancel₀ _ hn,Finset.sum_add_distrib,
    add_assoc]

theorem descend (a : Modification Y X) (h : SubPair K B) (hl : SubLC J G)
    (hJ : PushesTo a J K) (hp : PullsTo a (K+B) (J+G)) : SubLC K B := by
  refine ⟨h,fun W hw b P => ?_⟩
  obtain ⟨Z,c,d,hz,he⟩ := commonModel h.1 a b
  obtain ⟨Q,hQ⟩ := (d.primeOver hw P).exists
  obtain ⟨u,hu,hpos⟩ := hl.2 Z hz c Q
  let e := Resolution.compose a c
  have hd := (crepantDiscrepancy a c e rfl hz K B J G h hl.1 hJ hp Q u).mp hu
  exact ⟨u,discrepancyBelow h hw hz (a := b) (b := d) he.symm hQ hd,hpos⟩

set_option maxHeartbeats 1000000 in
theorem GoodList.row (h : GoodList T l A) (hp : p.Prime)
    (hl : 0 < l) (hn : l*(l+1)*(2*l+1) < N)
    (hs : Smooth Y.toSpec) (hJ : IsCanonical J) (ht : ReducedSNC T)
    (a : Modification Y X) (hb : LC K B)
    (hc : PushesTo a J K) (hG : PullsTo a (K+B) (J+G))
    (hd : ∀ i, PullsTo a (D i) (N • F i+∑ j, A i j))
    (he : ∀ i, 0 ≤ D i ∧ QCartier (D i))
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 2*(l:ℝ)+1)
    (hF : G+∑ i, w i • F i ≤ T) :
    LC K (B+∑ i, (w i/N) • D i) := by
  have hN := Nat.zero_lt_of_lt hn
  have hn' (i : Fin n) : 0 ≤ w i/N := div_nonneg (hw i).1 (Nat.cast_nonneg _)
  refine ⟨add_nonneg hb.1 (Finset.sum_nonneg fun i _ => smul_nonneg (hn' i) (he i).1),
    descend a ⟨hb.2.1.1,hb.2.1.2.1,?_⟩ (h.subLC hp hl hn hs hJ ht hF w hw) hc
      (weightedPull a hN hG hd w)⟩
  rw [← add_assoc]
  exact realAdd hb.2.1.2.2 (realSum _ _ fun i => realSmul (qCartierReal (he i).2) _)

end BCHM.Bounded.Incidence
end
