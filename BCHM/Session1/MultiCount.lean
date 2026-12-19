module

public import BCHM.Session1.MultiRank
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.SetTheory.Cardinal.Finite

/-! Counting standard monomials by their bounded exponents. Once the row sums
are large, surplus exponents can be distributed over the saturated columns
in each row independently. -/
@[expose] public noncomputable section
open scoped Classical
namespace BCHM.Session1.Multi
variable {k F : Type*} [Field k] [Field F] [Algebra k F] {r s N : ℕ}

abbrev Pattern (r s N : ℕ) := Fin r → Fin s → Fin (N+1)
def base (a : Pattern r s N) : Exponents r s := fun i j => (a i j).val
def trim (N : ℕ) (e : Exponents r s) : Pattern r s N :=
  fun i j => ⟨min (e i j) N, Nat.lt_succ_of_le (min_le_right _ _)⟩
abbrev Full (a : Pattern r s N) (i : Fin r) := {j // (a i j).val = N}
abbrev Surplus (a : Pattern r s N) (d : Fin r → ℕ) :=
  ∀ i : Fin r, {f : Full a i → ℕ // ∑ j, f j = d i - weight (base a) i}

def fill (a : Pattern r s N) (f : ∀ i, Full a i → ℕ) : Exponents r s :=
  fun i j => (a i j).val + if h : (a i j).val = N then f i ⟨j,h⟩ else 0

lemma trim_fill (a : Pattern r s N) (f : ∀ i, Full a i → ℕ) :
    trim N (fill a f) = a := by
  funext i j
  apply Fin.ext
  change min (fill a f i j) N = _
  unfold fill
  split
  · omega
  · omega

lemma weight_fill (a : Pattern r s N) (f : ∀ i, Full a i → ℕ) (i : Fin r) :
    weight (fill a f) i = weight (base a) i + ∑ j, f i j := by
  simp only [weight,fill,base,Finset.sum_add_distrib]
  congr 1
  rw [← Fintype.sum_subtype_add_sum_subtype (fun j => (a i j).val = N)]
  nth_rw 1 [← add_zero (∑ j, f i j)]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl ?_) (Finset.sum_eq_zero ?_)
  · intro j _
    rw [dite_eq_left j.property]
  · intro j _
    rw [dite_eq_right j.property]

lemma weight_base_le (a : Pattern r s N) (i : Fin r) :
    weight (base a) i ≤ s*N := by
  simpa [weight] using Finset.sum_le_sum (s := Finset.univ) (f := base a i)
    (g := fun _ => N) (fun j _ => Nat.le_of_lt_succ (a i j).isLt)

variable (k) (x : Fin r → Fin s → F)
abbrev Valid (N : ℕ) := {a : Pattern r s N // ¬ bad k x (base a)}
variable {k x}

private lemma rank_card (test : ∀ e, bad k x e ↔ bad k x (base (trim N e)))
    {d : Fin r → ℕ} (hd : ∀ i, s*N ≤ d i) :
    Nat.card (good k x d) = ∑ a : Valid k x N, Nat.card (Surplus a.val d) := by
  have hfinite (a : Pattern r s N) : Finite (Surplus a d) := by
    unfold Surplus
    have h (i : Fin r) : Finite {f : Full a i → ℕ // ∑ j, f j = d i - weight (base a) i} :=
      Finite.of_equiv _ (Sym.equivNatSumOfFintype (Full a i) _)
    infer_instance
  let g : good k x d → Valid k x N :=
    fun e => ⟨trim N e.val,fun h => e.property.2 ((test e.val).mpr h)⟩
  rw [← Nat.card_sigma, ← Nat.card_congr (Equiv.sigmaFiberEquiv g)]
  apply Nat.card_congr
  apply Equiv.sigmaCongrRight
  intro a
  let t := a.val
  let z (f : Surplus t d) := fill t (fun i => (f i).val)
  have ht (f : Surplus t d) : trim N (z f) = t := trim_fill _ _
  have hw (f : Surplus t d) : weight (z f) = d := by
    funext i
    rw [show z f = _ from rfl,weight_fill,(f i).property]
    exact Nat.add_sub_of_le ((weight_base_le t i).trans (hd i))
  have hz (f : Surplus t d) : z f ∈ good k x d := by
    refine ⟨hw f, fun h => a.property ?_⟩
    simpa only [ht] using (test (z f)).mp h
  let u : Surplus t d → {e // g e = a} :=
    fun f => ⟨⟨z f,hz f⟩,Subtype.ext (ht f)⟩
  apply Equiv.symm
  refine Equiv.ofBijective u ⟨?_,?_⟩
  · intro f b h
    have he : z f = z b := congrArg (fun v => v.val.val) h
    funext i
    apply Subtype.ext
    funext j
    have := congrFun (congrFun he i) j.val
    unfold z fill at this
    rw [dite_eq_left j.property,dite_eq_left j.property] at this
    exact Nat.add_left_cancel this
  · rintro ⟨⟨e,he,hb⟩,h⟩
    have he' : trim N e = t := congrArg Subtype.val h
    let f (i : Fin r) (j : Full t i) := e i j.val - N
    have hef : fill t f = e := by
      funext i j
      have hmin : min (e i j) N = (t i j).val :=
        congrArg Fin.val (congrFun (congrFun he' i) j)
      unfold fill f
      split
      · change (t i j).val + (e i j - N) = e i j
        omega
      · omega
    have hsum (i : Fin r) : ∑ j, f i j = d i - weight (base t) i := by
      have h' := weight_fill t f i
      rw [hef,he] at h'
      omega
    exact ⟨fun i => ⟨_,hsum i⟩,Subtype.ext (Subtype.ext hef)⟩

theorem rank_formula (test : ∀ e, bad k x e ↔ bad k x (base (trim N e)))
    {d : Fin r → ℕ} (hd : ∀ i, s*N ≤ d i) :
    Module.finrank k (Submodule.span k (value x '' {e | weight e = d})) =
      ∑ a : Valid k x N, ∏ i : Fin r,
        let m := d i - weight (base a.val) i
        Nat.choose (Fintype.card (Full a.val i) + m - 1) m := by
  rw [monomial_rank,rank_card test hd]
  apply Finset.sum_congr rfl
  intro a _
  rw [Nat.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Nat.card_congr (Sym.equivNatSumOfFintype (Full a.val i) _),
    Nat.card_eq_fintype_card,Sym.card_sym_eq_choose]

end BCHM.Session1.Multi
end
