module

public import Mathlib.Algebra.Order.Group.PiLex
public import Mathlib.Order.WellFoundedSet
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Tactic.Linarith

/-! Standard monomials in several sets of sections. The field elements
are compared only within one multidegree. Increasing every exponent by a
fixed vector preserves dependence on earlier monomials. -/
@[expose] public noncomputable section
open scoped Classical
namespace BCHM.Session1.Multi
variable {k F : Type*} [Field k] [Field F] [Algebra k F] {r s : ℕ}

abbrev Exponents (r s : ℕ) := Fin r → Fin s → ℕ

def weight (e : Exponents r s) (i : Fin r) := ∑ j, e i j
def value (x : Fin r → Fin s → F) (e : Exponents r s) :=
  ∏ i, ∏ j, x i j ^ e i j

def key (e : Exponents r s) : Lex (Fin r → Lex (Fin s → ℕ)) :=
  toLex (fun i => toLex (e i))

lemma key_injective : Function.Injective (key (r := r) (s := s)) := by
  intro e f h
  funext i
  exact congrArg (fun a : Lex (Fin r → Lex (Fin s → ℕ)) => ofLex (ofLex a i)) h

def earlier (x : Fin r → Fin s → F) (e : Exponents r s) :=
  {w | ∃ a : Exponents r s, weight a = weight e ∧ key a < key e ∧ value x a = w}

variable (k)
def bad (x : Fin r → Fin s → F) (e : Exponents r s) : Prop :=
  value x e ∈ Submodule.span k (earlier x e)

def good (x : Fin r → Fin s → F) (d : Fin r → ℕ) :=
  {e : Exponents r s | weight e = d ∧ ¬bad k x e}

lemma value_add (x : Fin r → Fin s → F) (e f : Exponents r s) :
    value x (e+f) = value x e * value x f := by
  simp [value,pow_add,Finset.prod_mul_distrib]

lemma weight_add (e f : Exponents r s) :
    weight (e+f) = weight e + weight f := by
  funext i
  simp [weight,Finset.sum_add_distrib]

lemma bad_mono (x : Fin r → Fin s → F) {e f : Exponents r s}
    (h : bad k x e) (hl : e ≤ f) : bad k x f := by
  obtain ⟨g,rfl⟩ : ∃ g : Exponents r s, f = e + g :=
    ⟨fun i j => f i j - e i j,funext fun i => funext fun j =>
      (Nat.add_sub_of_le (hl i j)).symm⟩
  unfold bad at *
  rw [value_add]
  generalize value x e = t at h ⊢
  induction h using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a,ha,he,rfl⟩ := hz
    refine Submodule.subset_span ⟨a+g,by rw [weight_add,weight_add,ha],?_,value_add _ _ _⟩
    exact add_lt_add_left he (key g)
  | zero => simp
  | add a b _ _ ih jh => rw [add_mul]; exact Submodule.add_mem _ ih jh
  | smul c a _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ih

lemma bounded_test (x : Fin r → Fin s → F) :
    ∃ N : ℕ, ∀ e : Exponents r s, bad k x e ↔ bad k x (fun i j => min (e i j) N) := by
  let T := {e : Exponents r s | bad k x e}
  have h := WellQuasiOrderedLE.finite_of_isAntichain (setOfPred_minimal_antichain (· ∈ T))
  let L (e : Exponents r s) := Finset.univ.sup (fun i => Finset.univ.sup (e i))
  refine ⟨h.toFinset.sup L, fun e => ⟨fun he => ?_,
    fun he => bad_mono k x he (fun i j => min_le_left _ _)⟩⟩
  obtain ⟨a,ha,hm⟩ := (Set.isPWO_of_wellQuasiOrderedLE T).exists_le_minimal (a := e) he
  refine bad_mono k x hm.1 (fun i j => le_min (ha i j) ?_)
  exact (Finset.le_sup (f := a i) (Finset.mem_univ j)).trans
    ((Finset.le_sup (f := fun i => Finset.univ.sup (a i)) (Finset.mem_univ i)).trans
      (Finset.le_sup (f := L) (h.mem_toFinset.mpr hm)))

lemma finite_weight (d : Fin r → ℕ) : {e : Exponents r s | weight e = d}.Finite := by
  let a (e : Fin r → Fin s → Fin (Finset.univ.sup d + 1)) : Exponents r s :=
    fun i j => (e i j).val
  apply (Set.finite_range a).subset
  intro e he
  have h (i : Fin r) (j : Fin s) : e i j ≤ Finset.univ.sup d := by
    have h' : e i j ≤ weight e i :=
      Finset.single_le_sum (f := e i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    rw [show weight e = d from he] at h'
    exact h'.trans (Finset.le_sup (Finset.mem_univ i))
  exact ⟨fun i j => ⟨_,Nat.lt_succ_of_le (h i j)⟩,rfl⟩

lemma independent (x : Fin r → Fin s → F) (d : Fin r → ℕ) :
    LinearIndependent k (fun e : good k x d => value x e.val) := by
  rw [linearIndependent_iff']
  intro S c hc i hi
  by_contra hne
  let T := S.filter fun i => c i ≠ 0
  have hT : T.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨hi,hne⟩⟩
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image T (fun a => key a.val) hT
  have hj' := (Finset.mem_filter.mp hj).2
  have he : ∑ i ∈ T, c i • value x i.val = 0 := by
    refine Eq.trans (Finset.sum_subset (Finset.filter_subset _ _) ?_) hc
    intro a ha hat
    have hzero : c a = 0 := Classical.byContradiction fun h => hat (Finset.mem_filter.mpr ⟨ha,h⟩)
    simp [hzero]
  rw [← Finset.add_sum_erase T _ hj] at he
  apply j.property.2
  have h : c j • value x j.val ∈ Submodule.span k (earlier x j.val) := by
    rw [eq_neg_of_add_eq_zero_left he]
    apply Submodule.neg_mem
    refine Submodule.sum_mem _ fun l hl => Submodule.smul_mem _ _ ?_
    obtain ⟨hlj,hl⟩ := Finset.mem_erase.mp hl
    have hlt : key l.val < key j.val :=
      lt_of_le_of_ne (hmax l hl) fun h => hlj (Subtype.ext (key_injective h))
    exact Submodule.subset_span ⟨l.val,l.property.1.trans j.property.1.symm,hlt,rfl⟩
  simpa only [bad,inv_smul_smul₀ hj'] using Submodule.smul_mem _ (c j)⁻¹ h

lemma monomial_rank (x : Fin r → Fin s → F) (d : Fin r → ℕ) :
    Module.finrank k (Submodule.span k (value x '' {e | weight e = d})) =
      Nat.card (good k x d) := by
  let E := {e : Exponents r s | weight e = d}
  have hE : E.Finite := finite_weight d
  have hG : (good k x d).Finite := hE.subset fun _ h => h.1
  let := hG.fintype
  let S := Submodule.span k (Set.range (fun e : good k x d => value x e.val))
  have hle : S ≤ Submodule.span k (value x '' E) := by
    apply Submodule.span_mono
    rintro _ ⟨e,rfl⟩
    exact ⟨e.val,e.property.1,rfl⟩
  have hrev : Submodule.span k (value x '' E) ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨e,he,rfl⟩
    have hw : WellFounded (fun i j : E => key i.val < key j.val) :=
      Set.wellFoundedOn_image.mp (hE.image key).isWF
    suffices h : ∀ e : E, value x e.val ∈ S from h ⟨e,he⟩
    intro a
    induction a using hw.induction with
    | h a ih =>
      by_cases h : bad k x a.val
      · refine (show Submodule.span k (earlier x a.val) ≤ S from ?_) h
        apply Submodule.span_le.mpr
        rintro _ ⟨b,hb,hle,rfl⟩
        exact ih ⟨b,hb.trans a.property⟩ hle
      exact Submodule.subset_span ⟨⟨a.val,a.property,h⟩,rfl⟩
  rw [← le_antisymm hle hrev,Nat.card_eq_fintype_card]
  exact finrank_span_eq_card (independent k x d)

end BCHM.Session1.Multi
