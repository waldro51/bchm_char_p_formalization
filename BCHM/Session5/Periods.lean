module
public import BCHM.Session5.Weights
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Ring

/-!
A module of monomials fT^a with f in degree ar+j over an algebra
generated in degree one. From finite generation we recover finite
generation in degree zero and the multiplication assertion in high degree.
-/
@[expose] public section
noncomputable section
open Polynomial
open scoped Classical
universe u
namespace BCHM.Residues
variable {R F : Type u} [CommRing R] [CommRing F] [Algebra R F]

def products (P Q : Set F) (x : F) : Prop :=
  ∃ (n : ℕ) (f g : Fin n → F), (∀ i, f i ∈ P ∧ g i ∈ Q) ∧ x = ∑ i, f i * g i

variable {P Q : Set F} {x y : F}

theorem products.zero : products P Q 0 :=
  ⟨0, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, by simp⟩

theorem products.mul (hx : x ∈ P) (hy : y ∈ Q) : products P Q (x*y) :=
  ⟨1, fun _ => x, fun _ => y, fun _ => ⟨hx,hy⟩, by simp⟩

theorem products.add (hx : products P Q x) (hy : products P Q y) : products P Q (x+y) := by
  obtain ⟨m, f, g, hf, rfl⟩ := hx
  obtain ⟨n, t, v, ht, rfl⟩ := hy
  refine ⟨m+n, Fin.append f t, Fin.append g v, ?_, ?_⟩
  · intro i
    cases i using Fin.addCases <;> simp [hf,ht]
  · rw [Fin.sum_univ_add]
    simp

theorem products.smul (hx : products P Q x) (c : R) (h : ∀ z ∈ P, c • z ∈ P) :
    products P Q (c • x) := by
  obtain ⟨m,f,g,hf,rfl⟩ := hx
  exact ⟨m, fun i => c • f i, g, fun i => ⟨h _ (hf i).1, (hf i).2⟩,
    by simp only [Finset.smul_sum, smul_mul_assoc]⟩

def progression (S : ℕ → Set F) (r j : ℕ) : Set F[X] :=
  {p | ∃ a : ℕ, ∃ x ∈ S (a*r+j), monomial a x = p}

theorem spanPeriodInduction (T : Set F) (G : Set F[X]) (P : F[X] → Prop)
    (hG : ∀ g ∈ G, P g) (hz : P 0) (ha : ∀ p q, P p → P q → P (p+q))
    (hs : ∀ (c : R) p, P p → P (c • p))
    (ht : ∀ x ∈ T, ∀ p, P p → P (C x * X * p))
    {p : F[X]} (hp : p ∈ Submodule.span (weight R T) G) : P p := by
  induction hp using Submodule.span_induction with
  | mem g hg => exact hG _ hg
  | zero => exact hz
  | add p q _ _ hp hq => exact ha _ _ hp hq
  | smul a p _ hp =>
    suffices h : ∀ a ∈ weight R T, ∀ p, P p → P (a*p) from h a.val a.property p hp
    intro t h
    unfold weight at h
    induction h using Algebra.adjoin_induction with
    | mem t h =>
      obtain ⟨x,hx,rfl⟩ := h
      exact ht x hx
    | algebraMap c =>
      intro p hp
      rw [← Algebra.smul_def]
      exact hs _ _ hp
    | add a b _ _ h k =>
      intro p hp
      rw [add_mul]
      exact ha _ _ (h _ hp) (k _ hp)
    | mul a b _ _ h k =>
      intro p hp
      rw [mul_assoc]
      exact h _ (k _ hp)

theorem periodData (R : Type u) [CommRing R] [Algebra R F] (S : ℕ → Set F)
    (hz : ∀ m, 0 ∈ S m) (ha : ∀ m, ∀ x ∈ S m, ∀ y ∈ S m, x+y ∈ S m)
    (hs : ∀ m, ∀ (c : R), ∀ x ∈ S m, c • x ∈ S m)
    (hm : ∀ r m, ∀ x ∈ S r, ∀ y ∈ S m, x*y ∈ S (r+m))
    (r j : ℕ) {T : Set F} (ht : T ⊆ S r)
    (hfg : (Submodule.span (weight R T) (progression S r j)).FG) :
    (∃ (n : ℕ) (G : Fin n → F), (∀ i, G i ∈ S j) ∧ ∀ x ∈ S j,
      ∃ a : Fin n → R, x = ∑ i, a i • G i) ∧
    (∃ N : ℕ, ∀ a ≥ N, ∀ x ∈ S ((a+1)*r+j), products (S r) (S (a*r+j)) x) := by
  obtain ⟨G,hg,hG⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp hfg
  let E : Set F := (fun p : F[X] => p.coeff 0) '' (G : Set F[X])
  let N := G.sup Polynomial.natDegree
  let Good (p : F[X]) := (∀ a, p.coeff a ∈ S (a*r+j)) ∧
    p.coeff 0 ∈ Submodule.span R E ∧
    ∀ a ≥ N, products (S r) (S (a*r+j)) (p.coeff (a+1))
  have hgood : ∀ p ∈ Submodule.span (weight R T) (G : Set F[X]), Good p := by
    intro p hp
    refine spanPeriodInduction T _ Good ?_ ?_ ?_ ?_ ?_ hp
    · intro g h
      refine ⟨?_, Submodule.subset_span ⟨g,h,rfl⟩, ?_⟩
      · obtain ⟨a,x,hx,rfl⟩ := hg h
        intro b
        by_cases he : a = b
        · subst b; simpa
        · simpa [coeff_monomial, he] using hz (b*r+j)
      · intro a hn
        have hle : g.natDegree ≤ N := Finset.le_sup h
        rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (hle.trans hn))]
        exact products.zero
    · exact ⟨fun a => by simpa using hz (a*r+j), by simp, fun _ _ => by simp [products.zero]⟩
    · rintro p q ⟨hp,hp',hp''⟩ ⟨hq,hq',hq''⟩
      refine ⟨fun a => ?_, ?_, fun a h => ?_⟩ <;> rw [coeff_add]
      · exact ha _ _ (hp _) _ (hq _)
      · exact Submodule.add_mem _ hp' hq'
      · exact (hp'' a h).add (hq'' a h)
    · rintro c p ⟨hp,hp',hp''⟩
      refine ⟨fun a => ?_, ?_, fun a h => ?_⟩ <;> rw [AddMonoidAlgebra.coeff_smul_apply]
      · exact hs _ c _ (hp _)
      · exact Submodule.smul_mem _ c hp'
      · exact (hp'' a h).smul c (hs _ c)
    · rintro t ht' p ⟨hp,_,_⟩
      rw [mul_assoc]
      refine ⟨fun a => ?_, ?_, fun a _ => ?_⟩
      · cases a with
        | zero => simpa using hz j
        | succ a =>
          rw [coeff_C_mul, coeff_X_mul, show (a+1)*r+j = r+(a*r+j) by ring]
          exact hm _ _ _ (ht ht') _ (hp _)
      · simp
      · rw [coeff_C_mul, coeff_X_mul]
        exact products.mul (ht ht') (hp a)
  have he : E ⊆ S j := by
    rintro _ ⟨p,hp,rfl⟩
    simpa using (hgood p (Submodule.subset_span hp)).1 0
  have hmono (a : ℕ) (x : F) (hx : x ∈ S (a*r+j)) : Good (monomial a x) := by
    apply hgood
    rw [← hG]
    exact Submodule.subset_span ⟨a,x,hx,rfl⟩
  constructor
  · obtain ⟨n, g, hg⟩ := (show E.Finite from G.finite_toSet.image _).fin_embedding
    refine ⟨n, g, fun i => he (hg ▸ Set.mem_range_self i), fun x hx => ?_⟩
    have hx' : x ∈ Submodule.span R E := by simpa using (hmono 0 x (by simpa)).2.1
    rw [← hg] at hx'
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hx'
    exact ⟨a,ha.symm⟩
  · exact ⟨N, fun a ha x hx => by simpa using (hmono (a+1) x hx).2.2 a ha⟩

end BCHM.Residues
end
end
