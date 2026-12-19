module

public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic.Push

/-! Stabilization of iterated images of inverse Frobenius linear operators.

We work with the intersection of the images. A scalar taking one term
into the next has square taking that term into the intersection. For a
general descending sequence in a Noetherian module, we find such a
scalar outside a minimal prime over the eventual annihilator modulo
the intersection. The latter argument uses cyclic factors and avoids
localizing the operator. -/

@[expose] public section
namespace BCHM.Comparison.CartierImage

variable {R M : Type*} [CommRing R] [IsNoetherianRing R]
  [AddCommGroup M] [Module R M]

open Submodule

/-- Choose an element with prime annihilator in the given subquotient. -/
private theorem primeFactor (U F : Submodule R M) (h : ¬F ≤ U) :
    ∃ x ∈ F, x ∉ U ∧ (U.colon {x}).IsPrime := by
  obtain ⟨x, hx, hxu⟩ := Set.not_subset.mp (show ¬(F : Set M) ⊆ U from h)
  obtain ⟨_, ⟨y, hy, hyu, rfl⟩, hmax⟩ :=
    set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian R R)
      {I | ∃ y ∈ F, y ∉ U ∧ I = U.colon {y}} ⟨_, x, hx, hxu, rfl⟩
  refine ⟨y, hy, hyu, ?_, fun {a b} hab => or_iff_not_imp_left.mpr fun ha => ?_⟩
  · intro ht
    have h1 : (1 : R) ∈ U.colon {y} := by rw [ht]; trivial
    exact hyu (by simpa using mem_colon_singleton.mp h1)
  · have hle : U.colon {y} ≤ U.colon {a • y} := by
      intro r hr
      rw [mem_colon_singleton, smul_comm]
      exact U.smul_mem _ (mem_colon_singleton.mp hr)
    have he := hle.eq_of_not_lt (hmax _ ⟨a • y, F.smul_mem _ hy, mt mem_colon_singleton.mpr ha, rfl⟩)
    rw [he, mem_colon_singleton, smul_comm, smul_smul]
    exact mem_colon_singleton.mp hab

omit [IsNoetherianRing R] in
/-- Either the new cyclic factor eventually disappears, or it can be
moved into each next term, up to U, by multiplication outside p. -/
private theorem factorStep (F : ℕ → Submodule R M) (hf : Antitone F)
    (U : Submodule R M) (x : M) (p : Ideal R)
    (hn : p ≠ ⊤) (hp : p ≤ U.colon {x} ∨ ¬U.colon {x} ≤ p) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ s ∉ p, ∀ y ∈ F n ⊓ (U ⊔ R ∙ x), s • y ∈ F (n+1) ⊔ U := by
  by_cases h : ∃ N, F N ⊓ (U ⊔ R ∙ x) ≤ U
  · obtain ⟨N, hN⟩ := h
    refine ⟨N, fun n hne => ⟨1, (Ideal.ne_top_iff_one _).mp hn, fun y hy => ?_⟩⟩
    rw [one_smul]
    exact Submodule.mem_sup_right (hN ⟨hf hne hy.1, hy.2⟩)
  push Not at h
  refine ⟨0, fun n _ => ?_⟩
  have hstep : ∃ s ∉ p, s • x ∈ F (n+1) ⊔ U := by
    rcases hp with hp | hp
    · obtain ⟨w, hw, hwu⟩ := Set.not_subset.mp
        (show ¬((F (n+1) ⊓ (U ⊔ R ∙ x) : Submodule R M) : Set M) ⊆ U from h (n+1))
      obtain ⟨b, hb, c, hc, he⟩ := mem_sup.mp hw.2
      obtain ⟨s, rfl⟩ := mem_span_singleton.mp hc
      refine ⟨s, fun hs => hwu (he ▸ U.add_mem hb (mem_colon_singleton.mp (hp hs))), ?_⟩
      rw [eq_sub_of_add_eq' he]
      exact sub_mem (show w ∈ F (n+1) ⊔ U from Submodule.mem_sup_left hw.1) (Submodule.mem_sup_right hb)
    · obtain ⟨s, hs, hs'⟩ := Set.not_subset.mp
        (show ¬(U.colon {x} : Set R) ⊆ p from hp)
      exact ⟨s, hs', Submodule.mem_sup_right (mem_colon_singleton.mp hs)⟩
  obtain ⟨s, hs, he⟩ := hstep
  refine ⟨s, hs, fun y hy => ?_⟩
  obtain ⟨b, hb, c, hc, rfl⟩ := mem_sup.mp hy.2
  obtain ⟨a, rfl⟩ := mem_span_singleton.mp hc
  rw [smul_add, smul_comm s a]
  exact add_mem (Submodule.mem_sup_right (U.smul_mem _ hb)) (smul_mem _ a he)

variable [Module.Finite R M]

/-- An antitone sequence stabilizes at the generic points of its support
modulo its intersection. The multiplier may depend on the chosen index. -/
private theorem genericStep (F : ℕ → Submodule R M) (hf : Antitone F)
    (B : Submodule R M) (k : ℕ) (p : Ideal R) (hp : p ∈ (B.colon (F k)).minimalPrimes) :
    ∀ l : ℕ, ∃ n ≥ l, ∃ r ∉ p, ∀ y ∈ F n, r • y ∈ F (n+1) ⊔ B := by
  let good (U : Submodule R M) :=
    ∀ l : ℕ, ∃ n ≥ l, ∃ r ∉ p, ∀ y ∈ F n, r • y ∈ F (n+1) ⊔ U
  change good B
  by_contra hb
  obtain ⟨U, ⟨hbu, hu⟩, hmax⟩ := set_has_maximal_iff_noetherian.mpr
    (inferInstance : IsNoetherian R M) {U | B ≤ U ∧ ¬ good U} ⟨B, le_rfl, hb⟩
  have hfu : ¬ F k ≤ U := by
    intro h
    apply hu
    intro l
    refine ⟨max k l, le_max_right _ _, 1, hp.1.1.one_notMem, fun y hy => ?_⟩
    rw [one_smul]
    exact mem_sup_right (h (hf (le_max_left _ _) hy))
  obtain ⟨x, hx, hxu, hprime⟩ := primeFactor U (F k) hfu
  have hle : B.colon (F k) ≤ U.colon {x} := colon_mono hbu (Set.singleton_subset_iff.mpr hx)
  have hv : good (U ⊔ R ∙ x) := by
    by_contra hn
    exact hmax _ ⟨hbu.trans le_sup_left, hn⟩
      (lt_of_le_not_ge le_sup_left fun h => hxu (h (mem_sup_right (mem_span_singleton_self x))))
  have he : p ≤ U.colon {x} ∨ ¬ U.colon {x} ≤ p := by
    exact or_iff_not_imp_right.mpr fun h => hp.2 ⟨hprime, hle⟩ (not_not.mp h)
  obtain ⟨N, hN⟩ := factorStep F hf U x p hp.1.1.ne_top he
  apply hu
  intro l
  obtain ⟨n, hn, r, hr, hr'⟩ := hv (max N l)
  obtain ⟨s, hs, hs'⟩ := hN n (le_trans (le_max_left _ _) hn)
  refine ⟨n, le_trans (le_max_right _ _) hn, s*r, hp.1.1.mul_notMem hs hr, fun y hy => ?_⟩
  obtain ⟨a, ha, b, hb', heq⟩ := mem_sup.mp (hr' y hy)
  have hbn : b ∈ F n := by
    rw [eq_sub_of_add_eq' heq]
    exact (F n).sub_mem ((F n).smul_mem r hy) (hf (Nat.le_succ n) ha)
  rw [mul_smul, ← heq, smul_add]
  exact add_mem (mem_sup_left ((F _).smul_mem s ha)) (hs' b ⟨hbn, hb'⟩)

/-- A square bound on all the successive annihilators gives stabilization. -/
private theorem stabilizes (F : ℕ → Submodule R M) (hf : Antitone F)
    (hs : ∀ n (r : R), (∀ x ∈ F n, r • x ∈ F (n+1)) →
      ∀ x ∈ F n, (r^2) • x ∈ ⨅ j, F j) :
    ∃ n : ℕ, ∀ m ≥ n, F m = F n := by
  let B := ⨅ j, F j
  let I : ℕ →o Ideal R :=
    ⟨fun n => B.colon (F n), fun _ _ h => colon_mono le_rfl (hf h)⟩
  obtain ⟨k, hk⟩ := monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian R R) I
  have he : I k = ⊤ := by
    by_contra hn
    obtain ⟨p, hp⟩ := Ideal.nonempty_minimalPrimes hn
    obtain ⟨n, hkn, r, hr, hr'⟩ := genericStep F hf B k p hp k
    have hle : B ≤ F (n+1) := iInf_le _ _
    have hmem : r^2 ∈ I n := mem_colon.mpr
      (hs n r fun x hx => (sup_le le_rfl hle) (hr' x hx))
    rw [← hk n hkn] at hmem
    exact hr (hp.1.1.mem_of_pow_mem 2 (hp.1.2 hmem))
  have hkb : F k ≤ B := colon_eq_top_iff_le.mp he
  exact ⟨k, fun m hm => le_antisymm (hf hm) (hkb.trans (iInf_le _ m))⟩

variable {q : ℕ} (C : M →+ M) (hC : ∀ r : R, ∀ x : M, C ((r^q) • x) = r • C x)

private def step (C : M →+ M) (hC : ∀ r : R, ∀ x : M, C ((r^q) • x) = r • C x) (U : Submodule R M) : Submodule R M where
  carrier := C '' (U : Set M)
  zero_mem' := ⟨0, U.zero_mem, map_zero C⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a+b, U.add_mem ha hb, map_add C a b⟩
  smul_mem' := by
    rintro r _ ⟨a, ha, rfl⟩
    exact ⟨(r^q) • a, U.smul_mem _ ha, hC r a⟩

include hC in
/-- Stabilization requires only the exponent bound and the twisting law. -/
theorem stable (hq : 2 ≤ q) :
    ∃ n : ℕ, ∀ m ≥ n, Set.range ((⇑C)^[m]) = Set.range ((⇑C)^[n]) := by
  let F : ℕ → Submodule R M := Nat.rec (motive := fun _ => Submodule R M) ⊤ (fun _ U => step C hC U)
  have eq (n : ℕ) : SetLike.coe (F n) = Set.range ((⇑C)^[n]) := by
    induction n with
    | zero => exact Set.range_id.symm
    | succ n ih =>
      change C '' SetLike.coe (F n) = _
      rw [ih, Function.iterate_succ', Set.range_comp]
  have anti : Antitone F := by
    apply antitone_nat_of_succ_le
    intro n
    induction n with
    | zero => exact le_top
    | succ n ih =>
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨y, ih hy, rfl⟩
  have hs (n : ℕ) (r : R) (h : ∀ x ∈ F n, r • x ∈ F (n+1)) :
      ∀ x ∈ F n, (r^2) • x ∈ ⨅ j, F j := by
    have aux (l : ℕ) : ∀ x ∈ F n, (r^2) • x ∈ F (n+l) := by
      induction l with
      | zero => exact fun x hx => (F n).smul_mem _ hx
      | succ l ih =>
        intro x hx
        obtain ⟨y, hy, he⟩ := h x hx
        refine ⟨(r^q) • y, ?_, ?_⟩
        · rw [show r^q = r^(q-2+2) from congrArg (r^·) (by omega), pow_add, mul_smul]
          exact (F _).smul_mem _ (ih y hy)
        · rw [hC, he, pow_two, mul_smul]
    intro x hx
    exact (mem_iInf F).mpr fun j => anti (Nat.le_add_left j n) (aux j x hx)
  obtain ⟨n, hn⟩ := stabilizes F anti hs
  exact ⟨n, fun m hm => by rw [← eq m, ← eq n, hn m hm]⟩

end BCHM.Comparison.CartierImage
end
