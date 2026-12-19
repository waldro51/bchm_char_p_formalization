module

public import BCHM.Session1.BBAffine
public import BCHM.Types.Quotient
import BCHM.Session1.BBLocal
import BCHM.Session1.BoundedAmple
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring

/-! An ample system of affine opens admits a very ample power. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical
universe u
namespace BCHM.BB
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X : Variety k} {H : Divisor X}

private theorem extendChart {s z : X.F} {U : X.S.Opens} [Nonempty U]
    (hs : Chart H s U) (hz : z ≠ 0) (hr : ∃ t : Γ(X.S,U), X.S.germToFunctionField U t = z) :
    ∀ᶠ n : ℕ in atTop, IsSection (n • H) ⊤ 1 (z*s^n) := by
  obtain ⟨t,ht⟩ := hr
  have ht0 : t ≠ 0 := by intro h; apply hz; rw [← ht, h, map_zero]
  obtain ⟨hs0,hs',_,he⟩ := hs
  have h (P : Prime X) : 0 ≤ (ord P s : ℝ) + H P := by
    simpa using (unroundedSectionTest _ _ _ _ hs0).mp hs' P trivial
  have hP (P : Prime X) : ∀ᶠ n : ℕ in atTop,
      0 ≤ (ord P z : ℝ) + (n : ℝ)*((ord P s : ℝ) + H P) := by
    by_cases hu : P.val ∈ U
    · have ho : 0 ≤ ord P z := by
        rw [← ht]
        exact Scheme.ord_algebraMap_section_nonneg (⟨P.val,hu⟩ : U) ht0
      exact Eventually.of_forall fun n => add_nonneg (by exact_mod_cast ho)
        (mul_nonneg (Nat.cast_nonneg n) (h P))
    have hp := (h P).lt_of_ne fun hh => hu ((he _).mpr
      (Bounded.generatesAtPrime hs0 (by simpa using hh.symm)))
    have ht := tendsto_natCast_atTop_atTop (R := ℝ) |>.atTop_mul_const hp
    exact (ht.eventually (eventually_ge_atTop (-(ord P z : ℝ)))).mono fun _ hn =>
      neg_le_iff_add_nonneg'.mp hn
  filter_upwards [(finiteOrderSupport z).eventually_all.mpr fun P _ => hP P] with n hn
  apply (unroundedSectionTest _ _ _ _ (mul_ne_zero hz (pow_ne_zero _ hs0))).mpr
  intro P _
  have hh : 0 ≤ (ord P z : ℝ) + (n : ℝ)*((ord P s : ℝ) + H P) := by
    by_cases h0 : ord P z = 0
    · simpa [h0] using mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (h P)
    exact hn P h0
  unfold ord at *
  rw [Scheme.ord_mul hz (pow_ne_zero _ hs0), Scheme.ord_pow, Finsupp.smul_apply, nsmul_eq_mul]
  push_cast
  linarith

theorem eventualVeryAmple (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (h : AffineSystem H) : ∀ᶠ n : ℕ in atTop, NV.VeryAmple (n • H) := by
  let D := H
  choose s U hxU hs using h.2
  have : ∀ x, Nonempty (U x) := fun x => ⟨⟨x, hxU x⟩⟩
  have hc (x : X.S) : ∃ S : Finset X.F, 1 ∈ S ∧
      (∀ z ∈ S, z ≠ 0 ∧ ∃ t : Γ(X.S,U x), X.S.germToFunctionField (U x) t = z) ∧
      ∀ y : Γ(X.S,U x), X.S.germToFunctionField (U x) y ∈ Algebra.adjoin k (S : Set X.F) := by
    have : Nonempty (U x) := this x
    obtain ⟨S,hS,hr⟩ := chartGenerators hp _ (hs x).2.2.1
    refine ⟨insert 1 S, Finset.mem_insert_self _ _, fun z hz => ?_, fun y => ?_⟩
    · rcases Finset.mem_insert.mp hz with rfl | hz
      · exact ⟨one_ne_zero,1,map_one (X.S.germToFunctionField _).hom⟩
      exact hS z hz
    · exact Algebra.adjoin_mono (show (S : Set X.F) ⊆ ↑(insert 1 S) from
        fun _ h => Finset.mem_insert_of_mem h) (hr y)
  choose S h1 hS hr using hc
  have := X.compact
  obtain ⟨I, hI⟩ := isCompact_univ.elim_finite_subcover
    (fun x => (U x : Set X.S)) (fun x => (U x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, hxU x⟩)
  have hall : ∀ᶠ n : ℕ in atTop, ∀ i ∈ I, ∀ z ∈ S i,
      IsSection (n • D) ⊤ 1 (z * s i ^ n) ∧ IsSection (n • D) ⊤ 1 (z^2 * s i ^ n) := by
    refine I.finite_toSet.eventually_all.mpr fun i _ =>
      (S i).finite_toSet.eventually_all.mpr fun z hz => ?_
    obtain ⟨hz0, t, ht⟩ := hS i z hz
    exact (extendChart (hs i) hz0 ⟨t, ht⟩).and
      (extendChart (hs i) (pow_ne_zero 2 hz0) ⟨t^2, by rw [map_pow, ht]⟩)
  filter_upwards [hall, eventually_gt_atTop 0] with n hn hn0
  let T := I.biUnion fun i => (S i).image (fun z => z * s i ^ n)
  let w := fun j => (T.equivFin.symm j).val
  have hw : Set.range w = (T : Set X.F) := by
    ext z
    constructor
    · rintro ⟨j,rfl⟩
      exact (T.equivFin.symm j).property
    · intro hz
      exact ⟨T.equivFin ⟨z,hz⟩, by simp [w]⟩
  have hmem (i) (hi : i ∈ I) (z) (hz : z ∈ S i) : z * s i^n ∈ T :=
    Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_image_of_mem _ hz⟩
  have hbase (i) (hi : i ∈ I) : s i^n ∈ T := by simpa using hmem i hi 1 (h1 i)
  have ht (u) (hu : u ∈ (T : Set X.F)) : u ≠ 0 ∧ IsSection (n • D) ⊤ 1 u := by
    obtain ⟨i,hi,h⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
    exact ⟨mul_ne_zero (hS i z hz).1 (pow_ne_zero _ (hs i).1), (hn i hi z hz).1⟩
  have gen (x : X.S) : ∃ u ∈ (T : Set X.F), GeneratesAt (n • D) 1 u x := by
    obtain ⟨i,hi,hx'⟩ := Set.mem_iUnion₂.mp (hI (Set.mem_univ x))
    exact ⟨_,hbase i hi, (((hs i).power hn0).2.2.2 x).mp hx'⟩
  refine ⟨(h.power hn0).1, T.card, w, fun j => ht _ (T.equivFin.symm j).property,
    fun x => ?_, fun j => ?_⟩
  · obtain ⟨u,hu,hg⟩ := gen x
    obtain ⟨j,rfl⟩ := (show u ∈ Set.range w from hw.symm ▸ hu)
    exact ⟨j,hg⟩
  · have hu : w j ∈ T := (T.equivFin.symm j).property
    obtain ⟨i,hi,h'⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨z,hz,he⟩ := Finset.mem_image.mp h'
    have hsq : IsSection (n • D) ⊤ 1 ((w j)^2 / (s i^n)) := by
      rw [← he, mul_pow, sq (s i^n), ← mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero _ (hs i).1)]
      exact (hn i hi z hz).2
    have heq : Set.range (fun l => w l / w j) = (· / w j) '' (T : Set X.F) := by
      rw [← hw, ← Set.range_comp]
      rfl
    simp only [heq]
    refine chartRing hx hp ht gen (hbase i hi) hu hsq (U i) (hs i).2.2.1
      ((hs i).power hn0).2.2.2 (fun y => ?_)
    refine Algebra.adjoin_mono ?_ (hr i y)
    intro a ha
    exact ⟨_, hmem i hi a ha, mul_div_cancel_right₀ a (pow_ne_zero _ (hs i).1)⟩

theorem veryAmplePower (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (ha : WithAffinePower H) : ∃ m : ℕ, 0 < m ∧ NV.VeryAmple (m • H) := by
  obtain ⟨m, hm, h⟩ := ha
  obtain ⟨n,hn,hv⟩ := ((eventually_gt_atTop 0).and (eventualVeryAmple hx hp h)).exists
  exact ⟨n*m,Nat.mul_pos hn hm,by rwa [mul_smul]⟩

end BCHM.BB
