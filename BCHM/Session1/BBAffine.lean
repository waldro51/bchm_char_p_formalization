module

public import BCHM.Session1.FrameRelations
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Passing to a common power of an ample system, and products of systems. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BB
variable {k : Type u} [Field k] {X Y : Variety k} {H G : Divisor X}

def Chart (H : Divisor X) (s : X.F) (U : X.S.Opens) : Prop :=
  s ≠ 0 ∧ IsSection H ⊤ 1 s ∧ IsAffineOpen U ∧
    ∀ x : X.S, x ∈ U ↔ GeneratesAt H 1 s x

def AffineSystem (H : Divisor X) : Prop :=
  Cartier H ∧ ∀ x : X.S, ∃ (s : X.F) (U : X.S.Opens), x ∈ U ∧ Chart H s U

def WithAffinePower (H : Divisor X) : Prop :=
  ∃ m : ℕ, 0 < m ∧ AffineSystem (m • H)

private theorem powerOrder (H : Divisor X) {s : X.F} (_hs : s ≠ 0)
    (m n : ℕ) (P : Prime X) :
    (ord P (s^n) : ℝ) + (↑(1:ℕ) : ℝ) * ((n*m) • H) P =
      n * ((ord P s : ℝ) + (m : ℝ) * H P) := by
  simp [ord, Scheme.ord_pow, Finsupp.smul_apply, nsmul_eq_mul]
  ring

theorem powerChart {s : X.F} {U : X.S.Opens} {m n : ℕ} (hn : 0 < n)
    (hs : s ≠ 0) (hs' : IsSection H ⊤ m s) (hU : IsAffineOpen U)
    (he : ∀ x : X.S, x ∈ U ↔ GeneratesAt H m s x) :
    Chart ((n*m) • H) (s^n) U := by
  have hs0 := pow_ne_zero n hs
  refine ⟨hs0, (unroundedSectionTest _ _ _ _ hs0).mpr (fun P _ => ?_), hU, fun x => ?_⟩
  · rw [powerOrder H hs m n]
    exact mul_nonneg (Nat.cast_nonneg _) ((unroundedSectionTest H ⊤ m _ hs).mp hs' P trivial)
  rw [he]
  constructor
  · rintro ⟨_, V, hv, h⟩
    exact ⟨hs0, V, hv, fun P hP => by rw [powerOrder H hs m n, h P hP, mul_zero]⟩
  · rintro ⟨_, V, hv, h⟩
    refine ⟨hs, V, hv, fun P hP => ?_⟩
    have he := h P hP
    rw [powerOrder H hs m n] at he
    exact (mul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr hn.ne')

theorem Chart.power {s : X.F} {U : X.S.Opens} (h : Chart H s U) {n : ℕ} (hn : 0 < n) :
    Chart (n • H) (s^n) U := by
  simpa only [Nat.mul_one] using powerChart hn h.1 h.2.1 h.2.2.1 h.2.2.2

theorem AffineSystem.power (h : AffineSystem H) {n : ℕ} (hn : 0 < n) :
    AffineSystem (n • H) := by
  refine ⟨?_, fun x => ?_⟩
  · intro x
    obtain ⟨U, a, hu, ha, he⟩ := h.1 x
    refine ⟨U, a^n, hu, pow_ne_zero _ ha, fun P hP => ?_⟩
    simp [ord, he P hP, nsmul_eq_mul]
  · obtain ⟨s, U, hx, hs⟩ := h.2 x
    exact ⟨s^n, U, hx, hs.power hn⟩

theorem affinePower {π : X.S ⟶ Y.S} (hy : IsIso Y.toSpec)
    (ha : AmpleCartier π H) : WithAffinePower H := by
  have := IsAffine.of_isIso Y.toSpec
  have hx (x : X.S) : ∃ (m : ℕ) (f : X.F) (U : X.S.Opens), 0 < m ∧ f ≠ 0 ∧
      IsSection H ⊤ m f ∧ x ∈ U ∧ IsAffineOpen U ∧ ∀ y : X.S, y ∈ U ↔ GeneratesAt H m f y := by
    obtain ⟨m,f,U,hm,hf,hx,hU,h⟩ := ha.2 ⟨⊤,isAffineOpen_top _⟩ x trivial
    exact ⟨m,f,U,hm,((h x).mp hx).2.1,hf,hx,hU,fun y =>
      ⟨fun hy => ((h y).mp hy).2, fun hg => (h y).mpr ⟨trivial,hg⟩⟩⟩
  choose m f U hm hn hf hx hU hg using hx
  have := X.compact
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover
    (fun x => (U x : Set X.S)) (fun x => (U x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, hx x⟩)
  let d := ∏ x ∈ S, m x
  have hd : 0 < d := Finset.prod_pos fun x _ => hm x
  refine ⟨d, hd, ?_, fun x => ?_⟩
  · intro x
    obtain ⟨W, u, hW, hu, he⟩ := ha.1 x
    refine ⟨W, u ^ d, hW, pow_ne_zero _ hu, fun P hP => ?_⟩
    simp [ord, he P hP, nsmul_eq_mul]
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ x))
  obtain ⟨n, he⟩ := (show m y ∣ d from Finset.dvd_prod_of_mem m hy)
  have hn' : 0 < n := Nat.pos_of_ne_zero fun h => hd.ne' (by rw [he, h, Nat.mul_zero])
  rw [he, Nat.mul_comm]
  exact ⟨_, _, hxy, powerChart hn' (hn y) (hf y) (hU y) (hg y)⟩

theorem AffineSystem.add (hp : IsHProjective X.toSpec)
    (h : AffineSystem H) (g : AffineSystem G) : AffineSystem (H+G) := by
  have := isProper_of_isProjectiveMorphism X.toSpec hp
  refine ⟨Session1.cartier_add h.1 g.1, fun x => ?_⟩
  obtain ⟨s, U, hx, hs, hs', hU, he⟩ := h.2 x
  obtain ⟨t, V, hx', ht, ht', hV, hf⟩ := g.2 x
  have ha : IsAffineOpen (U ⊓ V) :=
    (isAffineHom_diagonal_iff (f := X.toSpec)).mp (by infer_instance)
      ⊤ (isAffineOpen_top _) U (by simp) V (by simp) hU hV
  have hp (P : Prime X) :
      (ord P (s*t) : ℝ) + (↑(1:ℕ) : ℝ) * (H+G) P =
        ((ord P s : ℝ) + (↑(1:ℕ) : ℝ) * H P) + ((ord P t : ℝ) + (↑(1:ℕ) : ℝ) * G P) := by
    rw [ord, ord, ord, Scheme.ord_mul hs ht, Int.cast_add, Finsupp.add_apply]
    ring
  have hsP (P) := (unroundedSectionTest _ _ _ _ hs).mp hs' P trivial
  have htP (P) := (unroundedSectionTest _ _ _ _ ht).mp ht' P trivial
  refine ⟨s*t, U ⊓ V, ⟨hx, hx'⟩, mul_ne_zero hs ht,
    (unroundedSectionTest _ _ _ _ (mul_ne_zero hs ht)).mpr (fun P _ => by
      rw [hp]; exact add_nonneg (hsP P) (htP P)), ha, fun y => ?_⟩
  constructor
  · rintro ⟨h₁,h₂⟩
    obtain ⟨_, W, hw, hw'⟩ := (he y).mp h₁
    obtain ⟨_, Z, hz, hz'⟩ := (hf y).mp h₂
    exact ⟨mul_ne_zero hs ht, W ⊓ Z, ⟨hw,hz⟩, fun P hP => by
      rw [hp, hw' P hP.1, hz' P hP.2, add_zero]⟩
  · rintro ⟨_, W, hw, hw'⟩
    have hn (P : Prime X) (hP : P.val ∈ W) :=
      (add_eq_zero_iff_of_nonneg (hsP P) (htP P)).mp ((hp P).symm.trans (hw' P hP))
    exact ⟨(he y).mpr ⟨hs, W, hw, fun P hP => (hn P hP).1⟩,
      (hf y).mpr ⟨ht, W, hw, fun P hP => (hn P hP).2⟩⟩

theorem WithAffinePower.add (hp : IsHProjective X.toSpec)
    (h : WithAffinePower H) (g : WithAffinePower G) : WithAffinePower (H+G) := by
  obtain ⟨m, hm, h⟩ := h
  obtain ⟨n, hn, g⟩ := g
  refine ⟨m*n, Nat.mul_pos hm hn, ?_⟩
  rw [smul_add, mul_smul, mul_smul, smul_comm m n H]
  exact AffineSystem.add hp (h.power hn) (g.power hm)

theorem WithAffinePower.power (h : WithAffinePower H) {n : ℕ} (hn : 0 < n) :
    WithAffinePower (n • H) := by
  obtain ⟨m, hm, h⟩ := h
  exact ⟨m, hm, by rw [smul_comm]; exact h.power hn⟩

end BCHM.BB
