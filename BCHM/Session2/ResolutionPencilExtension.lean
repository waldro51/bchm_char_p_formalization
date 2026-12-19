module

public import BCHM.Session2.ResolutionPencilLift
public import BCHM.Session2.ResolutionPencilNormalization
public import BCHM.Session2.ResolutionPencilRatiosLift
import BCHM.Session2.ResolutionComposite
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import BCHM.Session2.Sections
import BCHM.Session3.LocalFlips
import Mathlib.Tactic.Ring

/-! Simultaneous lifting to a sufficiently divisible ample twist on the
torus. The graded criterion lifts all large powers at once. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Comparison.PencilReturn
open Session1
variable {k : Type u} [Field k] {X Y W : Variety k} {r n : ℕ}

theorem local_of_section {D : Divisor X} {s : X.F} {U : X.S.Opens}
    (hs : IsSection D U n s) {x : X.S} (hx : x ∈ U) : Local (n • D) x s := by
  by_cases he : s = 0
  · exact .inl he
  exact .inr fun P hP => by simpa [nsmul_eq_mul] using
    (unroundedSectionTest _ _ _ _ he).mp hs P (hP.mem_open U.isOpen hx)

theorem globalSections [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (a : Modification X W) (hx : IsNormal X.S) (hw : IsAffine W.S)
    {F : Prime X} {D : Divisor X} (ha : Ample a.f D)
    (ν : Normalization F Y) (hl : Adjunction.LiftInTwo ν) (hq : QCartier F.divisor)
    (hz : D F = 0) {M : Divisor Y} (hr : Restriction ν.ι D M)
    (s : Fin r → Y.F) (hs : ∀ i, s i ≠ 0) (hn : 0 < n)
    (hsec : ∀ i, IsSection M ⊤ n (s i)) :
    ∃ d : ℕ, 0 < d ∧ ∀ i, s i ^ d ∈ Image ν ((n*d) • D) := by
  obtain ⟨h,hh,hc,_,he⟩ := hr
  choose U m hu hm ht using liftChart hp hx ν hl hq hz hc he s hs hsec
  have := X.compact
  have : CompactSpace F.locus := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  let V (x : F.locus) : Opens F.locus :=
    ⟨Subtype.val ⁻¹' (U x : Set X.S),(U x).isOpen.preimage continuous_subtype_val⟩
  obtain ⟨d,hd,hcov⟩ := Session3.Models.common_multiple V hu m hm
  have := isProper_of_isProjectiveMorphism a.f a.projective.1
  have hH : Cartier ((n*(h*d)) • D) := by
    rw [mul_smul,mul_smul,smul_comm h d]
    exact cartierNat (cartierNat hc _) _
  have hA := Resolution.ample_cartier _ hH (π := a.f) (by
    simpa only [Nat.cast_smul_eq_nsmul] using Session3.Glue.scale ha
      (Nat.cast_pos.mpr (Nat.mul_pos hn (Nat.mul_pos hh hd)) : (0 : ℝ) < ((n*(h*d) : ℕ) : ℝ)))
  have hres (i) (y : Y.S) : s i ^ (h*d) ∈ LocalImage ν ((n*(h*d)) • D) (ν.ι y) := by
    obtain ⟨x,hx',hd'⟩ := hcov ⟨ν.ι y,(image ν).le ⟨_,rfl⟩⟩
    obtain ⟨u,hu'⟩ := ht x d hd' i
    refine ⟨u,?_,hu'.2.1⟩
    rw [← Nat.mul_assoc,Nat.mul_comm n]
    exact local_of_section hu'.1 hx'
  choose N hN using fun i => liftEventually hx a hA (by simp [hz]) ν
    (pow_ne_zero _ (hs i)) (hres i)
  let q := Finset.univ.sup N + 1
  have hq : 0 < q := Nat.succ_pos _
  refine ⟨h*d*q,Nat.mul_pos (Nat.mul_pos hh hd) hq,fun i => ?_⟩
  have hi := hN i q ((Finset.le_sup (Finset.mem_univ i)).trans (Nat.le_succ _))
  rw [pow_mul,← Nat.mul_assoc n, Nat.mul_comm _ q,mul_smul]
  exact hi

theorem powerSections {M : Divisor X} {s : X.F} (hs : s ≠ 0)
    (h : IsSection M ⊤ n s) (d : ℕ) : s^d ∈ Sections ((n*d) • M) := by
  intro x
  refine .inr fun P _ => ?_
  have h' := mul_nonneg (Nat.cast_nonneg d : 0 ≤ (d : ℝ))
    ((unroundedSectionTest _ _ _ _ hs).mp h P trivial)
  simp only [ord,Scheme.ord_pow,Int.cast_mul,Int.cast_natCast,Finsupp.nsmul_apply,
    nsmul_eq_mul,Nat.cast_mul]
  unfold ord at h'
  rw [mul_add] at h'
  simpa [mul_comm,mul_left_comm,mul_assoc] using h'

theorem powerGenerates {M : Divisor X} {s : X.F} {x : X.S}
    (h : GeneratesAt M n s x) (d : ℕ) : GeneratesAt M (n*d) (s^d) x := by
  obtain ⟨hs,U,hu,he⟩ := h
  refine ⟨pow_ne_zero _ hs,U,hu,fun P hP => ?_⟩
  have h' := he P hP
  unfold ord at h'
  rw [ord,Scheme.ord_pow,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
  rw [eq_neg_of_add_eq_zero_left h']
  ring

end BCHM.Comparison.PencilReturn
end
end
