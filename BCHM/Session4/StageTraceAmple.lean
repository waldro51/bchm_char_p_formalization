module

public import BCHM.Session4.InductionBound
public import BCHM.Session4.StageDifferentFraction
public import BCHM.Session4.PointDegrees
public import BCHM.Session4.StageOneComponent
import BCHM.Session4.DirRepresentative
import BCHM.Session4.StageRestrict
import BCHM.Session4.ExPullback
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
open Session1 Session4 Directed
variable {k : Type u} [Field k] [IsAlgClosed k] {X U : Variety k}
    {π : X.S ⟶ U.S} {K B : Divisor X} {P : Prime X} {p : ℕ} [InductionBound.{u} p] [CharP k p]

private theorem shrinkTrace {A D : Divisor X} (hA : Cartier A)
    (hample : Ample π A) (he : 0 ≤ A) (hD : 0 ≤ D) (hsub : support A ⊆ support D) :
    ∃ A' : Divisor X, QCartier A' ∧ Ample π A' ∧ 0 ≤ A' ∧ A' ≤ D := by
  obtain ⟨m,hm,h⟩ := orderBound hD hsub
  have hpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have heq (L : Divisor X) : (m : ℝ)⁻¹ • (m • L) = L := by
    rw [← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ hpos.ne']
  refine ⟨(m : ℝ)⁻¹ • A,⟨m,hm,?_⟩,ampleScale hample (inv_pos.mpr hpos),
    smul_nonneg (inv_pos.mpr hpos).le he,?_⟩
  · rw [← Nat.cast_smul_eq_nsmul ℝ,smul_inv_smul₀ hpos.ne']
    exact hA
  exact (smul_le_smul_of_nonneg_left h (inv_pos.mpr hpos).le).trans_eq (heq D)

set_option maxHeartbeats 1400000 in
/-- Restrict a Cartier multiple of the chosen ample part to the normalization.
Its trace lies entirely in the positive fractional part of the different.
A smaller rational multiple then fits coefficient by coefficient. -/
theorem traceAmplePart (hp : p.Prime) (hr : InScope p X) (hf : QFactorial X)
    (hπ : ProjectiveOver π) (h : Dlt K (P.divisor+B)) (hb : 0 ≤ B)
    (ha : HasAmplePart π (P.divisor+B)) {N : PrimeNormalization P}
    (hν : ProjectiveOver N.ν) {L G : Divisor N.T} (hg : IsDifferent N K B L G)
    (hl : LC L G) (hfloor : FloorLocus G = N.ν ⁻¹' FloorLocus B) :
    HasAmplePart (N.ν ≫ π) G := by
  obtain ⟨A,⟨m,hm,hA⟩,hamp,he,hsub⟩ := ha
  have hx := h.1.2.1.1
  have hApos (R : Prime X) (hR : R ∈ A.support) : 0 < B R ∧ B R ≠ 1 := by
    have hA' : 0 < A R := lt_of_le_of_ne (he R) (Finsupp.mem_support_iff.mp hR).symm
    have hd := hA'.trans_le (hsub R)
    by_cases hp' : P = R
    · subst R
      simp [Floor,Prime.divisor,hg.1] at hd
    simp only [Finsupp.sub_apply,Floor,Finsupp.mapRange_apply,Finsupp.add_apply,
      Prime.divisor,Finsupp.single_apply,if_neg hp',zero_add] at hd
    by_cases he : B R = 1
    · simp [he] at hd
    simp only [if_neg he,sub_zero] at hd
    exact ⟨hd,he⟩
  have hη : N.ν (genericPoint N.T.S) ∉ support (m • A) := by
    rw [supportNsmul hm,N.data.2.1,← Directed.support_prime_iff]
    exact fun hP => (hApos P hP).1.ne' hg.1
  obtain ⟨A',hres,hA'₀,hA's⟩ := restrictEffectiveCartier N.normal hx hA
    (nsmul_nonneg he m) hη
  let : AlgebraicGeometry.IsFinite N.n.f := N.finite
  let : IsClosedImmersion N.i := N.closed
  let : IsAffineHom N.ν := by unfold PrimeNormalization.ν; infer_instance
  have hma : Ample π (m • A) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact ampleScale hamp (Nat.cast_pos.mpr hm)
  have hma' := restrictMarginAmple hπ hx N.ν hν N.normal hma
    (restrictAsReal hres) (realCartier hres.2.1)
  have hG : 0 ≤ G - Floor G := by
    intro Q
    by_cases hQ : G Q = 1
    · simp [Floor,hQ]
    simpa [Floor,hQ] using hl.1 Q
  apply shrinkTrace hres.2.1 hma' hA'₀ hG
  intro x hx'
  obtain ⟨Q,hQ,hxQ⟩ := Set.mem_iUnion₂.mp hx'
  have hs : Q.val ∈ support A' := Set.mem_iUnion₂.mpr ⟨Q,hQ,subset_closure rfl⟩
  rw [hA's,supportNsmul hm,Set.mem_preimage] at hs
  obtain ⟨R,hR,hQR⟩ := Set.mem_iUnion₂.mp hs
  obtain ⟨hR₀,hR₁⟩ := hApos R hR
  obtain ⟨hs₀,hs₁⟩ := differentFraction hp hr hf h hb hg hl hfloor Q R hR₀ hR₁ hQR
  exact Set.mem_iUnion₂.mpr ⟨Q,Finsupp.mem_support_iff.mpr
    (by simpa [Floor,hs₁] using hs₀.ne'),hxQ⟩

end BCHM.BPF
end
