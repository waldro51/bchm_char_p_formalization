module

public import BCHM.Session3.GStepsFloorLocal
import BCHM.ComparisonStages
import BCHM.Session2.LatticeTests
import BCHM.Session2.Extension
import BCHM.Session2.SourceWeight
import BCHM.Session1.Linear
import BCHM.Numerical
import BCHM.Divisors
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Extension from the reduced support on affine charts

Adapt the Frobenius extension argument from BCHM.Comparison here because
the comparison wall construction already uses floor generation.
Only the earlier first-cohomology vanishing and the lifting calculation
on sections enter this step.
-/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.FloorLifts
open Comparison
variable {k : Type u} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p]

theorem affine_extension (hp : p.Prime) : Extension k := by
  intro X W hX π h hw M E hm hn he he' ha hg
  let := X.scalars
  have : Fact p.Prime := ⟨hp⟩
  have : CharP X.F p := charP_of_injective_algebraMap (algebraMap k X.F).injective p
  obtain ⟨d,I,V,n,f,hd,hD,hcov,hsec,hgen,hcompat⟩ := hg
  obtain ⟨e,he,hE⟩ := he
  have hd' := Nat.mul_pos he hd
  have hA : Cartier ((e*d) • (M-E)) := by
    rw [smul_sub,mul_smul,mul_smul,smul_comm e d E,sub_eq_add_neg]
    exact cartierAdd (cartierNat hD e) (by simpa using cartierInt (cartierNat hE d) (-1))
  obtain ⟨m₀,hz⟩ := keelerVanishing hp π h hw hX (Lattice.divisorial hX 0) _
    (Lattice.amplePeriod ha hd' hA)
  let m := m₀+1
  let B := (m*(e*d)) • E
  have hpos : 0 < m*(e*d) := Nat.mul_pos (Nat.succ_pos _) hd'
  have hb : 0 ≤ B := nsmul_nonneg he' _
  have hs : support B = support E := by
    have heq : B.support = E.support := by
      ext P
      simp [B,Finsupp.mem_support_iff,hpos.ne']
    unfold support
    rw [heq]
  obtain ⟨a,ha'⟩ := exists_nat_gt (∑ P ∈ B.support, B P)
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt (max a (m*e)) hp.one_lt
  let q := p^r
  have hq : 0 < q := pow_pos hp.pos _
  have hq' : m*e ≤ q := (le_max_right _ _).trans hr.le
  have hbound (P) : B P ≤ ((p^r : ℕ) : ℝ) := by
    by_cases hP : P ∈ B.support
    · exact (Finset.single_le_sum (f := B) (fun Q _ => hb Q) hP).trans
        (ha'.le.trans (Nat.cast_le.mpr ((le_max_left _ _).trans hr.le)))
    rw [Finsupp.notMem_support_iff.mp hP]
    positivity
  let N := (q-m*e) • (d • M)
  have hc : Cartier N := cartierNat hD _
  have hN : Nef π N := by
    rw [show N = (((q-m*e)*d : ℕ) : ℝ) • M by
      rw [Nat.cast_smul_eq_nsmul,mul_smul]]
    apply (nefCurveCriterion π h hX _ (Session1.realSmul hn.1 _)).mpr
    intro C hC
    rw [Session1.degree_smul hX C hn.1]
    exact mul_nonneg (Nat.cast_nonneg _) ((nefCurveCriterion π h hX _ hn.1).mp hn C hC)
  have heq : m • ((e*d) • (M-E)) + N = q • (d • M) - B := by
    dsimp only [B,N]
    rw [smul_sub,smul_sub,← mul_smul,← mul_smul,← Nat.mul_assoc,mul_smul (m*e) d,
      sub_add_eq_add_sub,← add_smul,Nat.add_sub_of_le hq']
  have hzero := hz m (Nat.le_succ _) N hc hN
  have hcart := cartierAdd (cartierNat hA m) hc
  rw [heq] at hzero hcart
  obtain ⟨l,hl,hspan⟩ := finiteSpans ha ⟨_,hd',hA⟩
  refine ⟨l*(q*d),Nat.mul_pos hl (Nat.mul_pos hq hd),?_,fun U x _ => ?_⟩
  · rw [mul_smul,mul_smul]; exact cartierNat (cartierNat hD _) _
  have hex : ∃ t ∈ Sections ((l*(q*d)) • M), GeneratesAt ((l*(q*d)) • M) 1 t x := by
    by_cases hx : x ∈ support E
    · obtain ⟨i,hi⟩ := hcov x hx
      obtain ⟨j,hj⟩ := hgen i x hx hi
      have hgen' : GeneratesAt (d • M) 1 (f i j) x := by
        simpa only [GeneratesAt,Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_one,one_mul] using hj
      rw [← hs] at hx hcov hcompat
      obtain ⟨t,ht,ht'⟩ := Comparison.Extension.lift hX hb hbound hD hcart hzero hx V (fun i => f i j)
        hcov (fun i => sectionOn.mp (hsec i j)) (fun i i' => hcompat i i' j) i hi hgen'
      rw [mul_smul,mul_smul]
      exact ⟨t^l,fun y => localPow (ht y) l,by simpa only [one_smul] using Comparison.Extension.power ht' l⟩
    obtain ⟨_,u,hu,hu'⟩ := (hspan (l*(q*d)) (dvd_mul_right _ _)).2
    obtain ⟨i,hi⟩ := hu' x
    obtain ⟨hi,W,hw',hg'⟩ := hi
    have hcl : IsClosed (support E) := isClosed_biUnion_finset fun _ _ => isClosed_closure
    let Z : X.S.Opens := ⟨_,hcl.isOpen_compl⟩
    refine ⟨u i,fun y => localMono (smul_le_smul_of_nonneg_left
      (sub_le_self _ he') (Nat.zero_le _)) (hu i y),hi,W ⊓ Z,⟨hw',hx⟩,fun P hP => ?_⟩
    have hp' : E P = 0 := by
      by_contra hne
      exact hP.2 (Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr hne,subset_closure rfl⟩)
    simpa only [Finsupp.sub_apply,hp',sub_zero,Finsupp.smul_apply,nsmul_eq_mul,
      Nat.cast_one,one_mul] using hg' P hP.1
  obtain ⟨t,ht,ht'⟩ := hex
  exact ⟨t,sectionOn.mpr (fun y _ => by rw [one_smul]; exact ht y),ht'⟩

end BCHM.Graphs.FloorLifts
end
