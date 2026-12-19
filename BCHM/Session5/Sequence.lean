module

public import BCHM.Session4.InductionBound
public import BCHM.Effective
public import BCHM.BasePointFree
public import BCHM.Session5.MovBases
public import BCHM.Session5.CanonicalTarget
public import BCHM.Session5.Cancellation
import BCHM.Session5.Ample
import BCHM.Session1.BBRestriction
import Mathlib.Analysis.SpecificLimits.Basic

/-! The effective case suffices for the sequence of positive parts. A
positive perturbation of the base class has an effective representative,
and the same twists pull back on either side of the strict model. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical Topology
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {X Z U : Variety k} {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S}

theorem effectiveGoodOfClass [IsAlgClosed k] {p : ℕ} [CharP k p] [InductionBound.{u} p] (hp : p.Prime)
    (hr : InScope p X) (hπ : ProjectiveOver π) (hf : QFactorial X)
    (K B : Divisor X) (hk : KltPair K B) (hb : Big π B) (he : EffectiveClass π (K+B)) :
    ∃ φ : BirationalContraction π, GoodModel φ K B := by
  obtain ⟨φ,hφ⟩ := effectiveModel hπ hp hr hf K B hk hb he
  have hd := dimensionNat X
  refine ⟨φ,effectiveGood hπ hp hr K B hk hb _ hd ?_ φ hφ⟩
  intro T V f h ht _ A G D hkg _ hqc hn _ ha
  have hr' : InScope p T := ⟨hr.1,by rw [ht,← hd]; exact hr.2⟩
  apply (BPF.relativeBasePointFree hp hr' f h A G D ?_).1
  refine ⟨hkg,hqc,hn,1,one_pos,?_⟩
  rw [one_smul]
  exact ⟨Session5.nefOfAmple ha,_,ha,le_rfl⟩

private theorem markedModel [IsAlgClosed k]
    {K B D H : Divisor X} {t : ℝ} (hx : IsNormal X.S) (hf : QFactorial X)
    (he : RelLinEq π (K+B) (D+t • H)) (φ : BirationalContraction π)
    (hφ : GoodModel φ K B) :
    ∃ D' H', TransformsTo φ D D' ∧ TransformsTo φ H H' ∧
      Negative φ (D+t • H) (D'+t • H') ∧ Semiample φ.ρ (D'+t • H') := by
  obtain ⟨⟨hy,L,G,_,hl,hg,_,_,hneg,_⟩,M,hm,hs⟩ := hφ
  have ht : TransformsTo φ (K+B) (L+G) := by
    intro E P Q ha hb
    rw [Finsupp.add_apply,Finsupp.add_apply,hl E P Q ha hb,hg E P Q ha hb]
  obtain rfl := (transformUnique hx φ (K+B)).unique hm ht
  obtain ⟨D',hd,_⟩ := transformUnique hx φ D
  obtain ⟨H',hh,_⟩ := transformUnique hx φ H
  have ht' : TransformsTo φ (D+t • H) (D'+t • H') := by
    intro E P Q ha hb
    rw [Finsupp.add_apply,Finsupp.add_apply,Finsupp.smul_apply,Finsupp.smul_apply,
      hd E P Q ha hb,hh E P Q ha hb]
  obtain ⟨he',A,ha,hb⟩ := Session5.transportRelation hx φ he ht ht'
  refine ⟨D',H',hd,hh,Session5.scaledNegative hx φ one_pos hneg
    (realCartierOfFactorial hf _) (realCartierOfFactorial hy _) (L := A) ?_ ?_,?_⟩
  · rwa [one_smul]
  · rwa [one_smul]
  · exact Session5.scaledSemiample one_pos hs (by rwa [one_smul])

theorem LimitProblem.positiveEffective [IsAlgClosed k] (P : LimitProblem π ζ)
    (t : ℝ) (ht : 0 < t) : EffectiveOver π (P.D + t • P.H) := by
  have hbig := P.pseudo.2 P.A (P.ample.relative ζ) t ht
  have hz := P.contraction.2.1
  have h := effectiveRestriction P.contraction.2.2.1 hz (restrictLinear P.pull P.pullH t)
    (show EffectiveOver ζ (P.M + t • P.A) from Session5.bigEffective hz hbig)
  rwa [P.comp] at h

theorem positivePerturbation [IsAlgClosed k] {p : ℕ} [CharP k p] [InductionBound.{u} p] (hp : p.Prime)
    (hr : InScope p X) (P : LimitProblem π ζ) {t : ℝ} (ht : 0 < t)
    (hk : KltPair P.K (P.B + t • P.H)) : Nonempty (PositivePart P t) := by
  have hb : Big π (P.B + t • P.H) := by
    obtain ⟨A,ha,hA⟩ := P.big
    exact ⟨A,ha,hA.trans (le_add_of_nonneg_right (smul_nonneg ht.le P.effH))⟩
  have he : RelLinEq π (P.K + (P.B + t • P.H)) (P.D + t • P.H) := by
    rw [← add_assoc]
    exact P.adjoint.add (RelLinEq.refl _ _)
  have heff : EffectiveClass π (P.K + (P.B + t • P.H)) := by
    obtain ⟨E,hE,hlin⟩ := P.positiveEffective t ht
    exact ⟨E,hE,realCartierOfFactorial P.qfact E,
      numericalOfLinear _ P.projective P.normal _ _ (he.trans hlin)⟩
  obtain ⟨φ,hφ⟩ := effectiveGoodOfClass hp hr P.projective P.qfact _ _ hk hb heff
  obtain ⟨D,H,hd,hh,hneg,hfree⟩ := markedModel P.normal P.qfact he φ hφ
  obtain ⟨C,g,b,hg,hb',hc,⟨A,J,ha,hJ,hlin⟩,_⟩ :=
    jointContraction φ.projective φ.normal _ hfree
  rw [← hc] at hlin
  obtain ⟨L,hl,hpull⟩ := Session5.adjustRestriction hg hb' ha hJ hlin
  exact ⟨⟨ht,hk,φ,hφ.1,D,H,hd,hh,hneg,hfree,C,g,hg,b,hb',hc,L,hl,hpull⟩⟩

-- @supports nv:drop
-- @proof drop:sequence | 11749 | hard
/-- Choose a decreasing rational sequence within the klt margin and
resolve the induced maps on the base for all these perturbations. -/
theorem chooseSequence [IsAlgClosed k] {p : ℕ} [CharP k p] [InductionBound.{u} p] (hp : p.Prime)
    (hr : InScope p X) (P : LimitProblem π ζ) : Nonempty (MovingSequence P) := by
  obtain ⟨ε,hε,hk⟩ := kltSmallAddition hp _ _ _ P.klt (realCartierOfFactorial P.qfact _) P.effH
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hε
  let t (i : ℕ) := (q : ℝ) / ((i : ℝ) + 1)
  have ht (i) : 0 < t i := div_pos hq (by positivity)
  have hle (i) : t i ≤ ε := (div_le_self hq.le (by simp)).trans hq'.le
  let T (i) := Classical.choice (positivePerturbation hp hr P (ht i) (hk _ (ht i).le (hle i)))
  have hi (i) : ∃ G : Polarized ζ, Induced (T i) G := by
    obtain ⟨G,_,_,h,_⟩ := comparedModel P (T i)
    exact ⟨G,h⟩
  choose G hG using hi
  refine ⟨⟨t,fun i => ⟨q / (i+1 : ℚ),by simp [t]⟩,?_,?_,T,G,hG⟩⟩
  · intro i j hij
    exact div_lt_div_of_pos_left hq (by positivity) (by exact_mod_cast Nat.add_lt_add_right hij 1)
  · simpa only [t,mul_one_div,mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (q : ℝ)

end BCHM.NV
end
