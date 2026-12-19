module
public import BCHM.Session2.FloorResult
import BCHM.Session2.FloorSupport
import BCHM.Session2.AdjunctionPerturb
import BCHM.Session3.GStepsSupport
import BCHM.Session4.ExDimension
import Mathlib.Tactic.Linarith

/-! The opposite bidegree detects equality in the lc coefficient bound.
On a prime where equality holds the graph identity forces zero error.
Consequently a positive component can only lie over a retained crossing. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.FloorInput
open Session4
variable {k : Type u} [Field k] {X W : Variety k} {D : TwoFloors X W}
  {L M : Prime X} {C : Crossing D} {p : ℕ} {i j : ℤ} {f : X.F}

theorem saturated {R : Side C L} (hr : R.Valid) {G : Divisor R.T}
    (hs : OtherDivisor R i j f G) (hl : LC R.K (R.Λ+G))
    (P : Prime R.T) (hp : 0 < G P) : (R.Λ+G) P = 1 := by
  obtain ⟨b,_,hb⟩ := hs
  let z := ord P (R.field b)
  have he : R.weight (-i) (-j) P = (z:ℝ) - G P := by
    have h := hb.2 P
    rw [Finsupp.sub_apply] at h
    rw [show R.weight (-i) (-j) = -(R.weight i j) by simp [Side.weight,neg_add,add_comm],
      Finsupp.neg_apply]
    change G P - R.weight i j P = (z:ℝ) at h
    linarith
  have hf := hr.2.2.2.2.2.1 (-i) (-j) P
  rw [he] at hf
  have hlt : ⌊(z:ℝ)-G P⌋ < z := Int.floor_lt.mpr (sub_lt_self _ hp)
  have hle : (⌊(z:ℝ)-G P⌋:ℝ) + 1 ≤ (z:ℝ) := by
    exact_mod_cast (show ⌊(z:ℝ)-G P⌋ + 1 ≤ z by omega)
  exact le_antisymm (hl.2.bound P) (by rw [Finsupp.add_apply]; linarith)

namespace Base.Result
variable [IsAlgClosed k] {B : Base C L} (R : B.Result p M i j f)

theorem noError (P : Prime R.T.T) (hp : 0 < R.G P) (E : Prime R.T.V)
    (he : R.T.π.f E.val = P.val) : R.T.F E = 0 := by
  have hsat : (R.Λ+R.G) P = 1 := saturated R.valid R.sectionEq R.graph.lc P hp
  obtain ⟨H,hH,hr,hπ⟩ := R.T.sameFrame
  have hs := R.graph.target.pushesTo R.T.normal R.T.normalV P E he
  rw [Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul,Finsupp.add_apply,hsat,
    ← hπ P E he] at hs
  obtain ⟨d,⟨K,hK,hk,hd⟩,hd'⟩ :=
    R.graph.dlt.1.2.2 R.T.V R.T.normalV R.T.r E
  have e : K = H := (canonicalLift R.T.r B.N.normal R.T.normalV B.R.R.K
    R.graph.dlt.1.2.1.2.1).unique ⟨hK,hk⟩ ⟨hH,hr⟩
  subst K
  have hd'' := hd.unique (R.graph.source E) B.N.normal
  exact le_antisymm (nonpos_of_mul_nonpos_right (by linarith) (show (0:ℝ) < D.κ from Rat.cast_pos.mpr D.pos)) (R.T.effective E)

theorem center (P : Prime R.T.T) (hp : 0 < R.G P)
    (hcut : L.locus ∩ M.locus = closure {C.x}) :
    D.f.f C.x ⤳ B.v (R.T.τ.f P.val) ∧ Order.coheight (B.v (R.T.τ.f P.val)) ≤ 2 := by
  obtain ⟨E,he,_⟩ := R.T.π.primeOver R.T.normal P
  have hz := R.noError P hp E he
  have hdim : topologicalKrullDim W.S = topologicalKrullDim B.U.S + 1 := by
    rw [← dimensionOfModification D.f,← dimensionOfModification B.g]
    exact Retention.normalizedDimension B.N
  refine ⟨?_,Retention.finiteImage B.proj B.finite hdim ⟨_,notExceptional R.T E P he hz⟩⟩
  obtain ⟨_,A,U,V,hA,hU,hV,heq,_⟩ := R.shifted
  have hpos := hV.pushesTo R.T.normal R.T.normalV P E he
  rw [heq,Finsupp.sub_apply,Finsupp.smul_apply,hz,smul_zero,sub_zero] at hpos
  have hin := Graphs.pull_support_subset B.N.normal hU
    (Graphs.support_of_coeff (ne_of_eq_of_ne hpos hp.ne'))
  obtain ⟨Q,hQ,hq⟩ := Set.mem_iUnion₂.mp hin
  have hpos' := Adjunction.meetsRestriction B.N.comparison D.dlt.1.2.1.1 hA
    (primeEffective M) Q
  have hm : B.N.ν Q.val ∈ M.locus := by
    obtain ⟨Z,hZ,hz'⟩ := Set.mem_iUnion₂.mp
      (hpos'.2.mp (lt_of_le_of_ne hpos'.1 (Ne.symm (Finsupp.mem_support_iff.mp hQ))))
    have em : Z = M := by
      by_contra hn
      exact Finsupp.mem_support_iff.mp hZ (by simp [Prime.divisor,Ne.symm hn])
    exact em ▸ hz'
  have hu : B.N.ν (R.T.r.f E.val) ∈ L.locus ∩ M.locus := by
    refine ⟨?_,((specializes_iff_mem_closure.mpr hq).map B.N.ν.continuous).mem_closed
      isClosed_closure hm⟩
    have ht := (genericPoint_specializes (R.T.r.f E.val)).map B.N.ν.continuous
    rw [B.N.data.2.1] at ht
    exact specializes_iff_mem_closure.mp ht
  rw [hcut] at hu
  have h := (specializes_iff_mem_closure.mpr hu).map D.f.f.continuous
  have ee : D.f.f (B.N.ν (R.T.r.f E.val)) = B.v (R.T.τ.f P.val) := by
    change (R.T.r.f ≫ B.N.ν ≫ D.f.f) E.val = _
    have hcomm : R.T.r.f ≫ B.N.ν ≫ D.f.f = R.T.π.f ≫ R.T.τ.f ≫ B.v :=
      (B.side R.T R.Q R.Λ R.I).comm
    rw [hcomm]
    exact congrArg (fun x => B.v (R.T.τ.f x)) he
  rwa [ee] at h

theorem lost (hc : ¬ Retained C) (hcut : L.locus ∩ M.locus = closure {C.x}) :
    R.G = 0 := by
  ext P
  change R.G P = 0
  apply le_antisymm _ (R.effective P)
  by_contra! h
  obtain ⟨hs,ht⟩ := R.center P h hcut
  exact hc (le_antisymm ((Order.coheight_anti (Scheme.le_iff_specializes.mpr hs)).trans ht)
    (Retention.lower C))

end Base.Result
end BCHM.Comparison.FloorInput
end
