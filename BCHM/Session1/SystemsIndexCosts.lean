module

public import BCHM.Session1.SystemsIndexModel
import BCHM.Session1.SystemsPrimitive
import BCHM.Session1.BoundedMixed
import BCHM.Session1.BoundedGeneration
import BCHM.Session1.BoundedHilbert
import BCHM.Numerical

/-! The mixed degree upstairs only detects primes lying above primes
of the embedded model. These inequalities are independent of the
choice of common resolution. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Bounded.Index
open Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X T W : Variety k}
    {n N : ℕ} {b : Modification T W} {a : Modification T X}
    {H : Divisor W} {J D G P : Divisor T} {s : Fin N → W.F}

theorem perturbation (ht : IsNormal T.S) (h : AbsNef D) : NefByPerturbation D := by
  refine ⟨h.1,fun A ha t ht' => ?_⟩
  obtain ⟨Z,π,hz,hπ,ha⟩ := ha
  have hn := (nefCurveCriterion π hπ ht D h.1).mpr (fun C _ => h.2 C)
  exact ⟨Z,π,hz,hπ,hn.2 A ha t ht'⟩

theorem slice_nonnegative (ht : Graphs.Regular T) (hp : IsHProjective T.toSpec)
    (I : IntersectionForm T (n+1)) (hn : AbsNef J) (hd : 0 ≤ D) :
    0 ≤ slice ht I J D := by
  have e : Function.update (fun _ : Fin (n+1) => J) 0 D = Fin.cons D (fun _ => J) := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j <;> simp
  have hl : LinEq D D := ⟨1,one_ne_zero,fun _ => by simp [ord]⟩
  have h := Comparison.mixed_nonnegative ht.normal hp I (fun _ => J)
    (fun _ => perturbation ht.normal hn) 0 D D (ht.realCartier D) hd hl
  rw [e] at h
  exact h

theorem slice_ignores_exceptional (ht : Graphs.Regular T) (hw : Graphs.Regular W)
    (hW : IsHProjective W.toSpec) (hT : IsHProjective T.toSpec)
    (hs : Embedding H s) (hj : PullsTo b H J) (hc : Cartier J)
    (I : IntersectionForm W (n+1)) (L : IntersectionForm T (n+1))
    (hn : AbsNef J) (hd : ∀ Q : Prime T, ¬ Exceptional b Q → D Q ≤ G Q) :
    slice ht L J D ≤ slice ht L J G := by
  rw [← sub_nonneg,← map_sub]
  let R := G-D
  have he : R = ∑ Q ∈ R.support, R Q • Q.divisor := by
    simpa only [Finsupp.sum,Prime.divisor,Finsupp.smul_single,smul_eq_mul,mul_one] using
      (Finsupp.sum_single R).symm
  change 0 ≤ slice ht L J R
  rw [he,map_sum]
  refine Finset.sum_nonneg fun Q _ => ?_
  rw [map_smul,smul_eq_mul]
  by_cases hq : Exceptional b Q
  · have hp : PushesTo b Q.divisor 0 := by
      intro E F hF
      have h : F ≠ Q := fun e => hq (by rw [← e,hF];exact E.property)
      simp [Prime.divisor,h,Ne.symm h]
    have hq' := ht.integralCartier _ (integralPrime Q)
    have h0 : Cartier (0 : Divisor W) := by simpa using Generation.cartier_nat hs.1 0
    rw [mixed_push ht hw hW hT (GrowthBound.ample hW hs) hs.1
      (embedding_nef hw.normal hs) hj hc hp hq' h0 I L,map_zero,mul_zero]
  have hh : 0 ≤ R Q := sub_nonneg.mpr (hd Q hq)
  have hQ : 0 ≤ Q.divisor := by
    intro P
    simp [Prime.divisor,Finsupp.single_apply];split <;> simp
  exact mul_nonneg hh (slice_nonnegative ht hT L hn hQ)


theorem exceptional_cost (ht : Graphs.Regular T) (hw : Graphs.Regular W)
    (hW : IsHProjective W.toSpec) (hT : IsHProjective T.toSpec)
    (hs : Embedding H s) (hj : PullsTo b H J) (hc : Cartier J)
    (I : IntersectionForm W (n+1)) (L : IntersectionForm T (n+1))
    (hn : AbsNef J) (hg : 0 ≤ G) {ε : ℝ} (he : 0 < ε)
    (h : ∀ Q : Prime T, ¬ Exceptional b Q → Exceptional a Q → ε ≤ G Q) :
    ∃ E : Finset (Prime W), ExceptionalSet a b E ∧
      ε * ∑ P ∈ E, slice hw I H P.divisor ≤ slice ht L J G := by
  choose t ht' using fun P => (b.primeOver hw.normal P).exists
  have hi : Function.Injective t := fun P P' he =>
    Subtype.ext ((ht' P).symm.trans ((congrArg (fun q : Prime T => b.f q.val) he).trans (ht' P')))
  have hne (P) : ¬Exceptional b (t P) := fun e => e (by rw [ht'];exact P.property)
  let S := {P : Prime W | Exceptional a (t P)}
  have hf : S.Finite := by
    refine (G.support.finite_toSet.preimage hi.injOn).subset ?_
    exact fun P hP => Finsupp.mem_support_iff.mpr (he.trans_le (h (t P) (hne P) hP)).ne'
  let E := hf.toFinset
  have hE (P) : P ∈ E ↔ Exceptional a (t P) := hf.mem_toFinset
  refine ⟨E,fun P Q hQ => ?_,?_⟩
  · rw [(b.primeOver hw.normal P).unique hQ (ht' P)]
    exact hE P
  have hp (P : Prime W) : PushesTo b (t P).divisor P.divisor := by
    intro R Q hQ
    rw [(b.primeOver hw.normal R).unique hQ (ht' R)]
    simp [Prime.divisor,Finsupp.single_apply,hi.eq_iff]
  have hproj (P : Prime W) :
      slice ht L J (t P).divisor = slice hw I H P.divisor :=
    mixed_push ht hw hW hT (GrowthBound.ample hW hs) hs.1 (embedding_nef hw.normal hs)
      hj hc (hp P) (ht.integralCartier _ (integralPrime _))
      (hw.integralCartier _ (integralPrime _)) I L
  let R := ∑ P ∈ E, (t P).divisor
  have hR : ε • R ≤ G := by
    intro Q
    have hv : R Q = ∑ P ∈ E, (t P).divisor Q := by
      exact (map_sum (Finsupp.lapply Q : Divisor T →ₗ[ℝ] ℝ)
        (fun P => (t P).divisor) E)
    rw [Finsupp.smul_apply,smul_eq_mul,hv]
    by_cases hq : ∃ P ∈ E, Q = t P
    · obtain ⟨P,hP,rfl⟩ := hq
      rw [Finset.sum_eq_single_of_mem P hP (fun U _ hU => by
        simp [Prime.divisor,hi.ne hU,Ne.symm (hi.ne hU)]),Prime.divisor,
        Finsupp.single_eq_same,mul_one]
      exact h _ (hne P) ((hE P).mp hP)
    rw [Finset.sum_eq_zero (fun P hP => by
      have hh : Q ≠ t P := fun e => hq ⟨P,hP,e⟩
      simp [Prime.divisor,hh,Ne.symm hh]),mul_zero]
    exact hg Q
  have H := slice_nonnegative ht hT L hn (sub_nonneg.mpr hR)
  rw [map_sub,map_smul,smul_eq_mul,sub_nonneg] at H
  simpa only [R,map_sum,hproj] using H

theorem adjoint_cost (ht : Graphs.Regular T) (hw : Graphs.Regular W)
    (hW : IsHProjective W.toSpec) (hT : IsHProjective T.toSpec)
    (hs : Embedding H s) (hj : PullsTo b H J) (hc : Cartier J)
    (I : IntersectionForm W (n+1)) (L : IntersectionForm T (n+1))
    (hn : AbsNef J) {S U : Divisor T} {K : Divisor W} {c : ℕ}
    (hS : IsCanonical S) (hK : IsCanonical K) (hk : PushesTo b S K)
    (hu : AbsNef (-U))
    (h : ∀ Q : Prime T, ¬ Exceptional b Q →
      S Q + (c:ℝ)*J Q ≤ U Q + (c:ℝ)*P Q) :
    slice hw I H (K+c • H) ≤ c * slice ht L J P := by
  have hp : PushesTo b (S+c • J) (K+c • H) := fun E Q hQ => by
    rw [Finsupp.add_apply,Finsupp.add_apply,Finsupp.smul_apply,Finsupp.smul_apply,
      hk E Q hQ,hj.pushesTo hw.normal ht.normal E Q hQ]
  have c₁ := cartier_add (ht.integralCartier _ (integralCanonical hS))
    (Generation.cartier_nat hc c)
  have c₂ := cartier_add (hw.integralCartier _ (integralCanonical hK))
    (Generation.cartier_nat hs.1 c)
  rw [← mixed_push ht hw hW hT (GrowthBound.ample hW hs) hs.1 (embedding_nef hw.normal hs)
    hj hc hp c₁ c₂ I L]
  have hle : slice ht L J (S+c • J) ≤ slice ht L J (U+c • P) :=
    slice_ignores_exceptional ht hw hW hT hs hj hc I L hn fun Q hQ => by
      simpa only [Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul] using h Q hQ
  have hu' : 0 ≤ slice ht L J (-U) :=
    mixedNef ht.normal hT L (Fin.cons (-U) (fun _ => J))
      (by simpa only [Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ] using
        And.intro hu (fun _ : Fin n => hn))
  rw [map_neg,neg_nonneg] at hu'
  rw [map_add _ U (c • P),map_nsmul _ c P,nsmul_eq_mul] at hle
  exact hle.trans (add_le_of_nonpos_left hu')

end BCHM.Bounded.Index
end
