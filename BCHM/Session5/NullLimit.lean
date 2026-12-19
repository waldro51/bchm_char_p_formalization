module

public import BCHM.Session4.InductionBound
public import BCHM.Session5.NullBound
public import BCHM.Session5.Traces
import BCHM.Session5.FiniteNull
import BCHM.Session2.DilutionRegular
import Mathlib.Tactic.Abel

/-! The full error limit after twisting and numerical triviality of
the resulting closed movable class on the open quotient. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.NV
open Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X W U Z V : Variety k}
variable {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S}

private theorem perturbLimit {H L : Divisor W} {N : ℕ → Divisor W}
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0))
    (hc : ∀ F, Tendsto (fun i => N i F) atTop (𝓝 (L F)))
    (hf : ∃ s : Finset (Prime W), ∀ i, (N i).support ⊆ s)
    (hw : Regular W) {A : Divisor W} (ha : AbsAmple A) :
    ∃ i, AbsAmple (A + (N i - L - t i • H)) := by
  obtain ⟨U,π,hi,hπ,hA⟩ := ha
  obtain ⟨s,hs⟩ := hf
  let S := s ∪ L.support ∪ H.support
  let D (i : ℕ) := N i - L - t i • H
  have hlim (F : Prime W) : Tendsto (fun i => D i F) atTop (𝓝 0) := by
    simpa only [D,Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul,
      sub_self,zero_mul,sub_zero] using ((hc F).sub_const (L F)).sub (ht.mul_const (H F))
  have hn := normalOfRegular hw
  obtain ⟨i,h⟩ := (ampleFinitePerturb hπ hn Prime.divisor
    (fun F => Dilution.realCartierOnRegular hn hw _) (fun i F => D i F) hlim S A hA).exists
  have hd : (∑ F ∈ S, D i F • F.divisor) = D i := by
    ext F
    rw [Finset.sum_apply',Finset.sum_eq_single F]
    · simp [Prime.divisor]
    · intro Q _ hne
      simp [Prime.divisor,hne]
    intro hF
    simp only [S,Finset.mem_union,not_or] at hF
    have h₁ := Finsupp.notMem_support_iff.mp (fun he => hF.1.1 (hs i he))
    simp [D,h₁,Finsupp.notMem_support_iff.mp hF.1.2,Finsupp.notMem_support_iff.mp hF.2]
  rw [hd] at h
  exact ⟨i,U,π,hi,hπ,h⟩

theorem freeLimit {p : ℕ} [CharP k p] [InductionBound.{u} p] (hp : p.Prime) (hr : InScope p X)
    (hs : Function.Surjective π) (P : LimitProblem π ζ) (S : MovingSequence P)
    (a : Modification W X) (hw : Regular W) :
    ∃ (L : LimitingPart S a) (M : Divisor W), NumEq (a.f ≫ π) M 0 ∧
      ClosedMovable (L.D-L.limit+M) ∧
      (∀ Q, Tendsto (fun i => L.N i Q) atTop (𝓝 (L.limit Q))) ∧
      ∀ i, ∃ R : TraceSystem (absoluteMap W), R.T = L.D + S.t i • L.H - L.N i + M ∧
        IsCorrected S i a M R := by
  obtain ⟨T⟩ := fixedTraces P S a hw
  obtain ⟨M,hM,ht⟩ := freeTraces hp hr hs P S a hw T
  obtain ⟨N,hN,_,hn⟩ := partialLimit _ T.mono T.eff T.finite Set.univ
    (fun Q _ => absoluteBound P S a hw T (fun i => (ht i).1) Q)
  have hW := normalOfRegular hw
  let L : LimitingPart S a :=
    ⟨T.D,T.H,T.d,T.h,T.N,T.traced,T.eff,T.mono,T.finite,N,hN,fun F _ => hn F trivial⟩
  refine ⟨L,M,hM,⟨Dilution.realCartierOnRegular hW hw _,fun A ha => ?_⟩,
    fun F => hn F trivial,fun i => (ht i).2⟩
  obtain ⟨i,hi⟩ := perturbLimit (H := T.H) S.tends (fun F => hn F trivial) T.finite hw ha
  obtain ⟨n,c,G,hG,he⟩ := (ht i).1 _ hi
  refine ⟨n,c,G,hG,?_⟩
  rw [← he]
  change FieldTrivial (T.D-N+M+A -
    (T.D + S.t i • T.H - T.N i + M + (A + (T.N i - N - S.t i • T.H))))
  convert (show FieldTrivial (0 : Divisor W) from
    ⟨realZero,fun C => zeroOnOfDegree hW C realZero (degree_zero hW C)⟩) using 1
  abel

theorem correctedLimit {p : ℕ} [CharP k p] [InductionBound.{u} p] (hp : p.Prime) (hr : InScope p X)
    (hs : Function.Surjective π) (P : LimitProblem π ζ) (S : MovingSequence P)
    (a : Modification W X) (hw : Regular W) :
    ∃ (L : LimitingPart S a) (M : Divisor W), NumEq (a.f ≫ π) M 0 ∧
      ClosedMovable (L.D-L.limit+M) := by
  obtain ⟨L,M,hM,h,_⟩ := freeLimit hp hr hs P S a hw
  exact ⟨L,M,hM,h⟩

variable [Uncountable k]

theorem trivialCorrection (hs : Function.Surjective π) (P : LimitProblem π ζ)
    (S : MovingSequence P) (Q : MapGraph π) (hq : NullQuotient S.total Q)
    (a : Modification W X) (b : Modification V Q.Y) (g : W.S ⟶ V.S)
    (hw : Regular W) (he : Resolves Q a (g ≫ b.f))
    (L : LimitingPart S a) {M : Divisor W} (hm : NumEq (a.f ≫ π) M 0) :
    TrivialOnOpen g (L.D-L.limit+M) := by
  have hn := normalOfRegular hw
  have hc := Dilution.realCartierOnRegular hn hw
  obtain ⟨hcomp,O,hO,h⟩ := trivialLimit hs P S Q hq a _ hw he L
  rw [NumEq,sub_zero] at hm
  refine ⟨b.f ⁻¹ᵁ O,?_,fun C hv hu => zeroOnOfDegree hn C (hc _) ?_⟩
  · obtain ⟨x,hx⟩ := Set.ne_empty_iff_nonempty.mp
      (show (O : Set Q.Y.S) ≠ ∅ from fun e => hO (Opens.ext e))
    obtain ⟨v,rfl⟩ := Resolution.surjective b x
    have hh : v ∈ b.f ⁻¹ᵁ O := hx
    exact fun e => by rw [e] at hh; exact hh
  have hv' : C.Vertical (g ≫ b.f) := fun x y => congrArg b.f (hv x y)
  have hu' : C.Vertical (a.f ≫ π) := by
    rw [← hcomp]
    exact fun x y => congrArg Q.ρ (hv' x y)
  have hz := zeroOnDegree hn C (h C hv' hu)
  simpa only [hz,hm.2 C hu',one_smul,one_mul,add_zero] using
    linearDegree hn C _ M 1 (hc (L.D-L.limit)) hm.1

end BCHM.NV
end
