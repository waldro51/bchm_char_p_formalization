module

public import BCHM.Types.BasePointFree
import BCHM.Session4.ExPullback
import BCHM.Session4.ExSNC
import BCHM.Session4.Lines
import BCHM.Session2.DilutionRegular
import BCHM.Session5.DesRank
import BCHM.Session5.Relative
import BCHM.Session5.Vertices
import BCHM.Session5.Twists
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
open Session1 Session5
variable {k : Type u} [Field k] {X W : Variety k} {K : Divisor X}

private theorem twistOfCartier (hx : IsNormal X.S) {D : Divisor X} (hd : Cartier D) :
    BaseTwist (𝟙 X.S) D := by
  obtain ⟨P,f,hf,hu⟩ := lineOfCartier hx hd
  refine ⟨hd,P.I,P.V,f,P.cover,?_,P.u,P.cocycle,?_⟩
  · intro i
    simpa using hf i
  · intro i j h
    have : Nonempty (P.V i ⊓ P.V j : X.S.Opens) := by simpa using h
    exact hu i j

theorem truncateMarked [IsAlgClosed k] (hx : QFactorial X) (hk : KltPair K 0)
    (B : Divisor X) (he : 0 ≤ B) (hq : RationalDiv B) (a : Modification W X)
    (hr : Resolves a B) (K' B' : Divisor W) (hK : IsCanonical K')
    (hpush : PushesTo a K' K) (h : PullsTo a (K+B) (K'+B')) (ht : ∀ E, B' E ≠ 1) :
    ∃ Λ P N : Divisor W, Dlt K' Λ ∧ RationalDiv Λ ∧
      (∀ E, Exceptional a E → Λ E = 1) ∧ QRel a.f (K'+Λ) (P-N) ∧
      0 ≤ P ∧ 0 ≤ N ∧ PushesTo a P 0 ∧ support N = NonKltSet B' ∧
      (∀ E, P E ≠ 0 → N E = 0) ∧ RationalDiv B' ∧ P-N = Λ-B' ∧
      (∀ E, Λ E < B' E → Λ E = 1) := by
  obtain ⟨hW,Z,hZ,hZE,_,hS⟩ := hr
  have hX := hk.1.1
  have hKB := qcOfRat hx (ratAdd (ratOfCanonical hk.1.2.1) hq)
  obtain ⟨m,hm,hc⟩ := hKB
  have hbase := twistOfCartier hX hc
  obtain ⟨G,hG,hGp⟩ := upTwist a hX hW hbase
  rw [Category.comp_id] at hG
  have hpull : PullsTo a (m • (K+B)) (m • (K'+B')) := by
    simpa only [Nat.cast_smul_eq_nsmul ℝ] using Session4.pullsSmul a h (m : ℝ)
  have hGe := Session4.samePullback a hX hW (realCartier hc) hGp hpull
  have hsumRat : RationalDiv (K'+B') := ratOfQC ⟨m,hm,hGe ▸ hG.1⟩
  have hBrat : RationalDiv B' := by
    intro E
    obtain ⟨r,hr⟩ := hsumRat E
    obtain ⟨s,hs⟩ := ratOfCanonical hK E
    refine ⟨r-s,?_⟩
    rw [Finsupp.add_apply,hs] at hr
    rw [Rat.cast_sub]
    linarith
  let g (E : Prime W) := if Exceptional a E then 1 else min (B' E) 1
  have hgfin : (Function.support g).Finite := by
    refine ((NV.finiteExceptional a).union B'.support.finite_toSet).subset ?_
    intro E hE
    by_cases hexc : Exceptional a E
    · exact Or.inl hexc
    refine Or.inr (Finsupp.mem_support_iff.mpr fun hB0 => hE ?_)
    simp [g,hexc,hB0]
  let Λ : Divisor W := Finsupp.ofSupportFinite g hgfin
  have hg (E : Prime W) : Λ E = g E := rfl
  have strictCoeff (E : Prime W) (hn : ¬ Exceptional a E) :
      B' E = B ⟨a.f E.val,not_not.mp hn⟩ := by
    let Q : Prime X := ⟨a.f E.val,not_not.mp hn⟩
    have hKp := hpush Q E rfl
    have hBp := (h.pushesTo hX hW) Q E rfl
    rw [Finsupp.add_apply,Finsupp.add_apply,hKp] at hBp
    exact add_left_cancel hBp
  have hnon : 0 ≤ Λ := by
    intro E
    rw [hg]
    by_cases hE : Exceptional a E
    · simp [g,hE]
    · have hnonE : 0 ≤ B' E := by rw [strictCoeff E hE]; exact he _
      simpa [g,hE] using le_min hnonE zero_le_one
  have hle (E : Prime W) : Λ E ≤ 1 := by
    rw [hg]
    by_cases hE : Exceptional a E <;> simp [g,hE]
  have hΛrat : RationalDiv Λ := by
    intro E
    by_cases hE : Exceptional a E
    · exact ⟨1,by rw [hg]; simp [g,hE]⟩
    by_cases hlt : B' E ≤ 1
    · simpa [hg,g,hE,min_eq_left hlt] using hBrat E
    · have hpos : (1 : ℝ) ≤ B' E := (lt_of_not_ge hlt).le
      exact ⟨1,by rw [hg]; simp [g,hE,min_eq_right hpos]⟩
  have hsnc (x : W.S) : SNCAt Λ x := by
    apply Session4.sncAtOfStrictAt hW Z Λ ?_ x (hS x)
    simp only [support,Set.iUnion_subset_iff]
    intro E hE
    by_cases hn : Exceptional a E
    · exact hZE E hn
    apply closure_minimal _ Z.isClosed
    rw [Set.singleton_subset_iff]
    apply hZ
    change a.f E.val ∈ support B
    let Q : Prime X := ⟨a.f E.val,not_not.mp hn⟩
    have hBQ : B Q ≠ 0 := by
      intro heq
      have hB'0 : B' E = 0 := (strictCoeff E hn).trans heq
      exact Finsupp.mem_support_iff.mp hE (by simp [hg,g,hn,hB'0])
    exact Set.mem_iUnion₂.mpr ⟨Q,Finsupp.mem_support_iff.mpr hBQ,subset_closure (Set.mem_singleton _)⟩
  have hsub : SubPair K' Λ := ⟨hW,hK,Dilution.realCartierOnRegular hW (fun x => (hS x).1) _⟩
  have hdlt : Dlt K' Λ := ⟨⟨hnon,(sncSubLC K' Λ hsub hsnc).mpr hle⟩,
    ⊤,fun x _ => hsnc x,by intros; trivial⟩
  let D := Λ-B'
  let P := D ⊔ 0
  let N := (-D) ⊔ 0
  have hdiff : P-N = Λ-B' := by
    ext E
    simp only [P,N,Finsupp.sub_apply,Finsupp.sup_apply,Finsupp.zero_apply,Finsupp.neg_apply]
    change max (D E) 0 - max (-D E) 0 = D E
    rcases le_total 0 (D E) with hc | hc
    · rw [max_eq_left hc,max_eq_right (neg_nonpos.mpr hc),sub_zero]
    · rw [max_eq_right hc,max_eq_left (neg_nonneg.mpr hc),zero_sub,neg_neg]
  have hnone (E : Prime W) : N E ≠ 0 ↔ 1 ≤ B' E := by
    have hN : N E = max (B' E - Λ E) 0 := by
      simp only [N,D,Finsupp.sup_apply,Finsupp.sub_apply,
        Finsupp.zero_apply,neg_sub]
    have heN : N E ≠ 0 ↔ Λ E < B' E := by
      rw [hN]
      constructor
      · intro hne
        by_contra! hle
        exact hne (max_eq_right (sub_nonpos.mpr hle))
      · intro hlt
        rw [max_eq_left (sub_nonneg.mpr hlt.le)]
        exact (sub_pos.mpr hlt).ne'
    rw [heN,hg]
    have hb : (1 : ℝ) < B' E ↔ 1 ≤ B' E := ⟨le_of_lt,fun h => lt_of_le_of_ne h (Ne.symm (ht E))⟩
    by_cases hex : Exceptional a E
    · simpa [g,hex] using hb
    · simp only [g,ite_eq_right hex,min_lt_iff,lt_irrefl,false_or]
      exact hb
  refine ⟨Λ,P,N,hdlt,hΛrat,fun E hE => by rw [hg]; simp [g,hE],?_,
    le_sup_right,le_sup_right,?_,?_,?_,hBrat,hdiff,?_⟩
  · refine ⟨m,G,hm,hG,1,one_ne_zero,fun E => ?_⟩
    simp only [ord,Scheme.ord_one,Pi.zero_apply,Int.cast_zero]
    rw [hGe,hdiff,← smul_add]
    have hsum : Λ - B' + (K' + B') = K' + Λ := by abel
    rw [hsum,sub_self,Finsupp.zero_apply]
  · intro Q E hE
    have hn : ¬ Exceptional a E := by
      change ¬ Order.coheight (a.f E.val) ≠ 1
      rw [hE]
      exact not_not.mpr Q.property
    have hs : Λ E - B' E ≤ 0 := by
      rw [hg]
      exact sub_nonpos.mpr (by simp [g,hn])
    change P E = 0
    unfold P
    rw [Finsupp.sup_apply,Finsupp.zero_apply]
    exact max_eq_right (show D E ≤ 0 from hs)
  · simp only [support,NonKltSet,Finsupp.mem_support_iff,hnone]
  · intro E hE
    have he' : 0 < D E := by
      by_contra! hh
      apply hE
      unfold P
      rw [Finsupp.sup_apply,Finsupp.zero_apply]
      exact max_eq_right hh
    unfold N
    rw [Finsupp.sup_apply,Finsupp.neg_apply,Finsupp.zero_apply]
    exact max_eq_right (neg_nonpos.mpr he'.le)

  · intro E he'
    rw [hg] at he' ⊢
    by_cases hex : Exceptional a E
    · simp [g,hex]
    simp only [g,ite_eq_right hex,min_lt_iff,lt_irrefl,false_or] at he'
    simp [g,hex,min_eq_right he'.le]

theorem truncateBoundaryProof [IsAlgClosed k] (hx : QFactorial X) (hk : KltPair K 0)
    (B : Divisor X) (he : 0 ≤ B) (hq : RationalDiv B) (a : Modification W X)
    (hr : Resolves a B) (K' B' : Divisor W) (hK : IsCanonical K')
    (hpush : PushesTo a K' K) (h : PullsTo a (K+B) (K'+B')) (ht : ∀ E, B' E ≠ 1) :
    ∃ Λ P N : Divisor W, Dlt K' Λ ∧ RationalDiv Λ ∧
      (∀ E, Exceptional a E → Λ E = 1) ∧ QRel a.f (K'+Λ) (P-N) ∧
      0 ≤ P ∧ 0 ≤ N ∧ PushesTo a P 0 ∧ support N = NonKltSet B' ∧
      (∀ E, P E ≠ 0 → N E = 0) := by
  obtain ⟨Λ,P,N,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,_⟩ :=
    truncateMarked hx hk B he hq a hr K' B' hK hpush h ht
  exact ⟨Λ,P,N,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩

end BCHM.BPF
end
