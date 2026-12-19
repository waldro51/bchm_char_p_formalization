module

public import BCHM.Session3.GMainHistory
import BCHM.Session3.GraphCommon
import BCHM.Session3.GStepsUnique
import BCHM.Session3.ZeroNeighbourhood
import BCHM.Session4.DirRestart
import BCHM.Session4.DirShiftBase
import BCHM.Session5.Box
import BCHM.Session5.Relative
import BCHM.Numerical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Ample representatives in a restarted history

A restart provides a representative at the initial point, not necessarily an
ample summand of the given boundary. Keep a small common fraction of the new
representative on both ends of the comparison. This ensures that both new
pairs are dlt even though the transformed representative need only be lc.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.Discard
open Session1 Session3 Directed
variable {k : Type u} [Field k] [IsAlgClosed k] {X W U : Variety k} {p : ℕ} [CharP k p]
    {K B D A : Divisor X}

private theorem lc_margin (hf : QFactorial X) (h : Dlt K B)
    {r : ℝ} (hr : 0 < r) (hA : SubLC K (B+r • A))
    (hF : SubLC K (B+D-A)) :
    ∃ t : ℝ, 0 < t ∧ SubLC K (B+t • D) := by
  let t := r/(1+r)
  have ht : 0 < t := by unfold t; positivity
  have ht' : (1+r)*t = r := mul_div_cancel₀ _ (show 1+r ≠ 0 by positivity)
  have hx := h.1.2.1
  refine ⟨t,ht,⟨hx.1,hx.2.1,realCartierOfFactorial hf _⟩,?_⟩
  intro W hw a E
  obtain ⟨d,⟨L,hl,hp,hc⟩,_⟩ := h.1.2.2 W hw a E
  obtain ⟨x,hx',_⟩ := pullbackCoeffUnique hx.1 hw a E D (realCartierOfFactorial hf _)
  obtain ⟨y,hy',_⟩ := pullbackCoeffUnique hx.1 hw a E A (realCartierOfFactorial hf _)
  have ha := hc.add_smul hy' r
  have hb := (hc.add_smul hx' 1).add_smul hy' (-1)
  rw [add_assoc K] at ha
  rw [one_smul,add_assoc K,neg_smul,one_smul,← sub_eq_add_neg,add_sub_assoc] at hb
  have h₁ := lc_bound hA hw hl hp ha
  have h₂ := lc_bound hF hw hl hp hb
  refine ⟨d-t*x,⟨L,hl,hp,?_⟩,?_⟩
  · rw [show 1+L E-(d-t*x) = 1+L E-d+t*x by ring]
    simpa only [add_assoc K] using hc.add_smul hx' t
  · apply nonneg_of_mul_nonneg_right _ (show 0 < 1+r by positivity)
    linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hr.le,congrArg (fun z => z*x) ht']

private theorem mix (hp : p.Prime) (hf : QFactorial X) (h : Dlt K B)
    (hd : 0 ≤ D) (hl : SubLC K D) (hu : ∀ P, B P = 1 → D P = 1) :
    ∃ t : ℝ, 0 < t ∧ ∀ ε : ℝ, 0 ≤ ε → ε < t → ε < 1 →
      Dlt K ((1-ε) • B+ε • D) := by
  have hA : 0 ≤ Fraction B := by
    intro P
    by_cases he : B P = 1
    · simp [Fraction,he]
    simpa [Fraction,Finsupp.filter_apply,he] using h.1.1 P
  let F := D-B+Fraction B
  have hF : 0 ≤ F := by
    intro P
    by_cases he : B P = 1
    · simp [F,Fraction,he,hu P he]
    simpa [F,Fraction,Finsupp.filter_apply,he] using hd P
  obtain ⟨r,hr,hup⟩ := fraction_margin hp hf h hA le_rfl
  obtain ⟨t,ht,hsub⟩ := lc_margin (D := F) hf h hr hup
    (by rw [show B+F-Fraction B = D by unfold F; abel]; exact hl)
  refine ⟨t,ht,fun ε hε hεt hε1 => ?_⟩
  apply dlt_lower (dlt_interior hf h hF hsub hε hεt) (realCartierOfFactorial hf _)
    (add_nonneg (smul_nonneg (sub_nonneg.mpr hε1.le) h.1.1) (smul_nonneg hε hd))
  apply sub_nonneg.mp
  rw [show B+ε • F-((1-ε) • B+ε • D) = ε • Fraction B by unfold F; module]
  exact smul_nonneg hε hA

private theorem mixed_fraction (h : Dlt K B) (hd : 0 ≤ D) (hl : SubLC K D)
    (ha : A ≤ Fraction D) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1) :
    ε • A ≤ Fraction ((1-ε) • B+ε • D) := by
  intro P
  rw [Fraction,Finsupp.filter_apply]
  split
  · have hle : ε • A ≤ (1-ε) • B+ε • D :=
      (smul_le_smul_of_nonneg_left (ha.trans (fraction_le hd)) hε).trans
        (le_add_of_nonneg_left (smul_nonneg (sub_nonneg.mpr hε1.le) h.1.1))
    exact hle P
  · rename_i hh
    have he : ((1-ε) • B+ε • D) P = 1 := not_not.mp hh
    simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at he
    rw [Finsupp.smul_apply,smul_eq_mul]
    rcases hε.eq_or_lt with h0|hp
    · rw [← h0,zero_mul]
    have hu : D P = 1 := le_antisymm (hl.bound P) (le_of_not_gt fun hn => by
      linarith only [he,mul_le_mul_of_nonneg_left (h.1.2.bound P) (sub_nonneg.mpr hε1.le),
        mul_lt_mul_of_pos_left hn hp])
    exact mul_nonpos_of_nonneg_of_nonpos hε ((ha P).trans (by simp [Fraction,hu]))

private theorem restore_donor (hp : p.Prime) (s : Stage W) (S : ExceptionalState s)
    {D : Divisor s.X} (hd : Dlt s.K D) (he : RelLinEq s.π D s.B)
    (hu : ∀ P, s.B P = 1 → D P = 1) (ha : AmpleFraction s.π D) :
    ∃ A H, Margin S.stage A H := by
  have hx := s.pair.1.2.1.1
  obtain ⟨M,hM,_,_⟩ := pullbackExists hx S.φ.normalW S.φ.a s.D s.pair.1.2.1.2.2
  obtain ⟨N,hN,_,_⟩ := pullbackExists S.φ.normal S.φ.normalW S.φ.b S.stage.D
    S.pair.1.2.1.2.2
  have hle : N ≤ M := by
    intro P
    obtain ⟨x,y,hx',hy',hle,_⟩ := S.comparison.1.2 P
    rw [(hN P).unique hy' S.φ.normal,(hM P).unique hx' hx]
    exact hle
  obtain ⟨G,hg,_⟩ := transformUnique hx S.φ D
  change PullsTo S.φ.a (s.K+s.B) M at hM
  change PullsTo S.φ.b (S.K+S.B) N at hN
  obtain ⟨_,M',N',hm',hn',hle'⟩ := adjust_graph S.φ hx hM hN hle he hg S.boundary
  have hsub := compare_lc S.φ hd.1.2 S.pair.1.2.1.2.1 S.canonical
    (realCartierOfFactorial S.fac _) hm' hn' hle'
  have hunit (Q) (hQ : S.B Q = 1) : G Q = 1 := by
    obtain ⟨E,hE⟩ := (S.φ.b.primeOver S.φ.normal Q).exists
    let P : Prime s.X := ⟨S.φ.a.f E.val,S.φ.noExtraction E (by rw [hE];exact Q.property)⟩
    rw [hg E P Q rfl hE]
    exact hu P ((S.boundary E P Q rfl hE).symm.trans hQ)
  obtain ⟨x,hx',hxD⟩ := mix hp s.fac s.pair hd.1.1 hd.1.2 hu
  obtain ⟨y,hy',hyD⟩ := mix hp S.fac S.pair (transform_nonneg S.φ hg hd.1.1) hsub hunit
  obtain ⟨ε,hε,hε'⟩ := exists_between (lt_min (lt_min hx' hy') one_pos)
  obtain ⟨hεxy,hε1⟩ := lt_min_iff.mp hε'
  obtain ⟨hεx,hεy⟩ := lt_min_iff.mp hεxy
  let F := (1-ε) • s.B + ε • D
  let F' := (1-ε) • S.B + ε • G
  have hF := hxD ε hε.le hεx hε1
  have hF' := hyD ε hε.le hεy hε1
  have ht : TransformsTo S.φ F F' := by
    intro E P Q hp hq
    simp only [F,F',Finsupp.add_apply,Finsupp.smul_apply,
      S.boundary E P Q hp hq,hg E P Q hp hq]
  have heF : RelLinEq s.π F s.B := (he.smul ε).congrDiff (by unfold F; module)
  obtain ⟨heF',M'',N'',hm'',hn'',hle''⟩ := adjust_graph S.φ hx hM hN hle heF ht S.boundary
  obtain ⟨J,hJ,hpos,hs⟩ := ha
  obtain ⟨J',hJ',_⟩ := transformUnique hx S.φ (ε • J)
  have hJf := transform_fraction S.φ hJ' ht (mixed_fraction s.pair hd.1.1 hd.1.2 hs hε.le hε1)
  obtain ⟨A,hA,heq,hkeep,H,hH,hamp,hfrac⟩ :=
    restore_fraction hp S.φ s.proj s.fac hF S.fac hF' S.canonical (C := 0) le_rfl
      hm'' (by rw [add_zero];exact hn'') hle'' (smul_nonneg hε.le hJ)
      (Session5.scaleAmple hpos hε) hJ' hJf
  refine ⟨A,H,hA,hamp,hH,hfrac,?_,?_⟩
  · intro C hv
    have hnum := numericalOfLinear S.φ.ρ S.φ.projective S.φ.normal _ _ (heq.trans heF')
    have hnum' : NumEq S.φ.ρ (S.K+A) (S.K+S.B) := by
      unfold NumEq
      rwa [add_sub_add_left_eq_sub]
    exact degree_eq S.φ.normal (realCartierOfFactorial S.fac _) (realCartierOfFactorial S.fac _)
      hnum' hv
  · intro Q hQ
    exact hkeep Q (by change S.B Q = 1 at hQ; simp [hQ,hunit Q hQ] <;> ring)

theorem History.margin_of_restart {f : W.S ⟶ U.S} {z : U.S} {n : ℕ} {s : Stage W} {v : ℝ}
    (A : History f z p n s) (hp : p.Prime) (hc : 0 ≤ s.C) (hv : 0 < v) (hr : Restart s v) :
    ∃ D H, Margin A.T.stage D H := by
  obtain ⟨D,hd,he,hunits,H,hH,hamp,hfrac⟩ := restart_before hp s hc le_rfl hv hr
  rw [zero_smul,add_zero] at he
  obtain ⟨u,i,hu,heq,hi,hπ,hr, hk,hb,_⟩ := A.restricts
  let R : Spread W := ⟨A.B,A.j,A.openImage,A.overK,A.start⟩
  have hover := Shrink.overK (S := whole s) (T := R) (s := s) heq hπ
  have hpair := Open.dlt i hover A.start.pair.1.2.1.1 s.fac A.start.fac hd hd.1.1 le_rfl
  have hK : Open.divisor i s.K = A.start.K := by
    ext P; exact (((Open.proper _).mp hk).2 P).symm
  have hB : Open.divisor i s.B = A.start.B := by
    ext P; exact (((Open.proper _).mp hb).2 P).symm
  rw [hK] at hpair
  have hlin := Open.relative i u hπ he
  rw [hB] at hlin
  refine restore_donor hp A.start A.T hpair hlin (fun Q hQ =>
    hunits (Open.prime i Q) ((((Open.proper _).mp hb).2 Q).symm.trans hQ))
    ⟨Open.divisor i H,fun Q => hH (Open.prime i Q),Open.ample i u hπ hr hamp,fun Q => ?_⟩
  change Open.divisor i H Q ≤ Fraction (Open.divisor i D) Q
  refine (hfrac (Open.prime i Q)).trans_eq ?_
  simp only [Fraction,Finsupp.filter_apply] <;> exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

end BCHM.Graphs.Discard
end
