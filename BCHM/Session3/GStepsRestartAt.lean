module

public import BCHM.Session3.GStepsRetainedStop
import BCHM.Session4.DirRestart
import BCHM.Session4.DirShiftBase
import BCHM.Session5.Box
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith

/-!
# Retaining a prime at a restart

Use the single-prime argument of Session4.DirReplaced at the upper
endpoint. The initial replacement and the limiting replacement can
be chosen independently, since only the selected prime must agree.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical Topology
universe u
namespace BCHM.Graphs.Cuts
open Session1 Session4 Directed
variable {k : Type u} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p]
    {U : Variety k} {s : Stage U} {v x : ℝ} {P : Prime s.X}

theorem at_restart (hp : p.Prime) (hc : 0 ≤ s.C)
    {δ : ℝ} (hd : 0 < δ) (hctl : δ • s.C ≤ Fraction s.B)
    (h : Restart s v) (hP : s.B P = 1) : Nonempty (Reserve s P v) := by
  have h0 : s.C P = 0 := by
    have hh := hctl P
    simp only [Fraction,Finsupp.filter_apply,hP,ne_eq,not_true_eq_false,
      ite_false,Finsupp.smul_apply,smul_eq_mul] at hh
    exact le_antisymm (nonpos_of_mul_nonpos_right hh hd) (hc P)
  obtain ⟨W,T,q,a,b,L,G,A,A',hn,hq,hf,hg,he,hsmall,ht,hB,
    ⟨M,N,hm,hn',hle⟩,ha,_,hA,hfrac,htA,_⟩ := h
  let φ : BirationalContraction q :=
    ⟨s.X,s.pair.1.2.1.1,s.π,s.proj,T,hn,a,b,he,fun E hE =>
      by_contra fun hh => hsmall E hh hE⟩
  obtain ⟨E,hE,_⟩ := b.primeOver s.pair.1.2.1.1 P
  let J : Prime W := ⟨_,φ.noExtraction E (by change Order.coheight (b.f E.val) = 1; rw [hE,P.property])⟩
  have hJ : G J = 1 := by rw [← hB E J P rfl hE]; simp [hP,h0]
  have hc' : (0:ℝ) < 1/2 := by norm_num
  have hc₁ : (1/2:ℝ) ≤ 1/2 := le_rfl
  obtain ⟨G',hG',hlin,hunits,hlow⟩ := one_unit hp hq hf hg hJ ha hA hfrac hc' hc₁
  obtain ⟨H,hH,_⟩ := transformUnique hg.1.2.1.1 φ G'
  change PullsTo b (s.K+s.B+v • s.C) N at hn'
  rw [add_assoc] at hn'
  obtain ⟨he',M',N',hm',hn'',hle'⟩ := adjust_graph φ hg.1.2.1.1 hm hn' hle hlin hH hB
  have hK := s.pair.1.2.1.2.1
  have hcart := realCartierOfFactorial s.fac (s.K+H)
  have hzero := unique_over φ hG'.1.2 (dlt_unique hp hG' hunits) hK ht
    hcart hm' hn'' hle' (J := E) rfl hE
  have hsub := compare_lc φ hG'.1.2 hK ht hcart hm' hn'' hle'
  have hpos := transform_nonneg φ hH hG'.1.1
  have hpair := dlt_of_unique s.pair hP ⟨hpos,hsub⟩ hzero
  have hfa : (1/2 : ℝ) • A' ≤ Fraction H := by
    intro Q
    obtain ⟨I,hI,_⟩ := b.primeOver s.pair.1.2.1.1 Q
    let R : Prime W := ⟨_,φ.noExtraction I (by change Order.coheight (b.f I.val) = 1; rw [hI,Q.property])⟩
    rw [Finsupp.smul_apply,htA I R Q rfl hI]
    by_cases he : H Q = 1
    · have hR := (hunits R).mp ((hH I R Q rfl hI).symm.trans he)
      have hA0 : A J = 0 := le_antisymm ((hfrac J).trans (by simp [Fraction,hJ])) (ha J)
      simp [Fraction,he,hR,hA0]
    have h₁ := (hfrac.trans (fraction_le hg.1.1)) R
    have h₂ := hlow R
    rw [Fraction,Finsupp.filter_apply,ite_eq_left he,hH I R Q rfl hI,smul_eq_mul]
    rw [Finsupp.smul_apply,smul_eq_mul] at h₂
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hc₁ (show 0 ≤ G R from hg.1.1 R)]
  have htA' : TransformsTo φ ((1/2 : ℝ) • A) ((1/2 : ℝ) • A') := by
    intro E R Q hr hq
    rw [Finsupp.smul_apply,Finsupp.smul_apply,htA E R Q hr hq]
  have hp' : (0:ℝ) < 1/2 := by norm_num
  obtain ⟨F,hF,heF,hret,hamp⟩ := restore_fraction hp φ hq hf hG' s.fac hpair ht
    (C := 0) le_rfl hm' (by rw [add_zero]; exact hn'') hle' (smul_nonneg hp'.le ha)
    (Session5.scaleAmple hA hp') htA' hfa
  have hunit : H P = 1 := (hH E J P rfl hE).trans ((hunits J).mpr rfl)
  exact reserve hp hF (heF.trans he') (hret P hunit) hamp

theorem by_restart (hp : p.Prime) (hc : 0 ≤ s.C)
    {δ : ℝ} (hd : 0 < δ) (hctl : δ • s.C ≤ Fraction s.B)
    (h : Restart s v) (hP : s.B P = 1) (hx : 0 ≤ x) (hle : x ≤ v) :
    Nonempty (Reserve s P x) := by
  rcases hle.eq_or_lt with rfl | hlt
  · exact at_restart hp hc hd hctl h hP
  obtain ⟨B,hB,he,hu,ha⟩ := restart_before hp s hc hx hlt h
  exact reserve hp hB he (hu P hP) ha

end BCHM.Graphs.Cuts

namespace BCHM.Graphs.OpenSteps
open Cuts Directed
variable {k : Type u} [Field k] [IsAlgClosed k] {p n : ℕ} [CharP k p]
    {U W : Variety k} {f : W.S ⟶ U.S}

theorem avoids_at_reserve (D : OpenSteps f) (hp : p.Prime) (ih : Through.{u} p (n-1))
    (z : U.S) (keeps : ∀ i, f ⁻¹' {z} ⊆ Set.range (D.S i).j)
    (hd : InRange p (D.S 0).stage.X)
    (dim : topologicalKrullDim (D.S 0).stage.X.S = n)
    (hc : 0 ≤ (D.S 0).stage.C)
    (hδ : ∃ δ : ℝ, 0 < δ ∧ δ • (D.S 0).stage.C ≤ Fraction (D.S 0).stage.B)
    (v : ℝ) (hv : D.r 0 ≤ v)
    (reserve : ∀ P : Prime (D.S 0).stage.X, (D.S 0).stage.B P = 1 →
      ∀ x : ℝ, 0 ≤ x → x ≤ v → Nonempty (Reserve (D.S 0).stage P x)) :
    ∀ᶠ i in atTop, ¬ D.activeAt z i := by
  by_contra hn
  have ht : ∃ᶠ i in atTop, D.activeAt z i :=
    (not_eventually.mp hn).mono fun _ h => not_not.mp h
  have ho := D.retains_of_active z keeps ht
  obtain ⟨y,hy,R,h,hfreq⟩ := D.track_at hp hd ho ht
  obtain ⟨δ,hδ,hctl⟩ := hδ
  have hz : (D.S 0).stage.C (R 0) = 0 := by
    have hh := hctl (R 0)
    simp only [Fraction,Finsupp.filter_apply,h.unit 0,ne_eq,not_true_eq_false,
      ite_false,Finsupp.smul_apply,smul_eq_mul] at hh
    exact le_antisymm (nonpos_of_mul_nonpos_right hh hδ) (hc _)
  obtain ⟨A⟩ := reserve (R 0) (h.unit 0) _ le_rfl ((D.pos 0).le.trans hv)
  let A₀ : OpenReplacement (D.S 0).stage (R 0) :=
    ⟨A.B,A.pair,by simpa using A.rel,A.unit,A.unique⟩
  let B (i : ℕ) := Nat.rec (motive := fun i => OpenReplacement (D.S i).stage (R i))
    A₀ (fun i B => (h.replaceStep i B).choose) i
  let u := fun i => Classical.choice (h.replaceStep i (B i)).choose_spec
  obtain ⟨X,w⟩ := path_exists B u hp hd h hz
  let x := ⨅ i, D.r i
  have hb : BddBelow (Set.range D.r) :=
    ⟨0,by rintro _ ⟨i,rfl⟩; exact (D.pos i).le⟩
  have hx : 0 ≤ x := le_ciInf fun i => (D.pos i).le
  have h₀ := reserve (R 0) (h.unit 0) _ hx ((ciInf_le hb 0).trans hv)
  have hstop := stops_on_prime (u := u) (X := X) hp hd dim
    (fun d h => (ih k d (by omega)).factorialize) (fun _ => cover_of_range hp ih)
    ho hy h (tendsto_atTop_ciInf D.mono hb) (reserve_all hp h (ciInf_le hb) h₀)
    (fun i => Classical.choice (w i))
  obtain ⟨i,hi,hni⟩ := (hfreq.and_eventually hstop).exists
  exact hni hi

theorem avoids_at_restart (D : OpenSteps f) (hp : p.Prime) (ih : Through.{u} p (n-1))
    (z : U.S) (keeps : ∀ i, f ⁻¹' {z} ⊆ Set.range (D.S i).j)
    (hd : InRange p (D.S 0).stage.X)
    (dim : topologicalKrullDim (D.S 0).stage.X.S = n)
    (hc : 0 ≤ (D.S 0).stage.C)
    (hδ : ∃ δ : ℝ, 0 < δ ∧ δ • (D.S 0).stage.C ≤ Fraction (D.S 0).stage.B)
    (v : ℝ) (hv : D.r 0 ≤ v) (hr : Restart (D.S 0).stage v) :
    ∀ᶠ i in atTop, ¬ D.activeAt z i := by
  refine D.avoids_at_reserve hp ih z keeps hd dim hc hδ v hv ?_
  obtain ⟨δ,hδ,hctl⟩ := hδ
  exact fun _ hP _ hx hle => by_restart hp hc hδ hctl hr hP hx hle

end BCHM.Graphs.OpenSteps
end
