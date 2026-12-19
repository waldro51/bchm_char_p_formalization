module
public import BCHM.Session3.PencilTorus
import BCHM.Session3.GraphSlope
import BCHM.Session4.ExDimension
import BCHM.Session2.ResolutionProduct
import Mathlib.Tactic.Linarith

/-! Crepant comparison on the normalized pencil and restriction to
the torus. All the other unit primes retain a strictly negative class. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.Reduction
open Session3 Session3.Glue Session3.Zero Comparison Session5
variable {k : Type u} [Field k] [IsAlgClosed k] {X W : Variety k}
  {D : TwoFloors X W} {C : Crossing D} {J : PencilWeights C} {g : Pencil J}
  {p : ℕ} {B : Divisor X}

theorem Full.effective (H : Full g B) (h : Prepared p D B) : 0 ≤ H.G := by
  intro P
  change 0 ≤ H.G P
  by_cases he : P = g.E
  · rw [he,H.one];exact zero_le_one
  obtain ⟨Q,_,hq⟩ := H.strict P he
  rw [hq]
  exact h.data.dlt.1.1 Q

theorem Full.support (H : Full g B) (P : Prime g.Y) (hp : H.G P ≠ 0) :
    P = g.E ∨ ∃ Q : Prime X, B Q ≠ 0 ∧ g.r.f P.val = Q.val := by
  by_cases he : P = g.E
  · exact .inl he
  obtain ⟨Q,he,hq⟩ := H.strict P he
  exact .inr ⟨Q,hq.symm.trans_ne hp,he⟩

set_option maxHeartbeats 500000 in
theorem Full.dlt (H : Full g B) (h : Prepared p D B) (hg : g.Properties)
    (V : Window g.f H.K H.G) (ht : Set.range V.j ⊆ g.torus)
    (hs : ∀ y : g.Y.S, g.f.f y ∈ g.torus → SNCAt B (g.r.f y) → SNCAt H.G y) :
    Dlt (Open.divisor V.i H.K) (Open.divisor V.i H.G) := by
  have hy := g.gx.1
  have hz := normal V.i hy
  have hk := Open.canonical V.i V.hi H.canonical
  have hf := Open.factorial V.i hg.1
  have hsub : SubPair H.K H.G := ⟨hy,H.canonical,realCartierOfFactorial hg.1 _⟩
  obtain ⟨U,hu,hzero⟩ := h.data.dlt.2
  have disc (T : Variety k) (hn : IsNormal T.S) (a : Modification T V.Y) (E : Prime T) :
      ∃ d, LogDiscrepancy a (Open.divisor V.i H.K) (Open.divisor V.i H.G) E d ∧
      0 ≤ d ∧ (d = 0 → g.r.f (V.i (a.f E.val)) ∈ U) := by
    obtain ⟨Z,b,j,hz,hj,he⟩ := Open.extend V.i V.hi a hn
    let c := Resolution.compose g.r b
    obtain ⟨d,hd,hpos⟩ := h.data.dlt.1.2.2 Z hz c (Open.prime j E)
    have hdis := (crepantDiscrepancy g.r b c rfl hz D.K B H.K H.G h.data.dlt.1.2.1
      hsub H.push H.pull (Open.prime j E) d).mpr hd
    refine ⟨d,Open.discrepancy a b V.i j V.hi he hdis,hpos,fun e => ?_⟩
    have hmem := hzero Z hz c (Open.prime j E) (e ▸ hd)
    change g.r.f ((j ≫ b.f) E.val) ∈ U at hmem
    rw [he] at hmem
    exact hmem
  refine ⟨⟨fun P => H.effective h (Open.prime V.i P),⟨hz,hk,realCartierOfFactorial hf _⟩,?_⟩,
    V.i ⁻¹ᵁ (g.r.f ⁻¹ᵁ U),?_,?_⟩
  · intro T hn a E
    obtain ⟨d,hd,hpos,_⟩ := disc T hn a E
    exact ⟨d,hd,hpos⟩
  · intro y hmem
    have htor : g.f.f (V.i y) ∈ g.torus :=
      ht (show V.i y ∈ g.f.f ⁻¹' Set.range V.j by rw [← V.image];exact Set.mem_range_self _)
    exact Open.snc V.i y (hs _ htor (hu _ hmem)) (fun _ he => he)
  · intro T hn a E hE
    obtain ⟨d,⟨L,hl,hp,hc⟩,_,h0⟩ := disc T hn a E
    obtain ⟨M,hm,hr,hc'⟩ := hE
    obtain rfl := (canonicalLift a hz hn _ hk).unique ⟨hl,hp⟩ ⟨hm,hr⟩
    have := hc.unique hc' hz
    exact h0 (by linarith)

theorem Full.source_keeps (H : Full g B) (h : Prepared p D B) (hg : g.Properties)
    (V : Window g.f H.K H.G) (ht : Set.range V.j ⊆ g.torus)
    (hs : ∀ y : g.Y.S, g.f.f y ∈ g.torus → SNCAt B (g.r.f y) → SNCAt H.G y) :
    Data p V.b (Open.divisor V.i H.K) (Open.divisor V.i H.G) ∧
      (∃ P : Prime V.Y, Open.prime V.i P = g.E) ∧
      ∀ P : Prime V.Y, Open.divisor V.i H.G P = 1 → Ample V.b.f (-P.divisor) := by
  have hd := H.dlt h hg V ht hs
  have hf := Open.factorial V.i hg.1
  have hy := g.gx.1
  have hz := hd.1.2.1.1
  have hsmall := small g.f V.b V.i V.j V.comm hg.2.1
  have hn : ¬ Ample V.b.f (Open.divisor V.i H.K + Open.divisor V.i H.G) :=
    fun ha => V.noFlip hg.1 (Open.flip_self V.b hz hf hsmall V.hc _ _ ha)
  have hE := anti_exceptional H hg V ht
  obtain ⟨hne,hnum⟩ := Open.nontrivial V.b hz hf hE hn
  have hr := Open.rank hy hz hg.1 V.i V.hi V.j V.comm hg.2.2.1 ⟨_,hnum⟩
  have hrange := (V.dim.trans (Session4.dimensionOfModification g.r)).trans_lt h.data.range.2
  refine ⟨⟨⟨h.data.range.1,hrange⟩,hf,hsmall,V.hc,hr,hd,
    fun Q => H.rational h (Open.prime V.i Q),?_⟩,?_,?_⟩
  · obtain ⟨q,hq,he⟩ := H.slope
    have hneg := anti_slope g.f hy hg.1 hg.2.2.2.2.2.1 hq he
    convert Open.ample V.i V.j V.comm V.image hneg using 1
    ext; rfl
  · by_contra hnone
    apply hne
    ext P
    have hn : g.E ≠ Open.prime V.i P := fun e =>
      hnone ⟨P,e.symm⟩
    simp [Prime.divisor,hn]
  · intro P hp
    let Q := Open.prime V.i P
    by_cases he : Q = g.E
    · rw [← prime_eq V.i P]
      change Ample _ (-(Open.divisor V.i Q.divisor))
      rw [he]
      convert hE using 1
      ext; rfl
    have hm : g.f.f Q.val ∈ g.torus :=
      ht (show V.i P.val ∈ g.f.f ⁻¹' Set.range V.j by rw [← V.image];exact Set.mem_range_self _)
    obtain ⟨hS,hA⟩ := no_axes hg Q hm
    obtain ⟨q,hq,hh⟩ := H.other Q hp he hS hA
    exact V.anti P (anti_slope g.f hy hg.1 hg.2.2.2.2.2.1 hq hh)

theorem Full.source (H : Full g B) (h : Prepared p D B) (hg : g.Properties)
    (V : Window g.f H.K H.G) (ht : Set.range V.j ⊆ g.torus)
    (hs : ∀ y : g.Y.S, g.f.f y ∈ g.torus → SNCAt B (g.r.f y) → SNCAt H.G y) :
    Data p V.b (Open.divisor V.i H.K) (Open.divisor V.i H.G) ∧
      (∃ P : Prime V.Y, Open.divisor V.i H.G P = 1) ∧
      ∀ P : Prime V.Y, Open.divisor V.i H.G P = 1 → Ample V.b.f (-P.divisor) := by
  obtain ⟨hd,⟨P,hP⟩,ha⟩ := H.source_keeps h hg V ht hs
  exact ⟨hd,⟨P,(congrArg H.G hP).trans H.one⟩,ha⟩

end BCHM.Graphs.Reduction
end
