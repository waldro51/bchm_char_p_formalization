module

public import BCHM.Types.Induction
public import BCHM.Session3.GStepsInductive
import BCHM.Session2.FloorTrace
import BCHM.Session2.CutIdentify
import BCHM.Session4.ExDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two-floor comparison uses the program in one lower dimension
through the polarizations of the two normalized primes. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison
variable {k : Type u} [Field k] {X W : Variety k} {D : TwoFloors X W}
  {C : Crossing D} {L : Prime X}
open FloorInput

theorem compareLabel [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    {d₀ : ℕ} (dim : topologicalKrullDim X.S = d₀) (prior : BCHM.Through.{u} p (d₀-1))
    (hd : InRange p X) (hn : 3 ≤ topologicalKrullDim X.S)
    {M : Prime X} {i j : ℤ} {f : X.F} (B : Base C L)
    (h : Label C L M B.a i j f) : Nonempty (B.Result p M i j f) := by
  have he := B.R.K.dim
  rw [he] at hn
  have hh : 3 ≤ B.n+1 := by exact_mod_cast hn
  have hdim : B.n + 1 = d₀ := by exact_mod_cast he.symm.trans dim
  obtain ⟨T,hT⟩ := Graphs.SystemGap.comparison_of_through (n := d₀) hp prior B.setup
    (by omega) (by omega) hd
  exact B.compare h hp hd T hT

theorem onBoth [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    {d₀ : ℕ} (dim : topologicalKrullDim X.S = d₀) (prior : BCHM.Through.{u} p (d₀-1))
    (hd : InRange p X) (hn : 3 ≤ topologicalKrullDim X.S) (C : Crossing D) :
    (∃ B : Base C D.S, Nonempty (B.Result p D.A 0 1 C.u)) ∧
    (∃ B : Base C D.A, Nonempty (B.Result p D.S 1 0 C.t)) := by
  obtain ⟨δ,h₁,h₂,h₃,h₄,h₅,h₆⟩ := lowerOtherFloor D
  obtain ⟨⟨I,hI⟩,⟨J,hJ⟩⟩ := inputs C δ h₁ h₂ h₃ h₄ h₅ h₆
  obtain ⟨B,hB⟩ := prepare hp hd I
  obtain ⟨A,hA⟩ := prepare hp hd J
  refine ⟨⟨B,compareLabel hp dim prior hd hn B ⟨rfl,?_,D.distinct.symm,?_,?_⟩⟩,
    ⟨A,compareLabel hp dim prior hd hn A ⟨add_comm _ _,?_,D.distinct,?_,?_⟩⟩⟩
  · rw [← add_assoc]; exact D.dlt
  · rw [hB,hI]; push_cast; ring
  · simpa [Weight] using C.divu
  · rw [← add_assoc,add_comm D.A.divisor]; exact D.dlt
  · rw [hA,hJ]; push_cast; ring
  · simpa [Weight] using C.divt

-- @supports cmp:two
-- @proof cmp:bothSides | 4052 | hard
/-- Applying the one-prime comparisons to the same ambient systems gives
effective divisors of the other sections and lc pairs on both targets. -/
theorem compareBothSides [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    {d₀ : ℕ} (dim : topologicalKrullDim X.S = d₀) (prior : BCHM.Through.{u} p (d₀-1))
    (hd : InRange p X) (hn : 3 ≤ topologicalKrullDim X.S) (C : Crossing D) :
    ∃ (R : Side C D.S) (U : Side C D.A) (F : Divisor R.T) (G : Divisor U.T),
      CutDivisors R U F G := by
  obtain ⟨⟨B,⟨R⟩⟩,⟨A,⟨U⟩⟩⟩ := onBoth hp dim prior hd hn C
  exact ⟨B.side R.T R.Q R.Λ R.I,A.side U.T U.Q U.Λ U.I,R.G,U.G,
    R.valid,U.valid,R.sectionEq,U.sectionEq,R.graph.lc,U.graph.lc,R.effective,U.effective⟩

-- @supports cmp:two cmp:collapsed
-- @proof cmp:lost | 4098 | hard
/-- A crossing contracted to a smaller image cannot contribute a prime
on either comparison, by restricting the graph error to a moving curve. -/
theorem lostCrossing [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    {d₀ : ℕ} (dim : topologicalKrullDim X.S = d₀) (prior : BCHM.Through.{u} p (d₀-1))
    (hd : InRange p X) (hn : 3 ≤ topologicalKrullDim X.S)
    (C : Crossing D) (hl : ¬ Retained C) :
    ∃ (R : Side C D.S) (U : Side C D.A), CutDivisors R U 0 0 := by
  obtain ⟨⟨B,⟨R⟩⟩,⟨A,⟨U⟩⟩⟩ := onBoth hp dim prior hd hn C
  refine ⟨B.side R.T R.Q R.Λ R.I,A.side U.T U.Q U.Λ U.I,?_⟩
  have h : CutDivisors (B.side R.T R.Q R.Λ R.I) (A.side U.T U.Q U.Λ U.I) R.G U.G :=
    ⟨R.valid,U.valid,R.sectionEq,U.sectionEq,R.graph.lc,U.graph.lc,R.effective,U.effective⟩
  rwa [R.lost hl C.cut,U.lost hl (by rw [Set.inter_comm,C.cut])] at h

def FloorOnSide (R : Side C L) (E : Prime R.T) : Prop :=
  Plt R.K (R.Λ + E.divisor) ∧ R.H E = 0 ∧ R.Q E = 0 ∧
    R.π E.val = D.f.f C.x ∧ ∀ y ∈ E.locus, Order.coheight y ≤ 2 → y ∉ R.I.support

theorem markFloor [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hd : InRange p X) (hc : Retained C) {M : Prime X} {i j : ℤ} {f : X.F}
    (B : Base C L) (R : B.Result p M i j f) (ho : Dlt D.K (L.divisor+(M.divisor+D.B)))
    (hm : M ≠ L) (hcut : L.locus ∩ M.locus = closure {C.x}) :
    ∃ E : Prime R.T.T, R.G = E.divisor ∧ FloorOnSide (B.side R.T R.Q R.Λ R.I) E := by
  obtain ⟨U⟩ := R.axis hc hcut
  have hin := B.branch hp hd M ho hm
  have he := U.divisor hc hin hcut
  have hplt := U.plt hp hd hc ho hm hin hcut
  refine ⟨U.P,he,hplt,(U.zero hc).1,(U.zero hc).2,U.over,?_⟩
  intro y hy hcy
  apply R.split
  have := D.affine
  have hdim : InRange p R.T.T := by
    refine ⟨hd.1,?_⟩
    rw [Session4.dimensionOfModification R.T.τ]
    change topologicalKrullDim B.U.S < p
    rw [← Session4.dimensionOfModification B.g]
    have h := hd.2
    rw [Retention.normalizedDimension B.N] at h
    exact (le_add_of_nonneg_right zero_le_one).trans_lt h
  rw [add_comm R.Λ] at hplt
  have hq := (B.fullShift R.T R.compared hm R.shifted).1
  rw [he,add_comm R.Λ] at hq
  exact splitAt hp hdim (B.ample R.T) R.T.K hplt R.valid.2.2.2.2.1 hq y hcy hy

-- @supports cmp:two
-- @proof cmp:pltTargets | 4111 | research
/-- For a retained cut the other section defines one reduced plt floor
on each model. Local surface trace surjectivity removes the comparison
ideals at every point of height at most one on these floors. -/
theorem pltTargets [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    {d₀ : ℕ} (dim : topologicalKrullDim X.S = d₀) (prior : BCHM.Through.{u} p (d₀-1))
    (hd : InRange p X) (hn : 3 ≤ topologicalKrullDim X.S)
    (C : Crossing D) (ht : Retained C) :
    ∃ (R : Side C D.S) (U : Side C D.A) (E : Prime R.T) (F : Prime U.T),
      CutDivisors R U E.divisor F.divisor ∧ FloorOnSide R E ∧ FloorOnSide U F := by
  obtain ⟨⟨B,⟨R⟩⟩,⟨A,⟨U⟩⟩⟩ := onBoth hp dim prior hd hn C
  obtain ⟨E,hE,he⟩ := markFloor hp hd ht B R (by rw [← add_assoc];exact D.dlt)
    D.distinct.symm C.cut
  obtain ⟨F,hF,hf⟩ := markFloor hp hd ht A U
    (by rw [← add_assoc,add_comm D.A.divisor];exact D.dlt) D.distinct
    (by rw [Set.inter_comm,C.cut])
  refine ⟨B.side R.T R.Q R.Λ R.I,A.side U.T U.Q U.Λ U.I,E,F,?_,he,hf⟩
  have h : CutDivisors (B.side R.T R.Q R.Λ R.I) (A.side U.T U.Q U.Λ U.I) R.G U.G :=
    ⟨R.valid,U.valid,R.sectionEq,U.sectionEq,R.graph.lc,U.graph.lc,R.effective,U.effective⟩
  rwa [hE,hF] at h

-- @supports cmp:two
-- @proof cmp:identifyCuts | 4123 | hard
/-- The normalized order infima of sections restricted to the old crossing
identify the two ample models and the two restricted weights. -/
theorem identifyCuts [IsAlgClosed k] (ht : Retained C)
    (R : Side C D.S) (U : Side C D.A) (E : Prime R.T) (F : Prime U.T)
    (hc : CutDivisors R U E.divisor F.divisor) (he : FloorOnSide R E) (hf : FloorOnSide U F) :
    ∃ G : Cut C, G.OnSide R 0 1 C.u ∧ G.OnSide U 1 0 C.t ∧ G.Valid := by
  obtain ⟨G,hG,hR,⟨A⟩,_⟩ := Cuts.make ht R hc.1
    (by simp [Prime.divisor,D.distinct.symm,D.floor.2.1]) E he hc.2.2.1
  obtain ⟨J,hJ,_,⟨B⟩,ν,hν,hI⟩ := Cuts.make ht U hc.2.1
    (by simp [Prime.divisor,D.distinct,D.floor.2.2.1]) F hf hc.2.2.2.1
  obtain ⟨e,h⟩ := Cuts.identify hG hJ A B
  have hU := Cuts.transport hG A hc.2.1 hf hc.2.2.2.1 ν hν hI e h
  exact ⟨G,hR,hU,hG.centre,hG.index,hG.ample,hG.shift,hG.reduces,hG.principal,
    R,U,hc.1,hc.2.1,hR,hU⟩

-- @proof cmp:two | 4007 | frontier
/-- The two quotient systems admit simultaneous comparisons. Each retained cut
appears with multiplicity one as a plt floor on both sides. Its normalized models,
polarizations and shifts agree. A contracted cut disappears from both sides.
For the opposite and zero signs every cut is retained. -/
theorem twoFloorComparison [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    {d₀ : ℕ} (dim : topologicalKrullDim X.S = d₀) (prior : BCHM.Through.{u} p (d₀-1))
    (range : InRange p X) (hd : 3 ≤ topologicalKrullDim X.S) (C : Crossing D) :
    (0 ≤ D.ρ → Retained C) ∧
    (Retained C → ∃ G : Cut C, G.Valid) ∧
    (¬ Retained C → ∃ (R : Side C D.S) (U : Side C D.A),
      R.Valid ∧ U.Valid ∧ OtherDivisor R 0 1 C.u 0 ∧ OtherDivisor U 1 0 C.t 0) := by
  refine ⟨retainedCrossing hp range hd C, fun h => ?_, fun h => ?_⟩
  · obtain ⟨R, U, E, F, hcut, he, hf⟩ := pltTargets hp dim prior range hd C h
    obtain ⟨G, _, _, hg⟩ := identifyCuts h R U E F hcut he hf
    exact ⟨G, hg⟩
  · obtain ⟨R, U, hr, hu, hf, hg, _⟩ := lostCrossing hp dim prior range hd C h
    exact ⟨R, U, hr, hu, hf, hg⟩

end BCHM.Comparison
end
