module

public import BCHM.Session3.GStepsInductive
import BCHM.Session2.FloorTrace
import BCHM.Session2.CutIdentify
import BCHM.Session4.ExDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import BCHM.Session2.ResolutionReturn
import BCHM.Session2.LeadingMap
import BCHM.Session2.Shifts
import BCHM.Bridge
import Mathlib.Tactic.Abel

/-! This is the comparison on the two sides of a crossing used in
Session2.ComparisonSides and Session2.ComparisonReturn. The comparison
itself is obtained in strictly smaller dimension from the induction
hypothesis, so it works before the global flip theorem is assembled. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.PencilStepCore
variable {k : Type u} [Field k] {X W : Variety k} {D : TwoFloors X W}
  {C : Crossing D} {L : Prime X}
open FloorInput

theorem compareLabel [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    {n : ℕ} (ih : BCHM.Through.{u} p (n-1)) (e : topologicalKrullDim X.S = n)
    (hd : InRange p X) (hn : 3 ≤ topologicalKrullDim X.S)
    {M : Prime X} {i j : ℤ} {f : X.F} (B : Base C L)
    (h : Label C L M B.a i j f) : Nonempty (B.Result p M i j f) := by
  have he := B.R.K.dim
  rw [he] at hn
  have hh : 3 ≤ B.n+1 := by exact_mod_cast hn
  have heq : B.n + 1 = n := by
    have h := he.symm.trans e
    exact_mod_cast h
  obtain ⟨T,hT⟩ := Graphs.SystemGap.comparison_of_through (n := n) hp ih B.setup (by omega) (by omega) hd
  exact B.compare h hp hd T hT

theorem onBoth [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    {n : ℕ} (ih : BCHM.Through.{u} p (n-1)) (e : topologicalKrullDim X.S = n)
    (hd : InRange p X) (hn : 3 ≤ topologicalKrullDim X.S) (C : Crossing D) :
    (∃ B : Base C D.S, Nonempty (B.Result p D.A 0 1 C.u)) ∧
    (∃ B : Base C D.A, Nonempty (B.Result p D.S 1 0 C.t)) := by
  obtain ⟨δ,h₁,h₂,h₃,h₄,h₅,h₆⟩ := lowerOtherFloor D
  obtain ⟨⟨I,hI⟩,⟨J,hJ⟩⟩ := inputs C δ h₁ h₂ h₃ h₄ h₅ h₆
  obtain ⟨B,hB⟩ := prepare hp hd I
  obtain ⟨A,hA⟩ := prepare hp hd J
  refine ⟨⟨B,compareLabel hp ih e hd hn B ⟨rfl,?_,D.distinct.symm,?_,?_⟩⟩,
    ⟨A,compareLabel hp ih e hd hn A ⟨add_comm _ _,?_,D.distinct,?_,?_⟩⟩⟩
  · rw [← add_assoc]; exact D.dlt
  · rw [hB,hI]; push_cast; ring
  · simpa [Weight] using C.divu
  · rw [← add_assoc,add_comm D.A.divisor]; exact D.dlt
  · rw [hA,hJ]; push_cast; ring
  · simpa [Weight] using C.divt

/-- A crossing contracted to a smaller image cannot contribute a prime
on either comparison, by restricting the graph error to a moving curve. -/
theorem lostCrossing [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    {n : ℕ} (ih : BCHM.Through.{u} p (n-1)) (e : topologicalKrullDim X.S = n)
    (hd : InRange p X) (hn : 3 ≤ topologicalKrullDim X.S)
    (C : Crossing D) (hl : ¬ Retained C) :
    ∃ (R : Side C D.S) (U : Side C D.A), CutDivisors R U 0 0 := by
  obtain ⟨⟨B,⟨R⟩⟩,⟨A,⟨U⟩⟩⟩ := onBoth hp ih e hd hn C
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

/-- For a retained cut the other section defines one reduced plt floor
on each model. Local surface trace surjectivity removes the comparison
ideals at every point of height at most one on these floors. -/
theorem pltTargets [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    {n : ℕ} (ih : BCHM.Through.{u} p (n-1)) (e : topologicalKrullDim X.S = n)
    (hd : InRange p X) (hn : 3 ≤ topologicalKrullDim X.S)
    (C : Crossing D) (ht : Retained C) :
    ∃ (R : Side C D.S) (U : Side C D.A) (E : Prime R.T) (F : Prime U.T),
      CutDivisors R U E.divisor F.divisor ∧ FloorOnSide R E ∧ FloorOnSide U F := by
  obtain ⟨⟨B,⟨R⟩⟩,⟨A,⟨U⟩⟩⟩ := onBoth hp ih e hd hn C
  obtain ⟨E,hE,he⟩ := markFloor hp hd ht B R (by rw [← add_assoc];exact D.dlt)
    D.distinct.symm C.cut
  obtain ⟨F,hF,hf⟩ := markFloor hp hd ht A U
    (by rw [← add_assoc,add_comm D.A.divisor];exact D.dlt) D.distinct
    (by rw [Set.inter_comm,C.cut])
  refine ⟨B.side R.T R.Q R.Λ R.I,A.side U.T U.Q U.Λ U.I,E,F,?_,he,hf⟩
  have h : CutDivisors (B.side R.T R.Q R.Λ R.I) (A.side U.T U.Q U.Λ U.I) R.G U.G :=
    ⟨R.valid,U.valid,R.sectionEq,U.sectionEq,R.graph.lc,U.graph.lc,R.effective,U.effective⟩
  rwa [hE,hF] at h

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

theorem validCut [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    {n : ℕ} (ih : BCHM.Through.{u} p (n-1)) (e : topologicalKrullDim X.S = n)
    (range : InRange p X) (hd : 3 ≤ topologicalKrullDim X.S) (C : Crossing D)
    (h : Retained C) : ∃ G : Cut C, G.Valid := by
  obtain ⟨R, U, E, F, hcut, he, hf⟩ := pltTargets hp ih e range hd C h
  obtain ⟨G, _, _, hg⟩ := identifyCuts h R U E F hcut he hf
  exact ⟨G, hg⟩

/-- For two negative floors a contracted crossing gives the flip by the
nowhere vanishing leading section on the first target. -/
theorem contractedCrossing [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    {n : ℕ} (ih : BCHM.Through.{u} p (n-1)) (e : topologicalKrullDim X.S = n)
    (range : InRange p X) (hd : 3 ≤ topologicalKrullDim X.S) (rank : RankOne D.f.f)
    (neg : D.ρ < 0) (C : Crossing D) (hc : ¬ Retained C) : HasFlip D := by
  obtain ⟨R,U,hr,_,⟨b,hb,hb'⟩,_⟩ := lostCrossing hp ih e range hd C hc
  have hl : C.l < 0 := by
    rw [C.slope] at neg
    have hn : (C.l : ℚ) < 0 :=
      neg_of_div_neg_left neg (Nat.cast_nonneg _)
    exact_mod_cast hn
  let m := (-C.l).toNat
  have hm : 0 < m := by unfold m; omega
  have he (Y : Variety k) (G : Divisor Y) : C.l • G = -(m • G) := by
    have h : (m : ℤ) = -C.l := Int.toNat_of_nonneg (neg_nonneg.mpr hl.le)
    rw [← neg_neg C.l,← h,neg_smul,natCast_zsmul]
  have hP : IntegralDiv C.P := by
    intro P
    obtain ⟨a,ha⟩ := primeIntegral D.S P
    have h := C.divt.2 P
    rw [Finsupp.sub_apply,ha] at h
    exact ⟨a - ord P C.t,by rw [Int.cast_sub]; linarith⟩
  apply FanDescent.flipOfFG hp e ih range D rank C.P hP ⟨C.t,C.divt⟩
  apply Leading.side R hr m hm
  obtain ⟨z,hz,hz'⟩ := hr.2.2.2.1
  have hf := principalMul (principalPow C.divu C.h) C.divz
  rw [smul_sub,he] at hf
  have hsec : C.u^C.h*C.z ∈ Sections (m • C.P) := by
    intro x
    apply localMono _ (negativeLocal hf x)
    have h : 0 ≤ C.h • D.A.divisor := smul_nonneg (Nat.zero_le _) (primeEffective D.A)
    rw [show -(C.h • D.A.divisor - C.h • C.Q + (C.h • C.Q + -(m • C.P))) =
      m • C.P - C.h • D.A.divisor by abel]
    exact sub_le_self _ h
  have ht := principalMul (principalPow hb' C.h) hz'
  simp only [Side.weight,zero_smul,one_smul,zero_add,zero_sub,smul_neg,he,neg_add_cancel_left] at ht
  intro x
  refine ⟨R.field (b^C.h*z),⟨_,⟨_,?_,restrictMul (restrictPow hb C.h) hz⟩,rfl⟩,?_⟩
  · simpa [Weight] using hsec
  · rw [map_mul,map_pow]
    refine ⟨ht.1,⊤,trivial,fun P _ => ?_⟩
    rw [← ht.2,Finsupp.neg_apply,Finsupp.smul_apply,nsmul_eq_mul,neg_add_cancel]

/-- Under failure of the flip the unique local crossing of two negative
components cannot be contracted to smaller dimension. -/
theorem failureRetains [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    {n : ℕ} (ih : BCHM.Through.{u} p (n-1)) (e : topologicalKrullDim X.S = n)
    (hd : InRange p X) (hn : 3 ≤ topologicalKrullDim X.S) (hr : RankOne D.f.f)
    (C : Crossing D) (hs : D.ρ < 0) (hf : ¬ HasFlip D) :
    Order.coheight (D.f.f C.x) = 2 := by
  exact of_not_not (fun h => hf (contractedCrossing hp ih e hd hn hr hs C h) : ¬¬ Retained C)

end BCHM.Comparison.PencilStepCore
end
