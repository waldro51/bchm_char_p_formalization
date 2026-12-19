module

public import BCHM.Session1.CriticalCompareCore
public import BCHM.Session1.CriticalAdjunction
public import BCHM.Session2.FloorPlt
public import BCHM.Session2.ComparisonSides
public import BCHM.Session2.ResolutionPencilNormalization
import all BCHM.Session1.SystemsMarkAdjunction
import BCHM.Session3.GraphPerturbation
import Mathlib.Tactic.Module
import BCHM.Session4.ExPullback
import BCHM.Session2.FloorTrace
import BCHM.Session2.CutIdentify
import BCHM.Session5.MovMulti
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Comparison on the two labelled normalized floors. The splitting
criterion on their targets still uses the strict dimension bound. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.FloorInput
open Session5 Graphs
variable {k : Type u} [Field k] {X W : Variety k} {D : TwoFloors X W}
  {L : Prime X} {C : Crossing D}

theorem framesCritical [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hd : ThroughChar p X) (I : Data C L) (N : PrimeNormalization L) :
    ∃ n, Nonempty (Frames I N n) := by
  have hx := D.dlt.1.2.1.1
  obtain ⟨K,R,hl,hr,hR⟩ := simpleFrame D.K hx D.dlt.1.2.1.2.1 N
  obtain ⟨Δ,hΔ⟩ := Bounded.Meeting.restrictBranch D.K I.B I.plt.1 I.zero N K R hl hr
  have hdiff : IsDifferent N D.K I.B R Δ := ⟨I.zero,K,hl,hr,hΔ⟩
  have hk := (Bounded.Meeting.dltAdjunctionCritical hp hd D.K I.B (dlt hp I.plt) I.zero D.factorial N R Δ hdiff).2.1 I.plt
  have hz := adjointOrder hx I.B I.zero N K R hr
  have hrat : RationalDiv K := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,⟨_,_,h⟩,_⟩ := hr
    intro P
    obtain ⟨x,hx,_⟩ := h P
    exact ⟨x,by simpa using hx⟩
  obtain ⟨G,hG,_⟩ := restrictionExists hx N.comparison
    (qcOfRat D.factorial (ratAdd (ratAdd hrat (ratOfQC (D.factorial _ (primeIntegral L)))) I.rational)) hz
  have he := Adjunction.properUnique hx (rationalProper hG) hΔ
  rw [he] at hG
  obtain ⟨n,e,u,v,t,s,he',hu,hv,ht,⟨hX,hw,hK⟩,⟨hY,hs,hL⟩⟩ := hr
  let F : Frame X (n+1) := ⟨hX,(u/e) • wedge X (Fin.cons e t),hw,K,hK⟩
  let G : Frame N.T n := ⟨hY,v • wedge N.T s,hs,R,hL⟩
  have hK' : K L = -1 := by
    simp [Prime.divisor,I.zero] at hz
    linarith
  refine ⟨n,⟨⟨F,G,hl,?_,Δ,
    ⟨⟨hK',e,u,t,v,s,?_,he',hu,ht,rfl,rfl⟩,I.zero,D.floor.1.trans I.nonneg,hG⟩,hk⟩⟩⟩
  · exact ⟨n,e,u,v,t,s,he',hu,hv,ht,⟨hX,hw,hK⟩,⟨hY,hs,hL⟩⟩
  · intro he
    simp [he,ord] at he'

end BCHM.Comparison.FloorInput
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Comparison.FloorInput
open Graphs
variable {k : Type u} [Field k] {X W : Variety k} {D : TwoFloors X W}
  {L : Prime X} {C : Crossing D} {p : ℕ}

theorem prepareCritical [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (hd : ThroughChar p X) (I : Data C L) : ∃ B : Base C L, B.a = I.a := by
  obtain ⟨N,_⟩ := reducedPrime L
  obtain ⟨n,⟨R⟩⟩ := framesCritical hp hd I N
  obtain ⟨U,g,v,hn,hv,hf,he⟩ := Retention.factor D N.comparison
  exact ⟨⟨I,N,n,R,U,hn,g,v,hv,hf,he.symm⟩,rfl⟩

end BCHM.Comparison.FloorInput
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.FloorInput
open Session1 Session4
variable {k : Type u} [Field k] {X W : Variety k} {D : TwoFloors X W}
  {L : Prime X} {C : Crossing D} {p : ℕ}
variable [IsAlgClosed k]
namespace Base
variable (B : Base C L) (T : Target B.setup) {M : Prime X}

theorem graphCritical [CharP k p] (hp : p.Prime) (hd : ThroughChar p X)
    (horig : Dlt D.K (L.divisor+(M.divisor+D.B))) (hm : M ≠ L)
    {Λ G : Divisor T.T} (hb : ComparedBoundary T D.B B.a Λ)
    (hk : KltPair T.K.K Λ) (hg : Shifted T M.divisor (D.κ-B.a) G) (he : 0 ≤ G) :
    Nonempty (B.Graph T M Λ G) := by
  obtain ⟨⟨d,hd',hd''⟩,Z,R,S,hr,hR,hS,hs,_⟩ := B.fullShift T hb hm hg
  change Divisor B.N.T at Z
  let Δ : Divisor B.N.T := Z-B.R.R.K
  have hΔ : B.R.R.K+Δ = Z := add_sub_cancel _ _
  have hz : (M.divisor+D.B) L = 0 := by simp [Prime.divisor,hm,B.zeroFloor]
  have he' : IsDifferent B.N D.K (M.divisor+D.B) B.R.R.K Δ :=
    ⟨hz,_,B.R.lin,B.R.pair,by rw [hΔ]; exact rationalProper hr⟩
  have hlt := (Bounded.Meeting.dltAdjunctionCritical hp hd _ _ horig hz D.factorial B.N _ _ he').1
  subst S
  have hR' : PullsTo T.r (B.R.R.K+Δ) R := by rwa [hΔ]
  refine ⟨⟨Δ,he',hlt,R,hR',hS,add_nonneg hk.2.1 he,?_⟩⟩
  obtain ⟨H,hH,h₁,h₂⟩ := T.sameFrame
  exact compareGraph T.r T.π T.normalV _ _ _ _ H _ _ hH h₁ h₂ hlt.1.2
    ⟨T.normal,hk.1.2.1,realOfIndex _ d hd' hd''⟩ hR' hS
    (sub_le_self _ (smul_nonneg (Rat.cast_nonneg.mpr D.pos.le) T.effective))

end Base
end BCHM.Comparison.FloorInput
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.FloorInput
open Graphs
variable {k : Type u} [Field k] [IsAlgClosed k] {X W : Variety k} {D : TwoFloors X W}
  {L M : Prime X} {C : Crossing D} {p : ℕ}
namespace Base
variable (B : Base C L) {i j : ℤ} {f : X.F}
  (h : Label C L M B.a i j f)

include h in
theorem compareCritical [CharP k p] (hp : p.Prime) (hd : ThroughChar p X)
    (T : Target B.setup) (hc : FullComparison p T) :
    Nonempty (B.Result p M i j f) := by
  obtain ⟨Λ,hΛ,hk⟩ := hc.1 D.B B.a B.testInput
  obtain ⟨Q,hQ,_⟩ := hc.2.1 B.shift
  obtain ⟨G,hG,he,_⟩ := hc.2.1 (B.other h)
  obtain ⟨I,hi,hs⟩ := B.valid T hc Q Λ hQ hΛ hk
  obtain ⟨g⟩ := B.graphCritical T hp hd h.orig h.ne hΛ hk hG (he (primeEffective _))
  exact ⟨⟨T,Q,Λ,I,G,hi,B.sectionOrder h T hG hQ,he (primeEffective _),hΛ,hG,g,hs⟩⟩

end Base
end BCHM.Comparison.FloorInput
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.FloorInput
variable {k : Type u} [Field k] {X W Y : Variety k} {D : TwoFloors X W}
  {L M : Prime X} {C : Crossing D} {p : ℕ} {i j : ℤ} {f : X.F}
namespace Base
variable (B : Base C L)

theorem branchCritical [IsAlgClosed k] [CharP k p] (hp : p.Prime) (hd : ThroughChar p X)
    (M : Prime X) (h : Dlt D.K (L.divisor+(M.divisor+D.B))) (hm : M ≠ L) :
    Function.Injective B.N.ν := by
  have hz : (M.divisor+D.B) L = 0 := by simp [Prime.divisor,hm,B.zeroFloor]
  have hun := (Bounded.Meeting.normalizeCritical hp D.factorial _ _ h hz B.N).1
  have hi := B.N.closed
  have hin : Function.Injective B.N.n.f ∧
      ∀ x, (B.N.n.f.residueFieldMap x).hom.IsPurelyInseparable :=
    ((tfae_universallyInjective B.N.n.f).out 1 3).mp hun
  exact B.N.i.isClosedEmbedding.injective.comp hin.1

end Base
end BCHM.Comparison.FloorInput
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.FloorInput
open Session4 Resolution
variable {k : Type u} [Field k] [IsAlgClosed k] {X W Y Z : Variety k} {D : TwoFloors X W}
  {L M : Prime X} {C : Crossing D} {p : ℕ} {i j : ℤ} {f : X.F}
namespace Base.Result
variable {B : Base C L} {R : B.Result p M i j f} (U : R.Axis)

theorem Axis.soleCritical [CharP k p] (hp : p.Prime) (hd : ThroughChar p X)
    (ho : Dlt D.K (L.divisor+(M.divisor+D.B))) (hm : M ≠ L)
    (hin : Function.Injective B.N.ν) (hcut : L.locus ∩ M.locus = closure {C.x})
    (Q : Prime B.N.T) (hQ : R.graph.Δ Q = 1) : Q = U.Q := by
  have hz : (M.divisor + D.B) L = 0 := by simp [Prime.divisor,hm,B.zeroFloor]
  have hf := (Bounded.Meeting.dltAdjunctionCritical hp hd _ _ ho hz D.factorial B.N _ _ R.graph.diff).2.2.2
  have hx : Q.val ∈ FloorLocus R.graph.Δ :=
    Set.mem_iUnion₂.mpr ⟨Q,hQ,subset_closure (Set.mem_singleton _)⟩
  rw [hf] at hx
  obtain ⟨P,hP,hy⟩ := Set.mem_iUnion₂.mp hx
  have he : M = P := by
    by_contra hn
    exact (D.floor.2.2.2 P).ne (by simpa [Prime.divisor,hn] using hP)
  have hm' : B.N.ν Q.val ∈ M.locus := he.symm ▸ hy
  have hsp : B.N.ν Q.val ∈ closure {C.x} := by
    rw [← hcut,← B.image]
    exact ⟨⟨_,rfl⟩,hm'⟩
  have hfin : AlgebraicGeometry.IsFinite B.N.ν := B.N.comparison.finite
  have hle : closure {C.x} ⊆ B.N.ν '' U.Q.locus :=
    closure_minimal (Set.singleton_subset_iff.mpr ⟨_,subset_closure rfl,U.cut⟩)
      (B.N.ν.isClosedMap _ isClosed_closure)
  obtain ⟨x,hx,ex⟩ := hle hsp
  have eq : x = Q.val := hin ex
  rw [eq] at hx
  exact (samePrime (specializes_iff_mem_closure.mpr hx)).symm

theorem Axis.pltCritical [CharP k p] (hp : p.Prime) (hd : ThroughChar p X) (hc : Retained C)
    (ho : Dlt D.K (L.divisor+(M.divisor+D.B))) (hm : M ≠ L)
    (hin : Function.Injective B.N.ν) (hcut : L.locus ∩ M.locus = closure {C.x}) :
    Plt R.T.K.K (R.Λ+U.P.divisor) := by
  have hu := U.soleCritical hp hd ho hm hin hcut
  have hplt := Floors.single R.graph.dlt U.Q (fun P hn =>
    lt_of_le_of_ne (R.graph.dlt.1.2.bound P) (fun h => hn (hu _ h)))
  obtain ⟨H,hH,hr,hs⟩ := R.T.sameFrame
  rw [← U.divisor hc hin hcut]
  refine pltOnGraph R.T.r R.T.π B.g R.T.τ B.normal R.T.comm R.T.normalV _ _ _ _ H _ _
    hH hr hs hplt R.graph.lc R.graph.source R.graph.target
    (sub_le_self _ (smul_nonneg (Rat.cast_nonneg.mpr D.pos.le) R.T.effective))
    (fun P hP => ?_)
  rw [hu P hP]
  apply B.overCut _ hc
  change (B.g.f ≫ B.v) U.Q.val = _
  rw [← B.comm,Scheme.Hom.comp_apply,U.cut]

end Base.Result
end BCHM.Comparison.FloorInput
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison
variable {k : Type u} [Field k] {X W : Variety k} {D : TwoFloors X W}
  {C : Crossing D} {L : Prime X}
open FloorInput

theorem compareLabelCritical [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hd : ThroughChar p X) (hn : 3 ≤ topologicalKrullDim X.S)
    {M : Prime X} {i j : ℤ} {f : X.F} (B : Base C L)
    (h : Label C L M B.a i j f) : Nonempty (B.Result p M i j f) := by
  have he := B.R.K.dim
  rw [he] at hn
  have hh : 3 ≤ B.n+1 := by exact_mod_cast hn
  obtain ⟨T,hT⟩ := simultaneousComparisonCritical hp B.setup (by omega) hd
  exact B.compareCritical h hp hd T hT

theorem onBothCritical [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hd : ThroughChar p X) (hn : 3 ≤ topologicalKrullDim X.S) (C : Crossing D) :
    (∃ B : Base C D.S, Nonempty (B.Result p D.A 0 1 C.u)) ∧
    (∃ B : Base C D.A, Nonempty (B.Result p D.S 1 0 C.t)) := by
  obtain ⟨δ,h₁,h₂,h₃,h₄,h₅,h₆⟩ := lowerOtherFloor D
  obtain ⟨⟨I,hI⟩,⟨J,hJ⟩⟩ := inputs C δ h₁ h₂ h₃ h₄ h₅ h₆
  obtain ⟨B,hB⟩ := prepareCritical hp hd I
  obtain ⟨A,hA⟩ := prepareCritical hp hd J
  refine ⟨⟨B,compareLabelCritical hp hd hn B ⟨rfl,?_,D.distinct.symm,?_,?_⟩⟩,
    ⟨A,compareLabelCritical hp hd hn A ⟨add_comm _ _,?_,D.distinct,?_,?_⟩⟩⟩
  · rw [← add_assoc]; exact D.dlt
  · rw [hB,hI]; push_cast; ring
  · simpa [Weight] using C.divu
  · rw [← add_assoc,add_comm D.A.divisor]; exact D.dlt
  · rw [hA,hJ]; push_cast; ring
  · simpa [Weight] using C.divt

theorem lostCrossingCritical [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hd : ThroughChar p X) (hn : 3 ≤ topologicalKrullDim X.S)
    (C : Crossing D) (hl : ¬ Retained C) :
    ∃ (R : Side C D.S) (U : Side C D.A), CutDivisors R U 0 0 := by
  obtain ⟨⟨B,⟨R⟩⟩,⟨A,⟨U⟩⟩⟩ := onBothCritical hp hd hn C
  refine ⟨B.side R.T R.Q R.Λ R.I,A.side U.T U.Q U.Λ U.I,?_⟩
  have h : CutDivisors (B.side R.T R.Q R.Λ R.I) (A.side U.T U.Q U.Λ U.I) R.G U.G :=
    ⟨R.valid,U.valid,R.sectionEq,U.sectionEq,R.graph.lc,U.graph.lc,R.effective,U.effective⟩
  rwa [R.lost hl C.cut,U.lost hl (by rw [Set.inter_comm,C.cut])] at h

theorem markFloorCritical [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hd : ThroughChar p X) (hc : Retained C) {M : Prime X} {i j : ℤ} {f : X.F}
    (B : Base C L) (R : B.Result p M i j f) (ho : Dlt D.K (L.divisor+(M.divisor+D.B)))
    (hm : M ≠ L) (hcut : L.locus ∩ M.locus = closure {C.x}) :
    ∃ E : Prime R.T.T, R.G = E.divisor ∧ FloorOnSide (B.side R.T R.Q R.Λ R.I) E := by
  obtain ⟨U⟩ := R.axis hc hcut
  have hin := B.branchCritical hp hd M ho hm
  have he := U.divisor hc hin hcut
  have hplt := U.pltCritical hp hd hc ho hm hin hcut
  refine ⟨U.P,he,hplt,(U.zero hc).1,(U.zero hc).2,U.over,?_⟩
  intro y hy hcy
  apply R.split
  have := D.affine
  have hdim : InRange p R.T.T := by
    obtain ⟨d,hdim⟩ := Session4.dimensionNatural X
    apply hd.lower hdim
    rw [Session4.dimensionOfModification R.T.τ]
    change topologicalKrullDim B.U.S < topologicalKrullDim X.S
    rw [← Session4.dimensionOfModification B.g,Retention.normalizedDimension B.N]
    obtain ⟨m,hm⟩ := Session4.dimensionNatural B.N.T
    rw [hm]
    exact_mod_cast Nat.lt_succ_self m
  rw [add_comm R.Λ] at hplt
  have hq := (B.fullShift R.T R.compared hm R.shifted).1
  rw [he,add_comm R.Λ] at hq
  exact splitAt hp hdim (B.ample R.T) R.T.K hplt R.valid.2.2.2.2.1 hq y hcy hy

theorem pltTargetsCritical [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hd : ThroughChar p X) (hn : 3 ≤ topologicalKrullDim X.S)
    (C : Crossing D) (ht : Retained C) :
    ∃ (R : Side C D.S) (U : Side C D.A) (E : Prime R.T) (F : Prime U.T),
      CutDivisors R U E.divisor F.divisor ∧ FloorOnSide R E ∧ FloorOnSide U F := by
  obtain ⟨⟨B,⟨R⟩⟩,⟨A,⟨U⟩⟩⟩ := onBothCritical hp hd hn C
  obtain ⟨E,hE,he⟩ := markFloorCritical hp hd ht B R (by rw [← add_assoc];exact D.dlt)
    D.distinct.symm C.cut
  obtain ⟨F,hF,hf⟩ := markFloorCritical hp hd ht A U
    (by rw [← add_assoc,add_comm D.A.divisor];exact D.dlt) D.distinct
    (by rw [Set.inter_comm,C.cut])
  refine ⟨B.side R.T R.Q R.Λ R.I,A.side U.T U.Q U.Λ U.I,E,F,?_,he,hf⟩
  have h : CutDivisors (B.side R.T R.Q R.Λ R.I) (A.side U.T U.Q U.Λ U.I) R.G U.G :=
    ⟨R.valid,U.valid,R.sectionEq,U.sectionEq,R.graph.lc,U.graph.lc,R.effective,U.effective⟩
  rwa [hE,hF] at h

theorem twoFloorComparisonCritical [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (range : ThroughChar p X) (hd : 3 ≤ topologicalKrullDim X.S) (C : Crossing D) :
    (0 ≤ D.ρ → Retained C) ∧
    (Retained C → ∃ G : Cut C, G.Valid) ∧
    (¬ Retained C → ∃ (R : Side C D.S) (U : Side C D.A),
      R.Valid ∧ U.Valid ∧ OtherDivisor R 0 1 C.u 0 ∧ OtherDivisor U 1 0 C.t 0) := by
  refine ⟨retainedCrossingCritical hp range hd C, fun h => ?_, fun h => ?_⟩
  · obtain ⟨R, U, E, F, hcut, he, hf⟩ := pltTargetsCritical hp range hd C h
    obtain ⟨G, _, _, hg⟩ := identifyCuts h R U E F hcut he hf
    exact ⟨G, hg⟩
  · obtain ⟨R, U, hr, hu, hf, hg, _⟩ := lostCrossingCritical hp range hd C h
    exact ⟨R, U, hr, hu, hf, hg⟩

end BCHM.Comparison
end

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.PencilReturn
variable {k : Type u} [Field k] {X Y : Variety k} {P : Prime X}

theorem liftInTwoCritical [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime) (hd : ThroughChar p X)
    (ν : Normalization P Y) {K G : Divisor X} (h : Dlt K G) (he : G P = 1) :
    Adjunction.LiftInTwo ν := by
  obtain ⟨S,i,n,hi,hk,hr,hf,hν⟩ := markPrime ν
  let N : PrimeNormalization P := ⟨S,Y,i,hi,hk,hr,n,hf,ν.normal⟩
  have h' : Dlt K (P.divisor+(G-P.divisor)) := by simpa using h
  have hl := Bounded.Meeting.liftCritical hp K (G-P.divisor) h' (by simp [Prime.divisor,he]) N
  rw [normalizationEq N.comparison ν hν] at hl
  exact hl

end BCHM.Comparison.PencilReturn
end
end
