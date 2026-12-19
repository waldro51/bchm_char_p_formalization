module

public import BCHM.Effective
public import BCHM.BasePointFree
public import BCHM.Session4.DirGeography
import BCHM.Session4.PrimeStep
public import BCHM.InductionSteps
public import BCHM.Types.Induction
public import BCHM.Session5.DimCurve
import Mathlib.Tactic.Linarith
import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceZero
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.ResidueField
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Zero
import StacksFrontier.AlgebraicGeometry.Variety.Geometric.BirationalIsomorphismLocusDVR

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM
variable {k : Type u} [Field k] {X Y W U : Variety k}

open Filter

-- @proof close:range | 92 | routine
/-- The characteristic bound in the target is equivalent to the two strict
inequalities used by the intermediate geometric statements. -/
theorem rangeIff (p : ℕ) (X : Variety k) :
    max 5 (topologicalKrullDim X.S) < p ↔ InRange p X := by
  rw [max_lt_iff, InRange]
  exact and_congr (by exact_mod_cast (Nat.cast_lt (α := WithBot ℕ∞) (m := 5) (n := p))) Iff.rfl

private theorem finiteTypeVariety (X : Variety k) :
    LocallyOfFiniteType X.toSpec ∧ QuasiCompact X.toSpec := by
  obtain ⟨n, i, hi, hqc, heq⟩ := X.quasiProjective
  have := isProper_projectiveSpaceOver n (Spec (.of k))
  rw [← heq]
  exact ⟨inferInstance, inferInstance⟩

-- @proof close:dimension | 97 | standard
/-- Every quasi-projective variety has a finite nonnegative integral dimension. -/
theorem dimensionNat (X : Variety k) : ∃ n : ℕ, topologicalKrullDim X.S = n := by
  let := (finiteTypeVariety X).1
  let x := genericPoint X.S
  let : Algebra k (X.S.residueField x) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop ≫ X.S.Γevaluation x).hom.toAlgebra
  have : FinTrdeg k (X.S.residueField x) := residueField_finTrdeg k X.toSpec x
  have hfin := trdeg_lt_aleph0 k (X.S.residueField x)
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hfin
  refine ⟨n, ?_⟩
  rw [topologicalKrullDim_eq_trdeg_residueField k X.S X.toSpec x (genericPoint_spec X.S)]
  simp only [hn, map_natCast, WithBot.coe_natCast]

-- @proof close:zero | 12174 | hard
/-- A projective map from a zero-dimensional variety is finite. -/
theorem finiteFromPoint (π : X.S ⟶ U.S) (h : ProjectiveOver π)
    (hd : topologicalKrullDim X.S = 0) : AlgebraicGeometry.IsFinite π := by
  have := (finiteTypeVariety X).1
  have := (finiteTypeVariety X).2
  have : AlgebraicGeometry.IsFinite (π ≫ U.toSpec) := by
    rw [h.2]
    exact isFinite_of_finiteType_of_dimension_zero k X.toSpec hd
  have := U.quasiProjective.isSeparated
  exact AlgebraicGeometry.IsFinite.of_comp π U.toSpec

private theorem stalkIsoOfSpecEq {T : Scheme.{u}} {x y : T} (he : x = y)
    {R : CommRingCat.{u}} (f : T.presheaf.stalk x ⟶ R) (g : T.presheaf.stalk y ⟶ R)
    (hg : IsIso g) (heq : Spec.map f ≫ T.fromSpecStalk x = Spec.map g ≫ T.fromSpecStalk y) :
    IsIso f := by
  subst y
  rw [cancel_mono, Spec.map_inj] at heq
  exact heq.symm ▸ hg

private theorem isBirationalModification (a : Modification Y X) : IsBirational a.f := by
  let e : X.S.presheaf.stalk (genericPoint X.S) ≅ Y.S.presheaf.stalk (genericPoint Y.S) :=
    a.pull.toCommRingCatIso
  have he : Y.S.fromSpecStalk (genericPoint Y.S) ≫ a.f =
      Spec.map e.hom ≫ X.S.fromSpecStalk (genericPoint X.S) := a.generic
  have hη : a.f (genericPoint Y.S) = genericPoint X.S := by
    have h := congrArg (fun f : Spec (Y.S.presheaf.stalk (genericPoint Y.S)) ⟶ X.S => f
      (IsLocalRing.closedPoint (Y.S.presheaf.stalk (genericPoint Y.S)))) he
    change (Y.S.fromSpecStalk (genericPoint Y.S) ≫ a.f) _ =
      (Spec.map e.hom ≫ X.S.fromSpecStalk (genericPoint X.S)) _ at h
    erw [Scheme.Hom.comp_apply, Scheme.fromSpecStalk_closedPoint, Scheme.Hom.comp_apply,
      Spec_closedPoint, Scheme.fromSpecStalk_closedPoint] at h
    exact h
  apply isBirational_of_bijOn_of_isIso_stalkMap
  · rwa [genericPoints_eq_singleton, genericPoints_eq_singleton, Set.bijOn_singleton]
  · intro y hy
    obtain rfl : y = genericPoint Y.S := by simpa [genericPoints_eq_singleton] using hy
    exact stalkIsoOfSpecEq hη (a.f.stalkMap _) e.hom inferInstance
      ((Scheme.SpecMap_stalkMap_fromSpecStalk a.f).trans he)

-- @proof close:curves | 12176 | hard
/-- A projective birational map between normal curves is an isomorphism. -/
theorem curveIsomorphism (a : Modification Y X) (hx : IsNormal X.S)
    (hy : IsNormal Y.S) (hd : topologicalKrullDim X.S = 1) : IsIso a.f := by
  have := (finiteTypeVariety X).2
  have := QuasiCompact.compactSpace_of_compactSpace X.toSpec
  have : AlgebraicGeometry.IsNoetherian X.S := {}
  have := isProper_of_isProjectiveMorphism a.f a.projective.1
  have hb := isBirationalModification a
  rw [topologicalKrullDim_eq_iSup_krullDimOfRing_stalk] at hd
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := .isomorphisms _) fun x => ?_
  have := hx.stalk_normal x
  exact exists_isIso_restrict_of_finite_fiber_of_normal a.f hb x
    (finite_preimage_singleton_of_isBirational_of_ringKrullDim_stalk_le_one a.f hb x
      ((le_iSup (fun y : X.S => ringKrullDim (X.S.presheaf.stalk y)) x).trans hd.le))

open Dimension.CurveTheory

-- @proof close:curveLength | 12179 | hard
/-- A normal projective curve with a negative klt adjoint is rational,
and the negative of its adjoint has degree at most two. -/
theorem curveLength [IsAlgClosed k] (hd : topologicalKrullDim X.S = 1)
    (hproj : IsHProjective X.toSpec) (K B : Divisor X) (h : KltPair K B)
    (hn : (K+B).sum (fun _ r => r) < 0) :
    -(K+B).sum (fun _ r => r) ≤ 2 ∧ ∃ C : Curve X, IsIso C.f ∧ C.Rational := by
  change total (K+B) < 0 at hn
  rw [totalAdd] at hn
  have hB := totalNonneg h.2.1
  obtain ⟨hK, hrat, _⟩ := negativeCanonical hproj hd h.1.1 K h.1.2.1 (by linarith)
  refine ⟨?_, asCurve hproj hd h.1.1, show IsIso (𝟙 X.S) from inferInstance, hrat⟩
  change -total (K+B) ≤ 2
  rw [totalAdd]
  linarith

-- @proof close:curveFree | 12180 | hard
/-- On a normal projective curve a degree-zero rational Cartier divisor with
ample adjoint difference is rationally linearly trivial. -/
theorem curveFree [IsAlgClosed k] (hd : topologicalKrullDim X.S = 1)
    (hproj : IsHProjective X.toSpec) (K B L : Divisor X) (h : KltPair K B)
    (hl : QCartier L) (hz : L.sum (fun _ r => r) = 0) (ha : AbsAmple (L-(K+B))) :
    ∃ m : ℕ, 0 < m ∧ LinEq (m • L) 0 := by
  obtain ⟨m, hm, hc⟩ := hl
  refine ⟨m, hm, ?_⟩
  rw [LinEq, sub_zero]
  by_cases hP : Nonempty (Prime X)
  · obtain ⟨P⟩ := hP
    have hpos := amplePositive hproj hd h.1.1 P _ ha
    rw [totalSub, totalAdd] at hpos
    change total L = 0 at hz
    have hB := totalNonneg h.2.1
    have hn : total K < 0 := by linarith
    exact (negativeCanonical hproj hd h.1.1 K h.1.2.1 hn).2.2 _ hc
      (by rw [totalNat, hz, mul_zero])
  · exact ⟨1, one_ne_zero, fun P => (hP ⟨P⟩).elim⟩

private theorem lcBoundary {K B : Divisor X} (h : LC K B) : IsBoundary B := by
  refine ⟨h.1, fun P => ?_⟩
  obtain ⟨d, ⟨L, _, hpush, hcoeff⟩, hd⟩ := h.2.2 X h.2.1.1 (Modification.identity X) P
  have he := identityCoeff (K+B) P hcoeff
  rw [Finsupp.add_apply, hpush P P rfl] at he
  linarith

-- All conclusions at the current dimension use only the inputs and the
-- component theorems. Neither the successor nor the initial case needs a
-- recursive call here.
private theorem programOfInputs [IsAlgClosed k] {p n : ℕ} [CharP k p]
    [s : InductionBound.{u} p] (hp : p.Prime) (hle : n ≤ s.maxDim) (h : Inputs k n) : Program k n where
  toInputs := h
  models := by
    intro X U π hπ hd K B hk hb
    refine twoBigCases hp (InScope.of_dim (p := p) hd hle).inRange n hd hπ K B hk hb
      h.factorialize (fun _ => h.nonvanish) h.effective h.length ?_
    split
    · intro Y V ρ hρ hy hf L G D hlg hg hq hn _ ha
      exact h.freedom ρ hρ hy hf L G D hlg hg hq hn (by simp) ha
    · exact h.freedom
  rays := by
    intro X U π hπ hd K B hk α he hn
    have hX := InScope.of_dim (p := p) hd hle
    obtain ⟨L, hq, hs, ha⟩ := rationalSupport hp hX hπ K B hk α he hn
    exact ⟨(realLength hp hX hπ hd K B hk α he hn).1, L, hs, hq, ha⟩
  contract := by
    intro X U π hπ hd
    exact contractAndDescend hp (InScope.of_dim (p := p) hd hle) hπ
  extract := by
    intro X hd K B hk F hF
    obtain ⟨Y, a, L, G, hf, hlg, hK, _, hpull, hE⟩ :=
      extractPlaces hp (InScope.of_dim (p := p) hd hle) K B hk F hF
    exact ⟨Y, a, L, G, hf, hlg, hK, hpull, hE⟩
  modify := by
    intro X hd K B hk hb hq
    obtain ⟨Y, a, L, G, F, hf, hlg, hK, _, he, hpull, _, _, hz⟩ :=
      dltModificationInScope hp (InScope.of_dim (p := p) hd hle) K B hk.2.1 (lcBoundary hk) hb hq (.inr hk)
    rw [hz hk, add_zero] at hpull
    exact ⟨Y, a, L, G, hf, hlg, hK, hpull, he⟩
  flips := by
    intro X Y hd hf a hc hs hrank
    exact generalFlip hp (InScope.of_dim (p := p) hd hle) a hc hs hrank hf
  bpf := by
    intro X U π hπ hd
    exact BPF.relativeBasePointFree hp (InScope.of_dim (p := p) hd hle) π hπ
  connected := by
    intro X U π hπ hd K B hk hb hf ha
    exact BPF.connectedFloor hp (InScope.of_dim (p := p) hd hle) hπ hk hb hf ha
  birConnected := by
    intro X W hd hf K B hk he a hres
    exact BPF.birationalConnectedness hp (InScope.of_dim (p := p) hd hle) hf hk B he a hres
  directed := by
    intro U r hd
    exact restartTermination hp r (InScope.of_dim (p := p) hd hle)
  scaling := by
    intro U r hd
    exact ampleTermination hp r (InScope.of_dim (p := p) hd hle)

private theorem programOfLower {p n : ℕ} (hp : p.Prime) (hr : max 5 n < p)
    (ih : 0 < n → Through.{u} p (n-1))
    (k : Type u) [Field k] [IsAlgClosed k] [CharP k p] : Program k n := by
  letI := Dimension.boundOfLower hp hr ih
  exact programOfInputs (n := n) hp le_rfl
    ⟨Dimension.factorializationsInRange (k := k) (n := n) hp le_rfl,
     Dimension.nonvanishInRange (k := k) (n := n) hp le_rfl,
     Dimension.strictModelsInRange (k := k) (n := n) hp le_rfl,
     Dimension.lengthsInRange (k := k) (n := n) hp le_rfl,
     Dimension.freedomInRange (k := k) (n := n) hp le_rfl⟩

-- @proof close:start | 12174 | research
/-- The dimension induction starts in dimensions zero and one over every
algebraically closed field of the specified characteristic. -/
theorem startInduction (p : ℕ) (hp : p.Prime) (h5 : 5 < p) : Through.{u} p 1 := by
  have zero : Through.{u} p 0 := by
    intro k _ _ _ d hd
    exact programOfLower (n := d) hp (by omega) (fun h => False.elim (by omega)) k
  intro k _ _ _ d hd
  refine programOfLower (n := d) hp (by omega) ?_ k
  intro _
  rw [Nat.sub_eq_zero_of_le hd]
  exact zero

-- @proof close:inputs | 12190 | frontier
/-- The full lower-dimensional program supplies small factorializations,
numerical nonvanishing, strict effective models, length and freeness in
dimension n by the steps of Sections 4 through 22. -/
theorem nextInputs (p n : ℕ) (hp : p.Prime) (hr : max 5 n < p) (hn : 2 ≤ n)
    (ih : Through.{u} p (n-1)) (k : Type u) [Field k] [IsAlgClosed k] [CharP k p] :
    Inputs k n := by
  have ready : ∀ (L : Type u) [Field L] [IsAlgClosed L] [CharP L p],
      SmallFactorializations L n ∧ LengthIn L n ∧ EffectiveModelsIn L n ∧
        FreedomIn L n false := by
    intro L _ _ _
    have hf : SmallFactorializations L n := Dimension.factorializations (k := L) hp hn hr ih
    have hl : LengthIn L n := Dimension.lengths hp hn hr ih hf
    have he : EffectiveModelsIn L n := Dimension.strictModels hp hn hr ih hf hl
    exact ⟨hf, hl, he, Dimension.freedom hp hn hr ih hf hl he⟩
  obtain ⟨hf, hl, he, hfree⟩ := ready k
  exact ⟨hf, Dimension.nonvanish hp hn hr ih ready, he, hl, hfree⟩

-- @proof close:step | 12214 | research
/-- After establishing the current inputs, the two big cases and termination
with ample scaling complete all assertions needed in the next dimension. -/
theorem closeDimension (p n : ℕ) (hp : p.Prime) (hr : max 5 n < p) (hn : 2 ≤ n)
    (ih : Through.{u} p (n-1))
    (h : ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p], Inputs k n) :
    Through.{u} p n := by
  intro k _ _ _ d hd
  rcases hd.eq_or_lt with rfl | hlt
  · letI := Dimension.boundOfLower hp hr (fun _ => ih)
    exact programOfInputs hp le_rfl (h k)
  · exact ih k d (by omega)

-- @proof close:induction | 12173 | standard
/-- The program holds simultaneously through every dimension below p when
p is prime and exceeds five. -/
theorem byDimension (p n : ℕ) (hp : p.Prime) (hr : max 5 n < p) : Through.{u} p n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : 2 ≤ n
    · have prior := ih (n-1) (by omega) (by omega)
      exact closeDimension p n hp hr hn prior (nextInputs p n hp hr hn prior)
    · intro k _ _ _ d hd
      exact startInduction p hp (by omega) k d (by omega)

/-- After induction, the intermediate theorems can be applied in every
dimension allowed by the characteristic. -/
@[instance_reducible] def fullInductionBound {p : ℕ} (hp : p.Prime) (h5 : 5 < p) : InductionBound.{u} p :=
  Dimension.boundOfLower (n := p-1) hp (by omega)
    (fun _ => byDimension p (p-1-1) hp (by omega))

theorem fullScope {p : ℕ} (hp : p.Prime) (hr : InRange p X) :
    @InScope k _ p (fullInductionBound.{u} hp hr.1) X :=
  InScope.of_inRange (s := fullInductionBound.{u} hp hr.1) hr rfl

-- @proof close:project | 111 | routine
/-- Forget semiampleness on the strict model and retain all three conclusions
of the target, including the full rounded relative algebra. -/
theorem forgetGood {π : X.S ⟶ U.S} (K B : Divisor X) (h : BigConclusions π K B) :
    (∃ φ : BirationalContraction π, LogTerminalModel φ K B) ∧
    (Big π (K+B) → ∃ ψ : BirationalContraction π, LogCanonicalModel ψ (K+B)) ∧
    (QCartier (K+B) → FinitelyGeneratedOver π (K+B)) := by
  obtain ⟨⟨φ, hm, _⟩, hrest⟩ := h
  exact ⟨⟨φ, hm⟩, hrest⟩

end BCHM
end
end
