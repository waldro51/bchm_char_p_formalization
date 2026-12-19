module

public import BCHM.Session5.MovPartDegree
import BCHM.Session5.NullResolutionField
import BCHM.Session2.DilutionRegular
import Mathlib.Tactic.Linarith

/-! Transferring a degree bound from a common refinement to every
multisection over a curve on the quotient. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.NV.FreeLimit.Series
open Session1 MovingJet
variable {k : Type u} [Field k] [IsAlgClosed k] {X W U Z V : Variety k}
variable {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S} {P : LimitProblem π ζ}
  {S : MovingSequence P} {Q : MapGraph π} {D : FreeLimit S Q}
  (J : D.Series)

lemma partCover {j : ℕ} (M : J.Model j) (A : Curve D.W) (C : Curve D.V)
    (u : A.T.S ⟶ C.T.S) (hs : Function.Surjective u)
    (hu : u ≫ C.f = A.f ≫ D.g)
    (d : ℕ) (e : C.T.F →+* A.T.F)
    (he : A.T.S.fromSpecStalk (genericPoint A.T.S) ≫ u =
      Spec.map (CommRingCat.ofHom e) ≫ C.T.S.fromSpecStalk (genericPoint C.T.S))
    (hd : letI := e.toAlgebra; Module.finrank C.T.F A.T.F = d)
    (f : A.T.S ⟶ (J.part j).Y.S) (hf : f ≫ (J.part j).a.f = A.f ≫ D.g)
    {z : ℝ} (hz : GraphDegree (polar M) C z) :
    mapDeg A f (J.part j).Q = d * z - J.t j * (d * degree C J.H) := by
  have hw := normalOfRegular D.regW
  have hv := normalOfRegular D.regV
  have hk : u ≫ C.T.toSpec = A.T.toSpec := by
    rw [← C.overK,← Category.assoc,hu,Category.assoc,D.contraction.1.2,A.overK]
  let l : C.T.S ⟶ (J.part j).Y.S := hz.choose
  have hl : Lifts (polar M).toMapGraph C l := hz.choose_spec.1
  have hne : ∃ x y, (u ≫ C.f) x ≠ (u ≫ C.f) y := by
    obtain ⟨x,y,hne⟩ := C.nonconstant
    obtain ⟨x,rfl⟩ := hs x
    obtain ⟨y,rfl⟩ := hs y
    exact ⟨x,y,hne⟩
  let C' : Curve D.V := ⟨A.T,A.normal,A.dim,A.proper,u ≫ C.f,
    by rw [Category.assoc,C.overK,hk],hne⟩
  have hl' : Lifts (polar M).toMapGraph C' (u ≫ l) := by
    obtain ⟨he,O,ho,hi⟩ := hl
    refine ⟨(Category.assoc _ _ _).trans (congrArg (fun m => u ≫ m) he),O,?_,hi⟩
    obtain ⟨x,hx⟩ := hs (genericPoint C.T.S)
    exact ((genericPoint_specializes x).map (u ≫ C.f).continuous).mem_open O.isOpen
      (show C.f (u x) ∈ O from hx.symm ▸ ho)
  have hfl : f = u ≫ l := Lifts.unique ⟨hf.trans hu.symm,hl'.2⟩ hl'
  have hlk : l ≫ (J.part j).Y.toSpec = C.T.toSpec := by
    rw [← (J.part j).a.projective.2,← Category.assoc,show l ≫ (J.part j).a.f = C.f from hl.1,C.overK]
  have hfk : f ≫ (J.part j).Y.toSpec = A.T.toSpec := by rw [hfl,Category.assoc,hlk,hk]
  have hH := Dilution.realCartierOnRegular hv D.regV J.H
  have hM := pulledReal (J.part j).a hv (J.part j).normal hH M.pull
  have h₁ : mapDeg A f M.H = d * degree C J.H := by
    rw [mapDegPull hw (J.part j).normal hv A hfk hH M.pull,hf,← hu]
    exact mapDegCover hw hv hv A C C.overK hk hs d e he hd hH
  have h₂ : mapDeg A f ((J.part j).Q + J.t j • M.H) = d * z := by
    rw [hfl,mapDegCover hw hv (J.part j).normal A C hlk hk hs d e he hd (J.partReal M),
      J.partDegree M C l hl.1 hz]
  rw [mapDegLinear hw (J.part j).normal A hfk (realParts hv (J.part j)).1 hM,h₁] at h₂
  exact eq_sub_of_add_eq h₂

lemma degreeBound (j : ℕ) (M : J.Model j) :
    VeryGeneral D.W fun x => ∀ A : Curve D.W, Meets A x → A.Vertical (D.a.f ≫ π) →
    ∀ (hn : ∃ p q, (A.f ≫ D.a.f) p ≠ (A.f ≫ D.a.f) q)
      (C : Curve D.V) (u : A.T.S ⟶ C.T.S), Function.Surjective u → u ≫ C.f = A.f ≫ D.g →
    ∀ (d : ℕ) (e : C.T.F →+* A.T.F),
      A.T.S.fromSpecStalk (genericPoint A.T.S) ≫ u =
        Spec.map (CommRingCat.ofHom e) ≫ C.T.S.fromSpecStalk (genericPoint C.T.S) →
      (letI := e.toAlgebra; Module.finrank C.T.F A.T.F = d) →
      ∀ y z : ℝ, GraphDegree (S.total (J.index j)) (postCurve D.a A hn) y →
        GraphDegree (polar M) C z →
        y ≤ d * z - J.t j * (d * degree C J.H) + J.t j * degree A J.A := by
  have hw := normalOfRegular D.regW
  obtain ⟨Y,a,g,O,hy,hg,he,ho,hO⟩ := compareOpen D.contraction hw
    (Dilution.realCartierOnRegular hw D.regW)
    (z := absoluteMap D.V) (fun _ _ => Subsingleton.elim (α := PrimeSpectrum k) _ _)
    (D.system (J.index j)) (J.part j) (J.cmp j)
  change Modification Y (D.trace (J.index j)).Y at a
  let b := chainMod a (D.trace (J.index j)).a
  refine (veryGeneralLift b O ho).imp ?_
  intro x hx A hA hv hn C u hs hu d e hem hd y z h₁ h₂
  obtain ⟨f,hf,hη⟩ := hx A hA
  have h := hO (liftedCurve f hf) hη
  change mapDeg A (f ≫ a.f) (D.trace (J.index j)).P ≤
    mapDeg A (f ≫ g) (J.part j).Q + J.t j * mapDeg A (f ≫ b.f) J.A at h
  have hfa : (f ≫ a.f) ≫ (D.trace (J.index j)).a.f = A.f :=
    (Category.assoc _ _ _).trans hf
  have hfg : (f ≫ g) ≫ (J.part j).a.f = A.f ≫ D.g := by
    change g ≫ (J.part j).a.f = a.f ≫ (D.trace (J.index j)).a.f ≫ D.g at he
    rw [Category.assoc,he,← Category.assoc a.f,← Category.assoc f]
    exact congrArg (fun m => m ≫ D.g) hf
  rw [hf,D.correctedDegree _ A hv hn _ hfa h₁,
    J.partCover M A C u hs hu d e hem hd _ hfg h₂] at h
  exact h

end BCHM.NV.FreeLimit.Series
end
