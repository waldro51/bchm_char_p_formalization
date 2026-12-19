module

public import BCHM.Session4.ConeFinite
public import BCHM.Session4.ConePull
public import BCHM.Session4.NormalDescent
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.AffineSpace

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.BPF.Line
variable {X Y N : Scheme.{u}} (L : Line X)

/-- On a compact scheme the basic opens of local coefficients give a finite
generating family, with the same power throughout. -/
theorem finiteGenerators [CompactSpace X] {m : ℕ} (h : Generates L (𝟙 X) m ⊤) :
    ∃ (ι : Type u) (_ : Finite ι) (s : ι → PatchSection L (𝟙 X) m),
      ∀ x, ∃ j, (s j).NonzeroAt x := by
  choose s hs using fun x : X => PatchSection.ofGenerator
    (P := L) (f := 𝟙 X) (n := m) (x := x) (h x trivial)
  unfold PatchSection.NonzeroAt at hs
  choose j hj hu using hs
  let V (x : X) := X.basicOpen ((s x).coeff (j x))
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover (fun x => (V x : Set X))
    (fun x => (V x).isOpen) (fun x _ => Set.mem_iUnion.mpr
      ⟨x,(X.mem_basicOpen ((s x).coeff (j x)) x ⟨trivial,hj x⟩).mpr (hu _)⟩)
  refine ⟨I,inferInstance,fun x => s x,fun y => ?_⟩
  obtain ⟨x,hx,hyx⟩ := Set.mem_iUnion₂.mp (hI (Set.mem_univ y))
  have hv := X.basicOpen_le ((s x).coeff (j x)) hyx
  exact ⟨⟨x,hx⟩,j x,hv.2,(X.mem_basicOpen _ _ hv).mp hyx⟩

theorem generatorsUpstairs (π : X ⟶ Y) [IsAffine Y] [IsProper π]
    (g : N ⟶ X) [AlgebraicGeometry.IsFinite g] (h : SemiPull π L g) :
    ∃ (ι : Type u) (_ : Finite ι) (m : ℕ), 0 < m ∧
      ∃ s : ι → PatchSection (L.pull g) (𝟙 N) m, ∀ x, ∃ j, (s j).NonzeroAt x := by
  have : CompactSpace N := (quasiCompact_iff_compactSpace (g ≫ π)).mp inferInstance
  obtain ⟨m,hm,hg⟩ := h
  have hs : Generates (L.pull g) (𝟙 N) m ⊤ := by
    rw [generatesPull,Category.id_comp]
    exact hg ⟨⊤,isAffineOpen_top _⟩
  obtain ⟨ι,hι,s,hs⟩ := finiteGenerators _ hs
  exact ⟨ι,hι,m,hm,s,hs⟩

/-- A geometric point factors through its residue field. Pull the fibre
sections to that point and use compactness of the base change. -/
theorem generatorsAt (π : X ⟶ Y) [IsProper π] (h : ∀ y, Fibrewise π L y)
    {K : Type u} [Field K] (a : Spec (.of K) ⟶ Y) :
    ∃ (ι : Type u) (_ : Finite ι) (m : ℕ), 0 < m ∧
      ∃ s : ι → PatchSection (L.pull (pullback.fst π a)) (𝟙 _) m,
        ∀ x, ∃ j, (s j).NonzeroAt x := by
  have : CompactSpace (pullback π a : Scheme.{u}) :=
    (quasiCompact_iff_compactSpace (pullback.snd π a)).mp inferInstance
  let y := a (closedPoint K)
  let i := Spec.map (Scheme.descResidueField (Scheme.stalkClosedPointTo a))
  have he : i ≫ Y.fromSpecResidueField y = a :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K Y a
  let j : pullback π a ⟶ π.fiber y := pullback.lift (pullback.fst π a)
    (pullback.snd π a ≫ i) (by rw [Category.assoc,he,pullback.condition])
  have hj : j ≫ π.fiberι y = pullback.fst π a := pullback.lift_fst _ _ _
  obtain ⟨m,hm,hg⟩ := h y
  have hs : Generates (L.pull (pullback.fst π a)) (𝟙 _) m ⊤ := by
    rw [generatesPull,Category.id_comp,← hj]
    exact hg.pullOpen j
  obtain ⟨ι,hι,s,hs⟩ := finiteGenerators _ hs
  exact ⟨ι,hι,m,hm,s,hs⟩

theorem ofPointwise (π : X ⟶ Y) [IsProper π] [IsAffine Y]
    (h : ∀ x : X, ∃ m : ℕ, 0 < m ∧ ∃ s : PatchSection L (𝟙 X) m, s.NonzeroAt x) :
    SemiPull π L (𝟙 X) := by
  have : CompactSpace X := (quasiCompact_iff_compactSpace π).mp inferInstance
  obtain ⟨m,hm,hg⟩ := uniformGenerators L ⊤ isCompact_univ (fun x _ => by
    obtain ⟨n,hn,s,hs⟩ := h x
    exact ⟨n,hn,PatchSection.generator hs⟩)
  exact ⟨m,hm,fun _ => hg.smaller le_top⟩

theorem properCoordinatesAt (π : X ⟶ Y) [IsProper π] (h : ∀ y, Fibrewise π L y)
    {K : Type u} [Field K] (a : Spec (.of K) ⟶ Y) :
    ∃ (W Z : Scheme.{u}) (i : W ⟶ L.total) (l : W ⟶ Spec (.of K)) (q : W ⟶ Z),
      IsPullback i l (L.proj ≫ π) a ∧ IsAffine Z ∧ IsProper q := by
  obtain ⟨ι,_,m,hm,s,hs⟩ := L.generatorsAt π h a
  let g := pullback.fst π a
  let t := pullback.snd π a
  let P := L.pull g
  exact ⟨P.total,𝔸(ι; Spec (.of K)),L.mapTotal g,P.proj ≫ t,P.coordinates s t,
    (L.mapTotalPullback g).paste_vert (IsPullback.of_hasPullback π a),inferInstance,
    P.properEval s t hm hs⟩

end BCHM.BPF.Line
end
