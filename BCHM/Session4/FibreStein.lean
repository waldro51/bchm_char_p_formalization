module

public import BCHM.Session4.FibreProblem
public import BCHM.Session4.Nilpotent
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SteinFactorization.Noetherian
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.QuasiProjective.HProjective
import StacksFrontier.AlgebraicGeometry.Variety.FibreDimension
import StacksFrontier.AlgebraicGeometry.Variety.FibreDimensionTotal
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Components
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BPF
variable {k : Type u} [Field k] {S T B : Scheme.{u}}

/-- A uniform finite bound, including reducible and empty sources. -/
theorem finiteBound (b : S ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType b] [CompactSpace S] : ∃ d : ℕ, topologicalKrullDim S ≤ d := by
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian b
  have hdim (C : irreducibleComponents S) : ∃ n : ℕ, topologicalKrullDim C.val = n := by
    let x := (genericPoints.ofComponent C).val
    have hx : IsGenericPoint x C.val := genericPoints.isGenericPoint_ofComponent C
    let : Algebra k (S.residueField x) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ b.appTop ≫ S.Γevaluation x).hom.toAlgebra
    let : FinTrdeg k (S.residueField x) := residueField_finTrdeg k b x
    have ht : topologicalKrullDim (closure ({x} : Set S)) ≠ ⊤ := by
      rw [topologicalKrullDim_closure_singleton_eq_trdeg k S b x]
      exact fun he => (Cardinal.toENat_ne_top.mpr (trdeg_lt_aleph0 k _))
        (WithBot.coe_injective he)
    have h0 : topologicalKrullDim C.val ≠ ⊥ := fun he =>
      ((topologicalKrullDim_eq_bot_iff_isEmpty _).mp he).false ⟨x,hx.mem⟩
    rw [show closure ({x} : Set S) = C.val from hx] at ht
    exact ⟨_,eq_natCast_unbotD_toNat h0 ht⟩
  choose n hn using hdim
  have : AlgebraicGeometry.IsNoetherian S := {}
  have : Finite (irreducibleComponents S) :=
    NoetherianSpace.finite_irreducibleComponents.to_subtype
  obtain ⟨d,hd⟩ := (Set.finite_range n).bddAbove
  refine ⟨d,?_⟩
  rw [topologicalKrullDim_eq_iSup_dimAt]
  refine iSup_le fun x => ?_
  rw [topologicalKrullDimAt_eq_iSup_irreducibleComponents k S b x]
  refine iSup_le fun Z => iSup_le fun hz => ?_
  exact (hn ⟨Z,hz.1⟩).le.trans (Nat.cast_le.mpr (hd (Set.mem_range_self _)))

theorem Fibrewise.factor {π : S ⟶ B} {L : Line S} (h : ∀ y, Fibrewise π L y)
    (g : S ⟶ T) (q : T ⟶ B) (he : g ≫ q = π) (y : T) : Fibrewise g L y := by
  obtain ⟨n,hn,hg⟩ := h (q y)
  let i : g.fiber y ⟶ π.fiber (q y) :=
    pullback.lift (g.fiberι y) (g.fiberToSpecResidueField y ≫ Spec.map (q.residueFieldMap y))
      (by rw [← he,← Category.assoc,Scheme.Hom.fiber_fac,Category.assoc]; simp)
  have hi : i ≫ π.fiberι (q y) = g.fiberι y := pullback.lift_fst _ _ _
  exact ⟨n,hn,hi ▸ hg.pullTop i⟩

/-- Generation over the finite factor uses precisely its preimage affine opens.
The induction is applied once, with a dimension bound for the whole source. -/
theorem steinReductionFromFiniteAt {d : ℕ} (h : ConnectedCase k d)
    (b : B ⟶ Spec (CommRingCat.of k)) (hb : LocallyOfFiniteType b) (hc : CompactSpace B)
    (π : S ⟶ B) (hπ : IsHProjective π) (L : Line S) (hf : ∀ y : B, Fibrewise π L y)
    (g : S ⟶ T) (q : T ⟶ B) (he : g ≫ q = π) (hg : GeometricallyConnected g)
    (hq : IsFinite q) (hd : topologicalKrullDim S ≤ d) : SemiPull π L (𝟙 S) := by
  have := isProper_of_isProjectiveMorphism _ hπ
  have hproj : IsHProjective g := IsProjectiveMorphism.of_comp g q (by rwa [he])
  have hconn : ConnectedOver g Set.univ := by
    intro K _ _ u
    have := GeometricallyConnected.connectedSpace_of_subsingleton (pullback.snd g u)
    rw [Set.preimage_univ]
    exact isPreconnected_univ
  let P : FibreProblem k d := ⟨S,T,q ≫ b,inferInstance,
    QuasiCompact.compactSpace_of_compactSpace q,g,hproj,hd,g.surjective,hconn,L,
    Fibrewise.factor hf g q he⟩
  obtain ⟨n,hn,hs⟩ := h P
  refine ⟨n,hn,fun O => ?_⟩
  rw [← he,← Category.assoc]
  exact hs ⟨q ⁻¹ᵁ O.1,O.2.preimage q⟩

/-- The dimension bound in connected induction need only hold on
the source. The finite part of Stein factorization is absorbed by
restricting to inverse images of affine opens. -/
theorem steinReductionAt {d : ℕ} (h : ConnectedCase k d)
    (b : B ⟶ Spec (CommRingCat.of k)) (hb : LocallyOfFiniteType b) (hc : CompactSpace B)
    (π : S ⟶ B) (hπ : IsHProjective π) (hd : topologicalKrullDim S ≤ d)
    (L : Line S) (hf : ∀ y : B, Fibrewise π L y) : SemiPull π L (𝟙 S) := by
  have := LocallyOfFiniteType.isLocallyNoetherian b
  have := isProper_of_isProjectiveMorphism _ hπ
  obtain ⟨T,g,q,⟨H⟩⟩ := Stacks.SteinFactorization.exists_isSteinFactorization π
  exact steinReductionFromFiniteAt h b hb hc π hπ L hf g q H.comp H.geometricallyConnected H.isFinite hd

theorem steinReductionFromFinite (h : ∀ d, ConnectedCase k d)
    (b : B ⟶ Spec (CommRingCat.of k)) (hb : LocallyOfFiniteType b) (hc : CompactSpace B)
    (π : S ⟶ B) (hπ : IsHProjective π) (L : Line S) (hf : ∀ y : B, Fibrewise π L y)
    (g : S ⟶ T) (q : T ⟶ B) (he : g ≫ q = π) (hg : GeometricallyConnected g)
    (hq : IsFinite q) : SemiPull π L (𝟙 S) := by
  have := isProper_of_isProjectiveMorphism _ hπ
  have : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace π
  have : LocallyOfFiniteType (π ≫ b) := inferInstance
  obtain ⟨d,hd⟩ := finiteBound (π ≫ b)
  exact steinReductionFromFiniteAt (h d) b hb hc π hπ L hf g q he hg hq hd

variable [alg : IsAlgClosed k] [unc : Uncountable k] {p : ℕ} [ch : CharP k p] (hp : p.Prime)
include alg unc ch hp

-- @supports CT:1.2
-- @proof CT:steinReduction | 9445 | hard
/-- Stein factorization reduces the all-fibres criterion to connected
geometric fibres. Passing through the finite part preserves generation. -/
theorem steinReduction (h : ∀ d, ConnectedCase k d)
    (b : B ⟶ Spec (CommRingCat.of k)) (hb : LocallyOfFiniteType b) (hc : CompactSpace B)
    (π : S ⟶ B) (hπ : IsHProjective π) (L : Line S)
    (hf : ∀ y : B, Fibrewise π L y) : SemiPull π L (𝟙 S) := by
  have := LocallyOfFiniteType.isLocallyNoetherian b
  have := isProper_of_isProjectiveMorphism _ hπ
  obtain ⟨T,g,q,⟨H⟩⟩ := Stacks.SteinFactorization.exists_isSteinFactorization π
  exact steinReductionFromFinite h b hb hc π hπ L hf g q H.comp H.geometricallyConnected H.isFinite

end BCHM.BPF
end
