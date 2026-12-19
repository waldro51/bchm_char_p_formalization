module

public import BCHM.Types.Induction
public import BCHM.Session2.ResolutionReturn
public import BCHM.Comparison
import BCHM.Session2.ComparisonWall
import BCHM.Session2.WallCurrent
import BCHM.Session2.WallReached
import BCHM.Session2.WallContraction
public import BCHM.Session2.ResolutionNormalStep
import BCHM.Session2.ResolutionNormalGenerated
import BCHM.Session5.MovContractions
import BCHM.GraphsSteps
import BCHM.Bridge

/-! On a normal sequence of wall models, semiampleness on the union
of the axes extends across the last model. Transport the corresponding
finite generation statement back to the original contraction. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison
variable {k : Type u} [Field k] {X W : Variety k} {D : TwoFloors X W}

theorem finalGenerationReached [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    {d₀ : ℕ} (dim : topologicalKrullDim X.S = d₀) (prior : BCHM.Through.{u} p (d₀-1))
    (range : InRange p X) (hd : 3 ≤ topologicalKrullDim X.S) (rank : RankOne D.f.f)
    (pos : 0 ≤ D.ρ) {C : Crossing D} {m : ℕ} {F : Fan m} (T : FanModel F W)
    (ht : Reached C (Fin.last m) T) :
    Nef T.f.f T.total ∧ GeneratedOn T.total (support T.total) ∧ SemiampleQ T.f.f T.total := by
  have hn : IsNormal T.Y.S := by
    obtain ⟨_,_,rfl,hn,_⟩ := ht
    exact hn _ le_rfl
  have hc := retainedCrossing hp range hd C pos
  obtain ⟨hnef,E,hq,he,hsupp,ha⟩ := finalNef hp dim prior range hd rank pos hc T ht
  have hg := finalAxes hp dim prior range hd rank pos hc T ht
  have hi : IntegralDiv T.total := by
    intro P
    choose n hn using fun i => primeIntegral (T.E i) P
    exact ⟨∑ i, ((F.v i).1 : ℤ) * n i,by
      simp [FanModel.total,Finset.sum_apply',nsmul_eq_mul,hn]⟩
  refine ⟨hnef,hg,?_⟩
  rw [← hsupp] at hg
  exact frobeniusExtension hp hn T.f.f T.f.projective D.affine T.total E
      (T.fac _ hi) hnef hq he ha hg

theorem NormalFan.numerical [IsAlgClosed k] (rank : RankOne D.f.f) (pos : 0 ≤ D.ρ)
    {C : Crossing D} (hc : Retained C) {m : ℕ} (F : Fan m) : NormalFan.Numerical C F := by
  intro i L ht V g v M he hg hm hw
  obtain ⟨s⟩ := stateOfReached rank pos hc ht
  let A := s.stage pos
  have hy := hg.2.1
  have hx : IsNormal L.Y.S := A.dlt.1.2.1.1
  refine ⟨?_,(WallNumbers.positive (WallNumbers.standard A) g v hy he hm hw).2⟩
  by_cases hb : ∃ B : Curve L.Y, B.Vertical g.f
  · obtain ⟨B,hB⟩ := hb
    exact Or.inr (WallNumbers.rank (WallNumbers.standard A) g v hy he hm hw B hB)
  left
  obtain ⟨e,he',_⟩ := Graphs.commonStein g (.identity L.Y) hg
    (NV.contractionOfModification _ hx) v.f L.f.f v.projective L.f.projective
    (by change g.f ≫ v.f = 𝟙 L.Y.S ≫ L.f.f; rw [Category.id_comp,he])
    (fun B => ⟨fun h => (hb ⟨B,h⟩).elim,fun h x y => congrArg g.f (h x y)⟩)
  change g.f ≫ e.hom = 𝟙 L.Y.S at he'
  have : g.f = e.inv := by rw [← cancel_mono e.hom,he',Iso.inv_hom_id]
  rw [this]
  infer_instance

section
variable {m : ℕ}

-- @proof fan:union | 5105 | research
/-- After all walls are passed, generators on the first target glue after
powers on the union of the passed primes. Their common weight is semiample
on the final model. -/
theorem finalGeneration [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    {d₀ : ℕ} (dim : topologicalKrullDim X.S = d₀) (prior : BCHM.Through.{u} p (d₀-1))
    (range : InRange p X) (hd : 3 ≤ topologicalKrullDim X.S) (rank : RankOne D.f.f)
    (pos : 0 ≤ D.ρ) (C : Crossing D) (F : Fan m) (T : Fin (m+1) → FanModel F W)
    (h : Starts C (T 0)) (ht : ∀ i : Fin m, Advances (T i.castSucc) (T i.succ) i) :
    let U := T (Fin.last m)
    Nef U.f.f U.total ∧ GeneratedOn U.total (support U.total) ∧ SemiampleQ U.f.f U.total := by
  have hc := retainedCrossing hp range hd C pos
  obtain ⟨L,⟨P⟩,hl⟩ := NormalFan.reached (NormalFan.numerical rank pos hc F)
    (WallPair.current hp dim prior range hd rank pos hc) T h ht (Fin.last m)
  have hn : IsNormal L.Y.S := by
    obtain ⟨_,_,rfl,hn,_⟩ := hl
    exact hn _ le_rfl
  have := D.affine
  exact NormalFan.final P hn (finalGenerationReached hp dim prior range hd rank pos L hl).2.2

end

theorem singleFG [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    {d₀ : ℕ} (dim : topologicalKrullDim X.S = d₀) (prior : BCHM.Through.{u} p (d₀-1))
    (range : InRange p X) (hd : 3 ≤ topologicalKrullDim X.S) (D : TwoFloors X W)
    (rank : RankOne D.f.f) (pos : 0 ≤ D.ρ) (off : D.ρ = 0 → OffSecond D)
    (C : Crossing D) : FinitelyGeneratedOver D.f.f D.S.divisor := by
  obtain ⟨N,b,h⟩ := orderedReached hp dim prior range hd rank pos off C
  obtain ⟨m,F,j,hj,hj',hs⟩ := interiorRays D.ρ pos (2*b) (N+2*b+1) (by omega) (by omega)
  have hsuit : Suitable D.ρ F N b := by
    refine ⟨⟨j,hj,?_,by rw [hj']⟩,fun i hi => ?_⟩
    · rw [hj']
      dsimp
      omega
    · simpa using hs i hi
  obtain ⟨T,ht⟩ := h m F hsuit
  have hn : IsNormal T.Y.S := by
    obtain ⟨_,_,rfl,hn,_⟩ := ht
    exact hn _ le_rfl
  have hg := (finalGenerationReached hp dim prior range hd rank pos T ht).2.2
  have hfg := semiampleAlgebra T.f.projective hn _ hg
  obtain ⟨R,h0,rfl,_,hA⟩ := ht
  exact FanDescent.fromLastAlgebra R h0 (fun i => hA i (Fin.castSucc_lt_last i)) hfg

theorem singleCrossing [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    {d₀ : ℕ} (dim : topologicalKrullDim X.S = d₀) (prior : BCHM.Through.{u} p (d₀-1))
    (range : InRange p X) (hd : 3 ≤ topologicalKrullDim X.S) (D : TwoFloors X W)
    (rank : RankOne D.f.f) (pos : 0 ≤ D.ρ) (off : D.ρ = 0 → OffSecond D)
    (C : Crossing D) : HasFlip D := by
  exact FanDescent.flipOfFG hp dim prior range D rank D.S.divisor (primeIntegral D.S)
    ⟨1,one_ne_zero,fun P => by simp [ord]⟩ (singleFG hp dim prior range hd D rank pos off C)

end BCHM.Comparison
end
end
