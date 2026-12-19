module

public import BCHM.Session2.ResolutionPencilConclusion
public import BCHM.Session2.ResolutionPencilCoordinate
import BCHM.Session2.ResolutionPencilTransfer
import BCHM.Session5.Relative
import BCHM.Session3.LocalFlips
import BCHM.Session3.OpenDiscrepancy
import BCHM.Session4.DirAmple
import BCHM.Session4.FibreDimensions
import BCHM.Session5.Vertices
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NonemptyOpen
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport

/-! On the affine torus, lift a common power of a generating system from the cut. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Comparison.PencilReturn
open Session3.Open Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y V W : Variety k}
variable {D : TwoFloors X W} {C : Crossing D} {J : PencilWeights C} {B : Pencil J}
variable {G : Cut C} {r n : ℕ} {p : ℕ} [CharP k p]

namespace Torus
variable (R : Torus B)
attribute [local instance] hj affine

omit [IsAlgClosed k] in
theorem floorZero : R.M R.F = 0 := by
  let U : X.S.Opens := ⟨(support C.P)ᶜ,(Graphs.support_closed _).isOpen_compl⟩
  have he : EquationOn C.P U 1 := by
    refine ⟨one_ne_zero,fun P hP => ?_⟩
    have hz : C.P P = 0 := by_contra fun h => hP (Graphs.support_of_coeff h)
    simp [ord,hz]
  have h := (B.pull B.E).unique (he.pullCoeff B.r B.E
    (by rw [B.exceptional]; exact C.avoids.1)) D.dlt.1.2.1.1
  rw [← R.coeff _ _ R.floor]
  simpa [ord] using h

theorem lifted (hp : p.Prime) (range : InRange p X) (hb : B.Properties)
    (T : PencilModel B G) (ht : T.Compares) (s : Fin r → G.G.F)
    (hs : ∀ i, s i ≠ 0) (hn : 0 < n) (hsec : ∀ i, IsSection G.H ⊤ n (s i))
    (b : Fin r → W.F) (hb' : ∀ i, RestrictsFunction G.π (b i) (s i))
    (hb'' : ∀ i, G.reduces (D.f.pull (b i)) (s i)) :
    ∃ d : ℕ, 0 < d ∧ ∀ i, ∃ (F : B.Y.F) (t : T.U.F),
      R.field F ∈ Sections ((n*d) • R.M) ∧ RestrictsFunction T.ν.ι F t ∧
      T.field t = T.R.ι (s i ^ d) := by
  have := dominant R.j
  let O : B.V.S.affineOpens := ⟨R.j.opensRange,isAffineOpen_opensRange R.j⟩
  have ho : B.f.f B.E.val ∈ O.1 := ⟨_,R.floor.symm⟩
  have he (c) : RestrictsFunction (R.a.f ≫ R.j) c (R.field (B.f.pull c)) := by
    change RestrictsFunction _ c (R.a.pull
      (dominantFunctionFieldMap R.j (B.f.pull.symm (B.f.pull c))))
    rw [B.f.pull.symm_apply_apply]
    exact along (Adjunction.mapGeneric R.a) (restrictsDominant R.j _) (pullRes R.a _)
  obtain ⟨Y,ν,l,H,hl,_,hcomm,hH,hH'⟩ := pencilTransform hb T ht O ho R.j R.hj rfl
    R.a R.small R.normal R.field he _ R.qCartier R.ample R.coeff R.F R.floor
  have := dominant l
  let t (d : Fin r) := dominantFunctionFieldMap l (T.R.ι (s d))
  have ht' (d) : t d ≠ 0 := (map_ne_zero _).mpr ((map_ne_zero _).mpr (hs d))
  have hress (d) : RestrictsFunction ν.ι (R.field (B.r.pull (D.f.pull (b d)))) (t d) := by
    have hsq : ν.ι ≫ (R.a.f ≫ R.j) ≫ B.s.f = l ≫ T.R.π ≫ G.π := by
      rw [← T.comm,← Category.assoc l,hcomm]
      simp only [Category.assoc]
    have hres := along (genericPoint_eq_of_isOpenImmersion l)
      (along T.R.dominant (hb' d) (T.R.pull _)) (restrictsDominant l _)
    rw [← hsq] at hres
    have hr := along (genericPoint_eq_of_isOpenImmersion R.j)
      (pullRes B.s (b d)) (restrictsDominant R.j _)
    obtain ⟨c,hc,hc'⟩ := through hres
    have heq : (R.a.f ≫ R.j) ≫ B.s.f = R.a.f ≫ R.j ≫ B.s.f := Category.assoc _ _ _
    rw [heq] at hc
    have ha := along (Adjunction.mapGeneric R.a) hr (pullRes R.a _)
    rw [restrictUnique hc ha] at hc'
    rw [← show B.f.pull (B.s.pull (b d)) = B.r.pull (D.f.pull (b d)) by
      rw [Modification.pull_comp B.s B.f (composeModification B.r D.f) B.comm,
        ← Modification.pull_comp D.f B.r _ rfl]]
    change RestrictsFunction ν.ι (R.a.pull
      (dominantFunctionFieldMap R.j (B.f.pull.symm (B.f.pull _)))) (t d)
    rw [B.f.pull.symm_apply_apply]
    exact hc'
  have hsec' (d) : IsSection H ⊤ n (t d) :=
    (transferSections T.R.normal hH (ht' d) (restrictsDominant l _)
      (transferSections G.normal T.pol ((map_ne_zero _).mpr (hs d))
        (T.R.pull _) (hsec d)).1).1
  obtain ⟨K,Θ,hθ,h1,hq⟩ := R.boundary hp hb
  have hd : InRange p R.Z := by
    have := finiteTypeStructure B.V
    have heq : topologicalKrullDim B.V.S = topologicalKrullDim R.V.S :=
      (topologicalKrullDim_eq_of_isOpen k B.V.S B.V.toSpec _ R.j.isOpenEmbedding.isOpen_range
        (Set.range_nonempty R.j)).trans
        R.j.isOpenEmbedding.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq.symm
    refine ⟨range.1,?_⟩
    rw [dimensionOfModification R.a,← heq,dimensionOfModification B.s,← dimensionOfModification D.f]
    exact range.2
  obtain ⟨d,hd',hs'⟩ := globalSections hp R.a R.normal R.affine R.ample ν
    (liftInTwo hp hd ν hθ h1) hq R.floorZero hH' t ht' hn hsec'
  refine ⟨d,hd',fun i => ?_⟩
  obtain ⟨u,hu,hu'⟩ := hs' i
  obtain ⟨F,rfl⟩ := R.field.surjective u
  obtain ⟨v,hv,hv'⟩ := T.coefficients _ _ (hb'' i)
  have hr := restrictPow (hress i) d
  rw [← map_pow] at hr
  exact ⟨F,v^d,hu,moveResidue R ν T hu' hr (restrictPow hv d),by rw [map_pow,hv',map_pow]⟩

end Torus

theorem denominator (hp : p.Prime)
    (range : InRange p X) (_hd : 3 ≤ topologicalKrullDim X.S) (_rank : RankOne D.f.f)
    (hc : Retained C) (B : Pencil J) (hb : B.Properties) (G : Cut C) (hg : G.Valid)
    (T : PencilModel B G) (ht : T.Compares) (h : LocalFG B.f.f B.P B.torus) :
    ∃ (l d r : ℕ) (f : Fin r → G.G.F), 0 < l ∧ Cartier (l • G.H) ∧
      (∀ i, f i ∈ Sections (l • G.H)) ∧ (∀ x, ∃ i, GeneratesAt G.H l (f i) x) ∧
      ∀ i, ∃ (F : B.Y.F) (t : T.U.F),
        (∀ y : B.Y.S, B.f.f y ∈ B.regular → Local (l • B.P) y F) ∧
        RestrictsFunction T.ν.ι F t ∧ T.field t = ((T.R.ι T.z)⁻¹ * T.R.ζ ^ J.g)^d * T.R.ι (f i) := by
  have := D.affine
  obtain ⟨R⟩ := torusModel hb h
  obtain ⟨n,r,s,hn,hc',hs,hsec,hgen⟩ := finiteSections G.π
    (generatedOfAmple G.normal hg.2.1 hg.2.2.1)
  choose b hb' hb'' using fun i => representative hc G hg (s i)
  obtain ⟨d,hd',hs'⟩ := R.lifted hp range hb T ht s hs hn hsec b hb' hb''
  choose u v hu hv he using hs'
  choose e he' using fun i => clearCoordinate (n := n*d) hb (u i) fun h0 P hP =>
    moveSection hb R (hu i) P hP h0
  let l := Finset.univ.sup e
  have hl (i) : e i ≤ l := Finset.le_sup (Finset.mem_univ i)
  refine ⟨n*d,l,r,fun i => s i ^ d,Nat.mul_pos hn hd',?_,
    fun i => powerSections (hs i) (hsec i) d,?_,fun i => ?_⟩
  · rw [Nat.mul_comm,mul_smul]
    exact cartierNat hc' d
  · intro x
    obtain ⟨i,hi⟩ := hgen x
    exact ⟨i,powerGenerates hi d⟩
  obtain ⟨t,ht',ht''⟩ := coordinate T
  exact ⟨_,_,he' i l (hl i),restrictMul (restrictPow ht' l) (hv i),
    by rw [map_mul,map_pow,ht'',he]⟩

end BCHM.Comparison.PencilReturn
end
end
