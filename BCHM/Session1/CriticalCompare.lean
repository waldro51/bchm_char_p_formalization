module

public import BCHM.Session1.CriticalCompareReturn
public import BCHM.Session2.ResolutionPencilDenominator
public import BCHM.Session2.SectorRun
public import BCHM.Session2.SectorGenerated
public import BCHM.Session2.SectorConclusion
import BCHM.Session2.WallContraction
import BCHM.Session2.WallInterior
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport
import BCHM.Session2.WallFixed
import BCHM.Session2.ResolutionFanStarts
import BCHM.Session3.GStepsNext
import BCHM.Session2.AxisNear
import BCHM.Session2.AxisShift
import BCHM.Session2.WallOverlap
import BCHM.Session2.SectorPositive
import BCHM.Session2.SectorGeneration
import BCHM.Session2.ResolutionSectorReturn
import BCHM.Session2.ResolutionCutBridge
import BCHM.Session2.ResolutionLocal
import BCHM.BasePointFreeStages
import BCHM.Session2.LeadingMap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NonemptyOpen

/-! Finite generation on the finite chart of the pencil, using the
comparison at both normalized floors and the projected sector. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Sector
open WallStart WallChart
variable {k : Type u} [Field k] [IsAlgClosed k] {X W : Variety k}
  {D : TwoFloors X W} {C : Crossing D} {G : Cut C}
  {m : ℕ} {F : Fan m} {i w : Fin m} {T R U : FanModel F W}
  {A : Datum T i}

theorem passCritical {p : ℕ} [CharP k p] (hp : p.Prime) (range : ThroughChar p X)
    (hc : Retained C) (hg : G.Valid) (st : Status D T w i.castSucc)
    (hR : Starts C R) (tr : Tracks R T) (ho : Origin D T st.K st.B)
    (A : Datum T i) (he : A.H = Sector.polar F w T.E i)
    (h : FinitelyGeneratedOver A.g.f (T.E i.castSucc).divisor)
    (hf : WallPair.AdjacentFibres A) :
    ∃ (U : FanModel F W) (s : Status D U w i.succ),
      Origin D U s.K s.B ∧ Tracks R U ∧ Nonempty (A.Opposite U) := by
  obtain ⟨U,⟨B⟩⟩ := WallPair.oppositeCritical hp range D A st.test rfl rfl hf h
  let P : Passage T U i :=
    ⟨st.dlt.1.2.1.1,B.target,A.V,A.g,B.h,A.v,A.M,A.comm,B.comm,A.proper.1,B.small,A.proper.2.1,
      B.contr,A.wallClass.1,A.negative.1,B.ample,B.same,current hc hg st hR tr B he⟩
  obtain ⟨g⟩ := Diagram.existsDiagram P
  have hm : PullsTo A.g A.M (Sector.polar F w T.E i) := he ▸ A.wallClass.2
  obtain ⟨s,hs⟩ := advance g st hm
  exact ⟨U,s,hs ho,tr.trans B.tracks,⟨B⟩⟩

end BCHM.Comparison.Sector
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Sector
open WallChart WallStart Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X W : Variety k}
  {D : TwoFloors X W} {C : Crossing D} {G : Cut C}
  {m : ℕ} {F : Fan m} {i w : Fin m} {T R U : FanModel F W}
  {p : ℕ} [CharP k p]

theorem contractCritical (hp : p.Prime) (range : ThroughChar p X) (s : Status D T w i.castSucc) :
    ∃ A : Datum T i, A.H = Sector.polar F w T.E i := by
  have hdim : ThroughChar p T.Y := by
    refine ⟨range.1,?_⟩
    rw [Session4.dimensionOfModification T.f,← Session4.dimensionOfModification D.f]
    exact range.2
  obtain ⟨_,V,g,v,M,hg,hs,hc,ha,hp',hr,hl,he⟩ :=
    WallNumbers.contractCritical hp hdim F i s.test (polarRational T w i)
  exact ⟨⟨V,g,v,M,hg,⟨hs,hc,hr⟩,⟨hl,he⟩,_,⟨ha,hp'⟩,polarRational T w i,
    (effective T i).trans (wall_le T w i),polarSupport T s.order⟩,rfl⟩

end BCHM.Comparison.Sector
end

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

theorem liftedCritical (hp : p.Prime) (range : ThroughChar p X) (hb : B.Properties)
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
  have hd : ThroughChar p R.Z := by
    have := finiteTypeStructure B.V
    have heq : topologicalKrullDim B.V.S = topologicalKrullDim R.V.S :=
      (topologicalKrullDim_eq_of_isOpen k B.V.S B.V.toSpec _ R.j.isOpenEmbedding.isOpen_range
        (Set.range_nonempty R.j)).trans
        R.j.isOpenEmbedding.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq.symm
    refine ⟨range.1,?_⟩
    rw [dimensionOfModification R.a,← heq,dimensionOfModification B.s,← dimensionOfModification D.f]
    exact range.2
  obtain ⟨d,hd',hs'⟩ := globalSections hp R.a R.normal R.affine R.ample ν
    (liftInTwoCritical hp hd ν hθ h1) hq R.floorZero hH' t ht' hn hsec'
  refine ⟨d,hd',fun i => ?_⟩
  obtain ⟨u,hu,hu'⟩ := hs' i
  obtain ⟨F,rfl⟩ := R.field.surjective u
  obtain ⟨v,hv,hv'⟩ := T.coefficients _ _ (hb'' i)
  have hr := restrictPow (hress i) d
  rw [← map_pow] at hr
  exact ⟨F,v^d,hu,moveResidue R ν T hu' hr (restrictPow hv d),by rw [map_pow,hv',map_pow]⟩

end Torus

theorem denominatorCritical (hp : p.Prime)
    (range : ThroughChar p X) (_hd : 3 ≤ topologicalKrullDim X.S) (_rank : RankOne D.f.f)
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
  obtain ⟨d,hd',hs'⟩ := R.liftedCritical hp range hb T ht s hs hn hsec b hb' hb''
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

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Sector
variable {k : Type u} [Field k] {X W Y : Variety k} {D : TwoFloors X W}
  {C : Crossing D} {G : Cut C} {J : PencilWeights C} {B : Pencil J}
open WallChart
variable {m : ℕ} {F : Fan m} {T : FanModel F W} {o : Fin m} {q : Modification T.Y X}

theorem systemCritical [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hd : ThroughChar p X) (hn : 3 ≤ topologicalKrullDim X.S) (hr : RankOne D.f.f)
    (hc : Retained C) (B : Pencil J) (hb : B.Properties) (G : Cut C) (hg : G.Valid)
    (h : LocalFG B.f.f B.P B.torus) : Nonempty (System G J) := by
  obtain ⟨M,hm⟩ := pencilComparisonCritical hp hd hn hr hc B hb G hg
  obtain ⟨l,d,r,f,hl,hl',_,hgen,hf⟩ :=
    PencilReturn.denominatorCritical hp hd hn hr hc B hb G hg M hm h
  let hL (i : Fin r) (hi : f i ≠ 0) : Lift G J l (f i) := by
    apply Classical.choice
    obtain ⟨z,t,hz,ht,he⟩ := hf i
    exact lift hb M hi d hz ht he
  let cost (i : Fin r) := if hi : f i ≠ 0 then (hL i hi).r else 0
  refine ⟨⟨l,hl,hl',Finset.univ.sup cost,fun x => ?_⟩⟩
  obtain ⟨i,hi⟩ := hgen x
  refine ⟨f i,hL i hi.1,hi,?_⟩
  simpa only [cost,dite_eq_left hi.1] using
    (Finset.le_sup (s := Finset.univ) (f := cost) (Finset.mem_univ i))

end BCHM.Comparison.Sector
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Sector
variable {k : Type u} [Field k] {X W Y : Variety k} {D : TwoFloors X W}
  {C : Crossing D} {G : Cut C} {J : PencilWeights C} {B : Pencil J}
open WallChart
variable [IsAlgClosed k] {m : ℕ} {F : Fan m} {T : FanModel F W} {o w : Fin m}
variable {q : Modification T.Y X}

theorem centralCritical {p : ℕ} [CharP k p] (hp : p.Prime)
    (hd : ThroughChar p X) (hn : 3 ≤ topologicalKrullDim X.S) (hr : RankOne D.f.f)
    (hc : Retained C) (B : Pencil J) (hb : B.Properties) (h : LocalFG B.f.f B.P B.torus) :
    ∃ N : ℕ, ∀ (m : ℕ) (F : Fan m) (o w : Fin m), w.succ = o.castSucc →
      F.v o.castSucc = (J.a,J.b) → N ≤ (F.v o.succ).1 → N ≤ (F.v w.castSucc).2 →
      ∀ (T : FanModel F W) {q : Modification T.Y X}, InitialMap C T q → ∀ A : WallMap T o,
        FinitelyGeneratedOver A.g.f (T.E o.castSucc).divisor ∧
          WallPair.AdjacentFibres (datum A) := by
  obtain ⟨G,hg⟩ := (twoFloorComparisonCritical hp hd hn C).2.1 hc
  obtain ⟨H⟩ := systemCritical hp hd hn hr hc B hb G hg h
  obtain ⟨Q,hQ,_,_,hu,ht⟩ := PencilSwap.other B hb h
  let U := PencilSwap.pencil B Q hQ
  have hc' : Retained (PencilSwap.crossing J) := hc
  obtain ⟨G',hg'⟩ := (twoFloorComparisonCritical hp hd hn (PencilSwap.crossing J)).2.1 hc'
  obtain ⟨H'⟩ := systemCritical (J := PencilSwap.weights J) hp hd hn hr hc' U hu G' hg' ht
  refine ⟨max H.bound H'.bound,?_⟩
  intro m F o w hw ho hs ht' T q a A
  obtain ⟨M,hm,hM,hL,hE⟩ := mirrorWall a hw ho A
  let A' : WallMap (reverse T) w.rev :=
    ⟨A.V,A.g,A.v,M,A.comm,A.proper,⟨hm,hM⟩,hL,hE⟩
  have hcover : ∀ y : A.V.S, ¬ IsoAt A.g.f y → y ∈ chart A ∨ y ∈ chart A' := by
    apply cover A a.normal hw (chart A')
    have he : (chart A' : Set A.V.S)ᶜ = support A'.M := compl_compl _
    rw [he]
    change A'.g.f ⁻¹' support A'.M = _
    rw [← supportPull A' a.normal,wall_reverse]
  constructor
  · apply FiniteCover.glue a.normal
    intro y
    by_cases hi : IsoAt A.g.f y
    · exact WallGeneration.nearIso A.g a.normal _ (T.fac _ (primeIntegral _)) y hi
    rcases hcover y hi with h₁|h₂
    · exact ⟨chart A,h₁,chartLocal hc hg H a ho ((le_max_left _ _).trans hs) A⟩
    have hv : (mirror F).v w.rev.castSucc = ((PencilSwap.weights J).a,(PencilSwap.weights J).b) := by
      change (F.v w.rev.castSucc.rev).swap = _
      rw [Fin.rev_castSucc,Fin.rev_rev,hw,ho,PencilSwap.weightsA,PencilSwap.weightsB];rfl
    have hr' : H'.bound ≤ ((mirror F).v w.rev.succ).1 := by
      change H'.bound ≤ (F.v w.rev.succ.rev).2
      rw [Fin.rev_succ,Fin.rev_rev]
      exact (le_max_right _ _).trans ht'
    have hE' : (reverse T).E w.rev.castSucc = T.E o.castSucc := by
      change T.E w.rev.castSucc.rev = _
      rw [Fin.rev_castSucc,Fin.rev_rev,hw]
    refine ⟨chart A',h₂,?_⟩
    rw [← hE']
    exact chartLocal (J := PencilSwap.weights J) hc' hg' H' (start_reverse J a) hv hr' A'
  intro y hy
  rcases hcover y hy with h₁|h₂
  · exact ⟨o,fun x hx => pairChart A a.normal x (hx.symm ▸ h₁)⟩
  refine ⟨w,fun x hx l hl => ?_⟩
  have he : (reverse T).E l.rev = T.E l := congrArg T.E (Fin.rev_rev _)
  have hv : A'.g.f x ∈ chart A' := by
    change A.g.f x = y at hx
    change A.g.f x ∈ chart A'
    rw [hx]
    exact h₂
  have hj := pairChart A' a.normal x hv l.rev (by rw [he];exact hl)
  rw [← Fin.rev_succ,← Fin.rev_castSucc,Fin.rev_inj,Fin.rev_inj] at hj
  exact hj.symm

end BCHM.Comparison.Sector
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Sector
open WallStart WallChart Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X W : Variety k}
  {D : TwoFloors X W} {C : Crossing D} {G : Cut C} {J : PencilWeights C}
  {m : ℕ} {F : Fan m} {i w : Fin m} {T R U : FanModel F W}
  {p : ℕ} [CharP k p]

theorem stepCritical (hp : p.Prime) (range : ThroughChar p X)
    (hc : Retained C) (hg : G.Valid) (st : Status D T w i.castSucc)
    (hR : Starts C R) (tr : Tracks R T) (ho : Origin D T st.K st.B)
    (A : Datum T i) (he : A.H = Sector.polar F w T.E i)
    (h : FinitelyGeneratedOver A.g.f (T.E i.castSucc).divisor)
    (hf : WallPair.AdjacentFibres A) :
    ∃ (U : FanModel F W) (s : Status D U w i.succ),
      Origin D U s.K s.B ∧ Tracks R U ∧
      ∃ u : ℝ, 0 < u ∧ Ample U.f.f (U.total + u • Sector.polar F w U.E i) := by
  obtain ⟨U,s,hs,ht,⟨B⟩⟩ := passCritical hp range hc hg st hR tr ho A he h hf
  have hm := transport T U w i A.g B.h A.proper.2.1.2.1 st.dlt.1.2.1.1 B.target B.small
    (ampleReal A.wallClass.1) (he ▸ A.wallClass.2) B.same
  have hproj : ProjectiveOver (B.h.f ≫ A.v.f) := B.comm.symm ▸ U.f.projective
  obtain ⟨u,hu,ha⟩ := Graphs.composite_ample B.target A.proper.2.1.2.1 hproj B.ample
    A.wallClass.1 (Session4.restrictsOfPull B.h A.proper.2.1.2.1 B.target
      (ampleReal A.wallClass.1) hm) (realCartierOfFactorial U.fac _)
  rw [B.comm] at ha
  exact ⟨U,s,hs,ht,u,hu,ha⟩

theorem runCritical (hp : p.Prime) (hd : ThroughChar p X) (hn : 3 ≤ topologicalKrullDim X.S)
    (hr : RankOne D.f.f) (hc : Retained C) (B : Pencil J) (hb : B.Properties)
    (h : LocalFG B.f.f B.P B.torus) :
    ∃ (m : ℕ) (F : Fan m) (o w v : Fin m) (R U : FanModel F W)
      (s : Status D U w (Fin.last m)),
      w.succ = o.castSucc ∧ F.v o.castSucc = (J.a,J.b) ∧ v.succ = Fin.last m ∧
      Starts C R ∧ Tracks R U ∧ Origin D U s.K s.B ∧
      ∃ u : ℝ, 0 < u ∧ Ample U.f.f (U.total + u • Sector.polar F w U.E v) := by
  obtain ⟨N,hN⟩ := centralCritical hp hd hn hr hc B hb h
  obtain ⟨G,hG⟩ := (twoFloorComparisonCritical hp hd hn C).2.1 hc
  obtain ⟨S,V,hS,hV,h₁,h₂⟩ := hG.2.2.2.2.2.2
  obtain ⟨b,hb',hbS,hbV⟩ := sourceWeight G S V hG hS hV
  obtain ⟨m,F,o,w,hw,ho,hs,ht,hbnd⟩ := subdivision J N b
  obtain ⟨Y,a,E,K,L,hfac,hinj,hsep,h0,hLast,hCent,h₃,h₄,hK,hB,hZ,hdlt,hpull⟩ :=
    realizeFan C F
  obtain ⟨R,hR⟩ := FanBase.starts hp C F a E K L hfac hinj hsep h0 hLast hCent
    h₃ h₄ hK hB hZ hdlt hpull
  have z : Center F w D.ρ := ⟨hw.symm ▸ Fin.castSucc_lt_last o,by rw [hw,ho,centre_slope J]⟩
  have hi : ∀ i : Fin m, o ≤ i → ∃ (U : FanModel F W) (s : Status D U w i.succ),
      Origin D U s.K s.B ∧ Tracks R U ∧
      ∃ u : ℝ, 0 < u ∧ Ample U.f.f (U.total + u • Sector.polar F w U.E i) := by
    intro i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      intro hle
      rcases hle.eq_or_lt with he|hl
      · rw [← he]
        have hst : ∃ t : Status D R w o.castSucc, Origin D R t.K t.B := by
          rw [← hw]
          exact start hr hc hR z
        obtain ⟨s,hs'⟩ := hst
        obtain ⟨A,hA⟩ := contractCritical hp hd s
        have ha' : PullsTo A.g A.M (wall F R.E o) :=
          (hA.trans (center_polar R.E hw)) ▸ A.wallClass.2
        let A' : WallMap R o := ⟨A.V,A.g,A.v,A.M,A.comm,A.proper,⟨A.wallClass.1,ha'⟩,A.negative⟩
        obtain ⟨q,aq⟩ := initialMap hR
        obtain ⟨hfg,hfib⟩ := hN m F o w hw ho hs ht R aq A'
        have htr : Tracks R R := by
          have eq (P : Prime R.Y) : Match R R P P := ⟨fun _ => Iff.rfl,fun _ => rfl,rfl⟩
          exact ⟨fun P => ⟨P,eq P⟩,fun P => ⟨P,eq P⟩⟩
        exact stepCritical hp hd hc hG s hR htr hs' (datum A') (center_polar R.E hw).symm hfg hfib
      let j : Fin m := ⟨i.val-1,by omega⟩
      have hj : o ≤ j := by change o.val ≤ i.val-1;omega
      have hji : j < i := by change i.val-1 < i.val;omega
      have heq : j.succ = i.castSucc := Fin.ext (by simp [j];omega)
      have hprev := ih j hji hj
      rw [heq] at hprev
      obtain ⟨T,s,hst,tr,_⟩ := hprev
      obtain ⟨A,hA⟩ := contractCritical hp hd s
      have hpos : w.succ < i.castSucc := by rw [hw];exact Fin.castSucc_lt_castSucc_iff.mpr hl
      obtain ⟨hfg,hfib⟩ := laterFG hp hc hG S V h₁ h₂ hS hV b hb' hbS hbV s hpos hR tr A hA (hbnd _ hl)
      exact stepCritical hp hd hc hG s hR tr hst A hA hfg hfib
  let v : Fin m := ⟨m-1,by have := F.size;omega⟩
  have hv : v.succ = Fin.last m := Fin.ext (by simp [v];have := F.size;omega)
  have hv' : o ≤ v := by change o.val ≤ m-1; omega
  have hh := hi v hv'
  rw [hv] at hh
  obtain ⟨U,s,ho',tr,ha'⟩ := hh
  exact ⟨m,F,o,w,v,R,U,s,hw,ho,hv,hR,tr,ho',ha'⟩

end BCHM.Comparison.Sector
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Sector
open WallChart Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X W Y Z : Variety k} {D : TwoFloors X W}
  {m n : ℕ} {F : Fan m} {C : Crossing D} {R U : FanModel F W} {q : Modification R.Y X}
  {L : Divisor U.Y} {G : Cut C} {S : Side C D.S} {w i : Fin m}
open Axis
variable {p : ℕ} [CharP k p]

theorem completeCritical (hp : p.Prime) (hd : ThroughChar p X)
    (hc : Retained C) (hg : G.Valid) (hn : 0 < n) (A : Source S G n)
    (s : Status D U w (Fin.last m)) (ho : WallStart.Origin D U s.K s.B)
    (hR : Starts C R) (tr : Tracks R U)
    (ha : ∀ i : Fin m, w.succ ≤ i.castSucc → ∃ N : ℕ, ∀ n ≥ N,
      Ample U.f.f (C.h • Sector.polar F w U.E i + n • adjusted F w U.E (Fin.last m))) :
    GeneratedOn U.total (⋃ i : Fin m, ⋃ (_ : w.succ ≤ i.castSucc), (U.E i.castSucc).locus) := by
  have hy := s.dlt.1.2.1.1
  obtain ⟨q,a⟩ := initialMap hR
  obtain ⟨L,hl⟩ := oldFrame C U
  let d := m - w.succ.val
  let j : Fin d → Fin m := fun t =>
    ⟨w.succ.val + t.val,by have ht := t.isLt; unfold d at ht; omega⟩
  have hstart (t : Fin d) : w.succ ≤ (j t).castSucc := Nat.le_add_right _ _
  let E (t : Fin d) := U.E (j t).castSucc
  let b (r : Fin A.r) := image U D (A.f r)
  have hq := WallPair.index hl
  have hz (t : Fin d) : L (E t) = 0 := hl.zero a tr _
  have haxis (t : Fin d) (x : U.Y.S) (he : (E t).val ⤳ x) : PencilReturn.At (E t) L b n x := by
    obtain ⟨N,_⟩ := reducedPrime (U.E (j t).castSucc)
    exact liftAxisCritical hp hd s.toFrame N.comparison (hz t) A
      (eachAxis s (hstart t) hc hg A a tr hl (ha _ (hstart t)) N.comparison) x he
  have hs (u v : Fin d) (huv : u.val + 1 = v.val) (r : Fin A.r) :
      Agrees (E u) (E v) L (b r) := by
    have he : (j v).castSucc = (j u).succ := Fin.ext (by simp [j]; omega)
    unfold E
    rw [he]
    intro y hi hj hm
    have hc' := overlapCodim U hy s.dlt.1.2.1.2.1 (j u) hi hj hm
    have hsp : D.f.f C.x ⤳ U.f.f y := by
      have hpos : 0 < (j u).val := (Nat.zero_lt_succ w.val).trans_le (hstart u)
      have hin := a.interior (j u).castSucc (Fin.ne_of_val_ne hpos.ne')
        (Fin.castSucc_lt_last _).ne
      rw [← hin,← Scheme.Hom.comp_apply,a.comm,(tr.basis _).center]
      exact hi.map U.f.f.continuous
    have he' := centerOfOverlapFrame hp hc U s.toFrame ho (j u) hc' hi hj hsp
    exact regularity hc hy a tr hl he' (A.reg r)
  let Z := ⋃ i : Fin m, ⋃ (_ : w.succ ≤ i.castSucc), (U.E i.castSucc).locus
  have hclosed : IsClosed Z :=
    isClosed_iUnion_of_finite fun _ => isClosed_iUnion_of_finite fun _ => isClosed_closure
  have hcov (x : U.Y.S) (hx : x ∈ Z) : ∃ u, (E u).val ⤳ x := by
    obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp hx
    have hle : w.succ.val ≤ i.val := hi
    let u : Fin d := ⟨i.val - w.succ.val,by unfold d; omega⟩
    have he : j u = i := Fin.ext (Nat.add_sub_of_le hle)
    refine ⟨u,?_⟩
    unfold E
    rw [he]
    exact specializes_iff_mem_closure.mpr hx
  have hap (u v : Fin d) (h : u.val + 1 < v.val) : Disjoint (E u).locus (E v).locus :=
    U.apart (j u).castSucc (j v).castSucc (by simp [j]; omega)
  apply Axis.shift (D := L) (t := image U D C.t) hl
  refine unionGeneration (b := b) hy hq hn hz hclosed hcov ?_
  exact fun x hx => gather hp hy hq hap hz hs (fun i => haxis i x) (hcov x hx)

theorem generatedCritical (hp : p.Prime) (hd : ThroughChar p X) (hn : 3 ≤ topologicalKrullDim X.S)
    (_hr : RankOne D.f.f) (hc : Retained C)
    (s : Status D U w (Fin.last m)) (ho : WallStart.Origin D U s.K s.B)
    (hR : Starts C R) (tr : Tracks R U)
    (ha : ∀ i : Fin m, w.succ ≤ i.castSucc → ∃ N : ℕ, ∀ n ≥ N,
      Ample U.f.f (C.h • Sector.polar F w U.E i + n • adjusted F w U.E (Fin.last m))) :
    GeneratedOn U.total (⋃ i : Fin m, ⋃ (_ : w.succ ≤ i.castSucc), (U.E i.castSucc).locus) := by
  obtain ⟨S,T,E,B,h,hs,ht'⟩ := pltTargetsCritical hp hd hn C hc
  obtain ⟨G,hG,_,hg⟩ := identifyCuts hc S T E B h hs ht'
  obtain ⟨n,hn',hS,_⟩ := sourceWeight G S T hg h.1 h.2.1
  obtain ⟨A,_,_⟩ := markedSide hc hg h.1 hG
  obtain ⟨J⟩ := source A hS
  exact completeCritical hp hd hc hg hn' J s ho hR tr ha

end BCHM.Comparison.Sector
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Sector
variable {k : Type u} [Field k] {X W : Variety k}
  {D : TwoFloors X W} {C : Crossing D} {J : PencilWeights C}

theorem finiteCritical [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hd : ThroughChar p X) (hn : 3 ≤ topologicalKrullDim X.S) (hr : RankOne D.f.f)
    (hc : Retained C) (B : Pencil J) (hb : B.Properties)
    (h : LocalFG B.f.f B.P B.torus) : LocalFG B.f.f B.P B.regular := by
  obtain ⟨m,F,o,w,v,R,U,s,hw,ho,hv,hR,tr,hor,u,hu,ha⟩ := runCritical hp hd hn hr hc B hb h
  have hgen : GeneratedOn U.total (axes U w) := generatedCritical hp hd hn hr hc s hor hR tr
    (fun i hi => varying s hv hu ha i hi C)
  have hm := frobeniusExtension hp s.dlt.1.2.1.1 U.f.f U.f.projective D.affine _ _
    (finishIndex U w) (finishNef s) (gapIndex U w v) (gap_nonneg U w hv)
    (finishAmple s hv hu ha) (generation s hv hgen)
  refine returnFinite B hw ho R U hR tr s.dlt.1.2.1.1 (2*width F w)
    (Nat.mul_pos (by decide) (width_pos s.center)) _ hm ?_
  intro P hP
  simp only [mul_smul,Finsupp.smul_apply,finish_eq U w P hP]

end BCHM.Comparison.Sector
end

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison
variable {k : Type u} [Field k] {X W : Variety k} {D : TwoFloors X W} {C : Crossing D}
variable {m : ℕ} {F : Fan m} {J : PencilWeights C}

theorem contractedCrossingCritical [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (range : ThroughChar p X) (hd : 3 ≤ topologicalKrullDim X.S) (rank : RankOne D.f.f)
    (neg : D.ρ < 0) (C : Crossing D) (hc : ¬ Retained C) : HasFlip D := by
  obtain ⟨R,U,hr,_,⟨b,hb,hb'⟩,_⟩ := lostCrossingCritical hp range hd C hc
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
  apply FanDescent.flipOfFGCritical hp range D rank C.P hP ⟨C.t,C.divt⟩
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

theorem failureRetainsCritical [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hd : ThroughChar p X) (hn : 3 ≤ topologicalKrullDim X.S) (hr : RankOne D.f.f)
    (C : Crossing D) (hs : D.ρ < 0) (hf : ¬ HasFlip D) :
    Order.coheight (D.f.f C.x) = 2 := by
  exact of_not_not (fun h => hf (contractedCrossingCritical hp hd hn hr hs C h) : ¬¬ Retained C)

/-- A nonnegative slope gives the flip after localizing at a connected floor fibre. -/
theorem oppositeOrZeroCritical [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (range : ThroughChar p X) (hd : 3 ≤ topologicalKrullDim X.S) (D : TwoFloors X W)
    (rank : RankOne D.f.f) (pos : 0 ≤ D.ρ) (off : D.ρ = 0 → OffSecond D) :
    HasFlip D := by
  exact CrossingLocal.fromUniqueCutCritical hp range hd D rank pos off
    (fun y _ => CrossingLocal.cutOverFibreCritical hp range D y
      (BPF.connectedSingleton D.dlt.1.2.1.1 D.contr y))

/-- Extend finite generation over the torus to the finite chart. -/
theorem finiteChartCritical [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hd : ThroughChar p X) (hn : 3 ≤ topologicalKrullDim X.S) (hr : RankOne D.f.f)
    (hc : Retained C) (B : Pencil J) (hb : B.Properties)
    (h : LocalFG B.f.f B.P B.torus) : LocalFG B.f.f B.P B.regular := by
  exact Sector.finiteCritical hp hd hn hr hc B hb h

theorem infiniteChartCritical [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hd : ThroughChar p X) (hn : 3 ≤ topologicalKrullDim X.S) (hr : RankOne D.f.f)
    (hc : Retained C) (B : Pencil J) (hb : B.Properties)
    (h : LocalFG B.f.f B.P B.torus) :
    LocalFG B.f.f B.P {x | Reg x (B.s.pull (D.f.pull.symm J.μ))⁻¹} := by
  exact PencilSwap.infinite B hb h (fun h' hr' U hU hT =>
    finiteChartCritical hp hd hn hr' h' U hU hT) hc hr

theorem extendPencilCritical [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (range : ThroughChar p X) (hd : 3 ≤ topologicalKrullDim X.S) (rank : RankOne D.f.f)
    (hc : Retained C) (B : Pencil J) (hb : B.Properties)
    (h : LocalFG B.f.f B.P B.torus) : FinitelyGeneratedOver B.f.f B.P := by
  let z := B.s.pull (D.f.pull.symm J.μ)
  apply FiniteCover.glue B.gx.1
  intro x
  rcases B.gw.2.1 x with hx | hx
  · exact ⟨⟨B.regular, FiniteCover.regOpen z⟩, hx,
      finiteChartCritical hp range hd rank hc B hb h⟩
  · exact ⟨⟨{y | Reg y z⁻¹}, FiniteCover.regOpen z⁻¹⟩, hx,
      infiniteChartCritical hp range hd rank hc B hb h⟩

theorem returnFromPencilCritical [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (range : ThroughChar p X) (hd : 3 ≤ topologicalKrullDim X.S) (rank : RankOne D.f.f)
    (hc : Retained C) (B : Pencil J) (hb : B.Properties)
    (h : FinitelyGeneratedOver B.f.f B.P) : HasFlip D := by
  exact PencilReturn.returnPencilCritical hp range hd rank hc B hb h

/-- Failure of the two-negative-floor flip forces failure on the open torus of every associated pencil. -/
theorem pencilFailureCritical [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (range : ThroughChar p X) (hd : 3 ≤ topologicalKrullDim X.S) (rank : RankOne D.f.f)
    (neg : D.ρ < 0) (C : Crossing D) (fail : ¬ HasFlip D) :
    Retained C ∧ ∀ J : PencilWeights C, ∃ B : Pencil J,
      B.Properties ∧ ¬ LocalFG B.f.f B.P B.torus := by
  have hc : Retained C := failureRetainsCritical hp range hd rank C neg fail
  refine ⟨hc, fun J => ?_⟩
  obtain ⟨B, hb⟩ := pencilGraphCritical hp range hd rank neg hc J
  exact ⟨B, hb, fun h => fail (returnFromPencilCritical hp range hd rank hc B hb
    (extendPencilCritical hp range hd rank hc B hb h))⟩

end BCHM.Comparison
end
end
