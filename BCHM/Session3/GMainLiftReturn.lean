module

import BCHM.Session3.AmpleModels
public import BCHM.Session2.ResolutionPencilAmple
public import BCHM.Session2.ResolutionPencilDlt
public import BCHM.Session2.ResolutionPencilField
public import BCHM.Session2.ResolutionPencilNormalization
public import BCHM.Session2.ResolutionPencilPatch
import BCHM.Session2.ResolutionLocalDlt
public import BCHM.Session3.GMainSides
import BCHM.Session3.LocalFlips
import BCHM.Session3.OpenDiscrepancy
import BCHM.Session4.DirAmple
import BCHM.Session4.FibreDimensions
import BCHM.Session5.Vertices
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NonemptyOpen
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport

/-! Dimension-indexed form of the descent in Session2.ResolutionPencilConclusion.
Use the normalized pencil comparison on each affine open of the
pencil base. Representatives from the original affine base arrange
compatibility of the powers lifted on all those charts. -/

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

omit [IsAlgClosed k] in
private theorem alongOpenStep (i : Y.S ⟶ X.S) [IsOpenImmersion i] {P : Prime Y}
    {Q : Prime X} (he : prime i P = Q) (hq : QCartier Q.divisor) :
    QCartier P.divisor := by
  obtain ⟨n,hn,hc⟩ := hq
  have hg := cartier i hc
  refine ⟨n,hn,?_⟩
  rwa [show divisor i (n • Q.divisor) = n • P.divisor by
    ext A; simp [← he,Prime.divisor,Finsupp.single_apply,(prime i).injective.eq_iff]] at hg


theorem generatedOfAmpleStep {π : Y.S ⟶ W.S} (hy : IsNormal Y.S)
    {L : Divisor Y} (hq : QCartier L) (ha : Ample π L) : SemiampleQ π L := by
  obtain ⟨m,hm,hma⟩ := Session3.Models.ampleMultiple (Session5.ratOfQC hq) ha
  obtain ⟨d,hd,hg⟩ := Directed.ample_multiple hy _ hma
  exact ⟨d*m,Nat.mul_pos hd hm,by simpa only [mul_smul] using hg⟩

namespace Data
variable (R : Data B)

omit [IsAlgClosed k] in
theorem stepFloorZero : R.M R.F = 0 := by
  let U : X.S.Opens := ⟨(support C.P)ᶜ,(Graphs.support_closed _).isOpen_compl⟩
  have he : EquationOn C.P U 1 := by
    refine ⟨one_ne_zero,fun P hP => ?_⟩
    have hz : C.P P = 0 := by_contra fun h => hP (Graphs.support_of_coeff h)
    simp [ord,hz]
  have h := (B.pull B.E).unique (he.pullCoeff B.r B.E
    (by rw [B.exceptional]; exact C.avoids.1)) D.dlt.1.2.1.1
  rw [← R.coeff _ _ R.floor]
  simpa [ord] using h

theorem stepOnPatch (hp : p.Prime) (range : InRange p X) (hb : B.Properties)
    (hf : QCartier R.F.divisor) (hg : G.Valid) (T : PencilModel B G) (ht : T.Compares)
    (s : Fin r → G.G.F) (hs : ∀ i, s i ≠ 0) (hsec : ∀ i, IsSection G.H ⊤ n (s i))
    (hgen : ∀ y, ∃ i, GeneratesAt G.H n (s i) y)
    (b : Fin r → W.F) (hb' : ∀ i, RestrictsFunction G.π (b i) (s i))
    (O : B.V.S.affineOpens) (ho : B.f.f B.E.val ∈ O.1)
    (j : V.S ⟶ B.V.S) [IsOpenImmersion j] (hr : Set.range j = (O.1 : Set B.V.S))
    (a : Modification Y V) (i : Y.S ⟶ R.Z.S) [IsOpenImmersion i] (hi : i ≫ R.Z.toSpec = Y.toSpec)
    (hy : IsNormal Y.S) (he : i ≫ R.a.f = a.f ≫ j) (hr' : Set.range i = R.a.f ⁻¹' Set.range j)
    (L : Prime Y) (hl : prime i L = R.F) (y : Y.S) (hyl : y ∈ L.locus) :
    At R.F R.M (fun l => R.π.pull (b l)) n (i y) := by
  have := dominant j
  have := dominant i
  let e := B.f.pull.symm.trans ((RingEquiv.ofBijective (dominantFunctionFieldMap j)
    (open_bijective j)).trans a.pull)
  have he' (c) : RestrictsFunction (a.f ≫ j) c (e (B.f.pull c)) := by
    simp only [e,RingEquiv.trans_apply,RingEquiv.symm_apply_apply,RingEquiv.ofBijective_apply]
    exact along (Adjunction.mapGeneric a) (restrictsDominant j _) (pullRes a _)
  have hq : QCartier (divisor i R.M) := by
    obtain ⟨d,hd,hc⟩ := R.qCartier
    refine ⟨d,hd,?_⟩
    rw [show d • divisor i R.M = divisor i (d • R.M) by ext; rfl]
    exact cartier i hc
  have hP (A : Prime B.Y) (Q : Prime Y) (eq : B.f.f A.val = j (a.f Q.val)) :
      B.P A = divisor i R.M Q := by
    apply R.coeff
    change B.f.f A.val = (i ≫ R.a.f) Q.val
    rw [he]
    exact eq
  have hL : B.f.f B.E.val = j (a.f L.val) := by
    rw [R.floor,← hl]
    change (i ≫ R.a.f) L.val = _
    rw [he]; rfl
  obtain ⟨Z,ν,l,H,hl',_,hcomm,hH,hH'⟩ := pencilTransform hb T ht O ho j
    (by infer_instance) hr a (Session3.Glue.small R.a a i j he R.small) hy e he'
    _ hq (Session3.Open.ample i j he hr' R.ample) hP L hL
  have := dominant l
  let t (d : Fin r) := dominantFunctionFieldMap l (T.R.ι (s d))
  have ht' (d) : t d ≠ 0 := (map_ne_zero _).mpr ((map_ne_zero _).mpr (hs d))
  have hress (d) : RestrictsFunction ν.ι (dominantFunctionFieldMap i (R.π.pull (b d))) (t d) := by
    have hsq : (ν.ι ≫ i) ≫ R.π.f = l ≫ T.R.π ≫ G.π := by
      change (ν.ι ≫ i) ≫ R.a.f ≫ B.s.f = _
      rw [Category.assoc,← Category.assoc i,he,Category.assoc,← T.comm,
        ← Category.assoc l,hcomm]
      simp only [Category.assoc]
    have hres := along (genericPoint_eq_of_isOpenImmersion l)
      (along T.R.dominant (hb' d) (T.R.pull _)) (restrictsDominant l _)
    rw [← hsq] at hres
    obtain ⟨u,hu,hu'⟩ := through hres
    rw [restrictUnique hu (pullRes R.π _)] at hu'
    obtain ⟨v,hv,hv'⟩ := through hu'
    rw [restrictUnique hv (restrictsDominant i _)] at hv'
    exact hv'
  have hsec' (d) : IsSection H ⊤ n (t d) ∧
      ∀ z, GeneratesAt G.H n (s d) (T.R.π (l z)) → GeneratesAt H n (t d) z := by
    obtain ⟨h₁,h₂⟩ := transferSections G.normal T.pol ((map_ne_zero _).mpr (hs d))
      (T.R.pull _) (hsec d)
    obtain ⟨h₃,h₄⟩ := transferSections T.R.normal hH (ht' d) (restrictsDominant l _) h₁
    exact ⟨h₃,fun z h => h₄ z (h₂ _ h)⟩
  obtain ⟨K,Θ,hθ,h1⟩ := R.boundary hp hb
  have hd : InRange p Y := by
    have := finiteTypeStructure R.Z
    have heq : topologicalKrullDim R.Z.S = topologicalKrullDim Y.S :=
      (topologicalKrullDim_eq_of_isOpen k R.Z.S R.Z.toSpec _ i.isOpenEmbedding.isOpen_range
        (Set.range_nonempty i)).trans i.isOpenEmbedding.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq.symm
    refine ⟨range.1,?_⟩
    rw [← heq,dimensionOfModification R.π,← dimensionOfModification D.f]
    exact range.2
  have hν := liftInTwo hp hd ν (CrossingLocal.dlt_on_open i hi hy hθ)
    (by rw [Session3.Open.coeff,hl];exact h1)
  rw [← hl]
  refine At.ofOpen i L y (At.ofChart hp hy ν hν (alongOpenStep i hl hf) (image ν)
    (by rw [Session3.Open.coeff,hl,R.stepFloorZero]) hH' t ht' hress (fun d => (hsec' d).1) ?_ y hyl)
  intro z
  obtain ⟨d,hd⟩ := hgen (T.R.π (l z))
  exact ⟨d,(hsec' d).2 z hd⟩

theorem stepGenerated (hp : p.Prime) (range : InRange p X) (hb : B.Properties)
    (hc : Retained C) (hf : QCartier R.F.divisor) (hg : G.Valid) (T : PencilModel B G)
    (ht : T.Compares) : GeneratedOn (J.m • R.M) R.F.locus := by
  have := D.affine
  obtain ⟨n,r,s,hn,_,hs,hsec,hgen⟩ := finiteSections G.π
    (generatedOfAmpleStep G.normal hg.2.1 hg.2.2.1)
  choose b hb' _hred using fun i => representative hc G hg (s i)
  apply patch (b := fun i => R.π.pull (b i)) R.normal R.qCartier R.stepFloorZero hn _ J.pos.1
  intro x hx
  obtain ⟨O,ha,hx',_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (R.a.f x))
  have hO : (O : Set B.V.S).Nonempty := ⟨_,hx'⟩
  let V := openPart B.V O hO
  let j : V.S ⟶ B.V.S := O.ι
  have hr : Set.range j = (O : Set B.V.S) := O.range_ι
  obtain ⟨Y,a,i,hi,hk,hy,he,hr'⟩ := Session3.Glue.base_open (T := V) R.a R.normal j rfl
  have hm : x ∈ Set.range i := by rw [hr',hr]; exact hx'
  have hs' := (specializes_iff_mem_closure.mpr hx).mem_open i.isOpenEmbedding.isOpen_range hm
  have ho : B.f.f B.E.val ∈ O := by rw [R.floor]; rw [hr',hr] at hs'; exact hs'
  obtain ⟨L,hl⟩ := prime_of_image i R.F hs'
  obtain ⟨y,rfl⟩ := hm
  have hyl : y ∈ L.locus := by
    rw [← hl] at hx
    exact specializes_iff_mem_closure.mp (i.isOpenEmbedding.isInducing.specializes_iff.mp
      (specializes_iff_mem_closure.mpr hx))
  exact R.stepOnPatch hp range hb hf hg T ht s hs hsec hgen b hb' ⟨O,ha⟩ ho j hr
    a i hk hy he hr' L hl y hyl

end Data

theorem returnPencilStep (hp : p.Prime) {d : ℕ} (ih : BCHM.Through.{u} p (d-1))
    (e : topologicalKrullDim X.S = d) (range : InRange p X) (hd : 3 ≤ topologicalKrullDim X.S)
    (rank : RankOne D.f.f) (hc : Retained C) (B : Pencil J) (hb : B.Properties)
    (h : FinitelyGeneratedOver B.f.f B.P) : HasFlip D := by
  obtain ⟨R⟩ := ampleModel B hb h
  obtain ⟨G,hg⟩ := PencilStepCore.validCut hp ih e range hd C hc
  obtain ⟨T,ht⟩ := pencilComparison hp range hd rank hc B hb G hg
  exact R.returnOfGenerated hp e ih range rank hb (fun hf => R.stepGenerated hp range hb hc hf hg T ht)

end BCHM.Comparison.PencilReturn
end
end
