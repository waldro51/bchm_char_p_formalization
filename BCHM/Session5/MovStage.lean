module

public import BCHM.Session5.MovMulti
public import BCHM.Session5.MovCovers
public import BCHM.Session5.MovCompare

/-! A common normal model for comparing moving degrees upstairs and downstairs. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV
open Session1
variable {k : Type u} [Field k] {X W U Z : Variety k}
variable {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S} {P : LimitProblem π ζ}

/-- The induced map of ample models together with the two transformed
divisors on a common refinement. -/
structure ComparisonStage {t : ℝ} (T : PositivePart P t) (G : Polarized ζ)
    (a : Modification W X) where
  b : Modification W T.φ.Y
  c : Modification W T.φ.W
  «over» : c.f ≫ T.φ.a.f = a.f ∧ c.f ≫ T.φ.b.f = b.f
  j : G.Y.S ≅ T.C.S
  base : j.hom ≫ T.b = G.ρ
  frame : Restricts j.hom T.L G.L
  r : W.S ⟶ G.W.S
  source : r ≫ G.a.f = a.f ≫ P.f
  target : r ≫ G.b ≫ j.hom = b.f ≫ T.g
  D : Divisor W
  H : Divisor W
  pulls : PullsTo b T.D D ∧ PullsTo b T.H H
  realD : RCartier D
  realH : RCartier H

namespace ComparisonStage
variable {t : ℝ} {T : PositivePart P t} {G : Polarized ζ} {a : Modification W X}

theorem existsRefining (h : Induced T G) :
    ∃ (R : Variety k) (d : Modification R X),
      ∀ (W : Variety k) (a : Modification W X) (u : Modification W R),
        IsNormal W.S → u.f ≫ d.f = a.f → Nonempty (ComparisonStage T G a) := by
  obtain ⟨j,_,R,c,r,-,hb,hf,hs,ht⟩ := h
  refine ⟨R,chainMod c T.φ.a,fun W a u hw ha => ?_⟩
  let v := chainMod u c
  let b := chainMod v T.φ.b
  obtain ⟨D,hd,hD,-⟩ := pullbackExists T.φ.normal hw b T.D (realCartierOfFactorial T.model.1 _)
  obtain ⟨H,hh,hH,-⟩ := pullbackExists T.φ.normal hw b T.H (realCartierOfFactorial T.model.1 _)
  have hv : v.f ≫ T.φ.a.f = a.f := (Category.assoc _ _ _).trans ha
  refine ⟨⟨b,v,⟨hv,rfl⟩,j,hb,hf,u.f ≫ r,?_,?_,D,H,⟨hd,hh⟩,hD,hH⟩⟩
  · rw [Category.assoc,hs,← Category.assoc c.f,← Category.assoc]
    exact congrArg (fun m => m ≫ P.f) ha
  · rw [Category.assoc,ht]
    change _ = ((u.f ≫ c.f) ≫ T.φ.b.f) ≫ T.g
    simp only [Category.assoc]

theorem triple (S : MovingSequence P) (i j l : ℕ) :
    ∃ (W : Variety k) (a : Modification W X), IsNormal W.S ∧
      Nonempty (ComparisonStage (S.T i) (S.G i) a) ∧
      Nonempty (ComparisonStage (S.T j) (S.G j) a) ∧
      Nonempty (ComparisonStage (S.T l) (S.G l) a) := by
  obtain ⟨R,d,h₁⟩ := existsRefining (S.map i)
  obtain ⟨R',d',h₂⟩ := existsRefining (S.map j)
  obtain ⟨R'',d'',h₃⟩ := existsRefining (S.map l)
  obtain ⟨V,p,q,-,he⟩ := commonModel P.normal d d'
  obtain ⟨W,u,v,hw,he'⟩ := commonModel P.normal (chainMod p d) d''
  let a := chainMod u (chainMod p d)
  refine ⟨W,a,hw,h₁ W a (chainMod u p) hw (Category.assoc _ _ _),
    h₂ W a (chainMod u q) hw ?_,h₃ W a v hw he'.symm⟩
  change (u.f ≫ q.f) ≫ d'.f = u.f ≫ p.f ≫ d.f
  rw [Category.assoc, he]

def part (R : ComparisonStage T G a) := R.D + t • R.H

theorem realPart (R : ComparisonStage T G a) : RCartier R.part :=
  realAdd R.realD (realSmul R.realH t)

theorem compatible (R : ComparisonStage T G a) :
    R.b.f ≫ T.φ.ρ = a.f ≫ π := refinementOverBase T.φ a R.b R.c R.over

theorem bound [IsAlgClosed k] (hw : IsNormal W.S) (R : ComparisonStage T G a)
    {s : ℝ} {T' : PositivePart P s} {G' : Polarized ζ} (R' : ComparisonStage T' G' a) :
    R.part ≤ R'.D + t • R'.H :=
  perturbationComparison P T' T a R'.b R.b hw R'.c R.c R'.over R.over
    (pullbackExists P.normal hw a P.H (realCartierOfFactorial P.qfact _)).choose_spec.1
    R'.pulls R.pulls

theorem liftEq (R : ComparisonStage T G a) (A : Curve W) (C : Curve Z)
    {l : C.T.S ⟶ G.W.S} (hl : Lifts G.toMapGraph C l)
    {g : A.T.S ⟶ C.T.S} (hg : g ≫ C.f = A.f ≫ a.f ≫ P.f) (hs : Function.Surjective g) :
    A.f ≫ R.r = g ≫ l := by
  have hk : g ≫ C.T.toSpec = A.T.toSpec := by
    rw [← C.overK,← Category.assoc,hg,Category.assoc,Category.assoc,P.contraction.1.2,
      a.projective.2,A.overK]
  have hn : ∃ x y, (g ≫ C.f) x ≠ (g ≫ C.f) y := by
    obtain ⟨x,y,hne⟩ := C.nonconstant
    obtain ⟨x,rfl⟩ := hs x
    obtain ⟨y,rfl⟩ := hs y
    exact ⟨x,y,hne⟩
  let C' : Curve Z := ⟨A.T,A.normal,A.dim,A.proper,g ≫ C.f,
    by rw [Category.assoc,C.overK,hk],hn⟩
  obtain ⟨he,O,ho,hi⟩ := hl
  have ho' : C'.f (genericPoint C'.T.S) ∈ O := by
    obtain ⟨x,hx⟩ := hs (genericPoint C.T.S)
    exact ((genericPoint_specializes x).map (g ≫ C.f).continuous).mem_open O.isOpen
      (show C.f (g x) ∈ O from hx.symm ▸ ho)
  have hl' : Lifts G.toMapGraph C' (g ≫ l) :=
    ⟨(Category.assoc _ _ _).trans (congrArg (fun m => g ≫ m) he),O,ho',hi⟩
  refine Lifts.unique ?_ hl'
  exact ⟨(Category.assoc _ _ _).trans ((congrArg (fun m => A.f ≫ m) R.source).trans hg.symm),
    O,ho',hi⟩

/-- The degree of the moving part on the lifted curve is the full
cover degree times the degree computed on the base graph. -/
theorem eval [IsAlgClosed k] (hw : IsNormal W.S) (R : ComparisonStage T G a)
    (A : Curve W) (C : Curve Z) {g : A.T.S ⟶ C.T.S}
    (hg : g ≫ C.f = A.f ≫ a.f ≫ P.f) (hs : Function.Surjective g)
    (d : ℕ) (e : C.T.F →+* A.T.F)
    (he : A.T.S.fromSpecStalk (genericPoint A.T.S) ≫ g =
      Spec.map (CommRingCat.ofHom e) ≫ C.T.S.fromSpecStalk (genericPoint C.T.S))
    (hd : letI := e.toAlgebra; Module.finrank C.T.F A.T.F = d)
    {y : ℝ} (hy : GraphDegree G C y) : degree A R.part = (d : ℝ) * y := by
  obtain ⟨l,hl,B,hB,rfl⟩ := hy
  have hk : g ≫ C.T.toSpec = A.T.toSpec := by
    rw [← C.overK,← Category.assoc,hg,Category.assoc,Category.assoc,P.contraction.1.2,
      a.projective.2,A.overK]
  have hb : (l ≫ G.b) ≫ G.Y.toSpec = C.T.toSpec := by
    rw [← G.projective.2, Category.assoc, ← Category.assoc G.b, G.compatible,
      Category.assoc G.a.f, P.base.2, ← Category.assoc, hl.1, C.overK]
  have hu : R.j.hom ≫ T.C.toSpec = G.Y.toSpec := by
    rw [← T.projective.2,← Category.assoc,R.base,G.projective.2]
  have hq : (A.f ≫ R.b.f) ≫ T.φ.Y.toSpec = A.T.toSpec := by
    rw [Category.assoc,R.b.projective.2,A.overK]
  have hf : (g ≫ l ≫ G.b) ≫ G.Y.toSpec = A.T.toSpec := by rw [Category.assoc,hb,hk]
  change mapDeg A A.f (R.D + t • R.H) = _
  rw [mapDegPull hw hw T.φ.normal A A.overK T.neg.1.1
      (pullbackLinear R.b _ _ _ _ R.pulls.1 R.pulls.2 t),
    mapDegRestriction hw T.φ.normal T.stein.2.1 A hq T.stein.1.2 T.pull,
    ← mapDegEval P.contraction.2.1 G.normalY C hb hB,
    ← mapDegCover hw P.contraction.2.1 G.normalY A C hb hk hs d e he hd (ampleReal G.ample),
    mapDegRestriction hw G.normalY T.stein.2.1 A hf hu R.frame]
  rw [Category.assoc,← R.target,← Category.assoc A.f,R.liftEq A C hl hg hs]
  simp only [Category.assoc]

end ComparisonStage
end BCHM.NV
