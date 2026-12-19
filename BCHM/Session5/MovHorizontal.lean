module

public import BCHM.Session5.MovConcavity
public import BCHM.Session5.MovGeneral
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Stability

/-! Lifting null curves once a multisection through a given point is chosen. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical Topology
universe u
namespace BCHM.NV
open Session1
variable {k : Type u} [Field k] {X W U Z : Variety k}
variable {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S} {P : LimitProblem π ζ}

theorem NullFamily.through [Uncountable k] {G : ℕ → Polarized ζ} (h : NullFamily G) :
    VeryGeneral Z fun z => ∃ C : Curve Z, Meets C z ∧ NullCurve G C := by
  obtain ⟨B,T,g,h,β,hg,-,hK,-,hd,hv⟩ := h
  have hT := hv.pull g hg.2 (show DenseRange g from ?_)
  · apply (hT.push h hK hd).imp
    rintro z ⟨x,_,rfl,C,j,he,hf,hc⟩
    obtain ⟨y,hy⟩ := show x ∈ Set.range j from he.symm ▸ (show x ∈ g ⁻¹' {g x} from rfl)
    exact ⟨C,⟨y,by rw [← hf,Scheme.Hom.comp_apply,hy]⟩,hc⟩
  · have := isProper_of_isProjectiveMorphism g hg.1
    have hc := g.isClosedMap _ isClosed_univ
    rw [Set.image_univ] at hc
    by_contra hn
    have hne : (Set.range g)ᶜ.Nonempty := Set.nonempty_compl.mpr <| by
      intro e
      exact hn (by rw [DenseRange,e]; exact dense_univ)
    obtain ⟨D,hD,hu⟩ := hv
    obtain ⟨y,hy,hc,hm⟩ := NR.avoidClosed D hD ⟨_,hc.isOpen_compl⟩ hne
    obtain ⟨C,j,he,_,_⟩ := hu y hc hm
    exact hy ⟨j (genericPoint C.T.S),he.le (Set.mem_range_self _)⟩

theorem horizontalFrame [IsAlgClosed k] (S : MovingSequence P) (i : ℕ) :
    VeryGeneral X fun x => ∀ A : Curve X, Meets A x → A.Vertical π →
      ∀ C : Curve Z, ∀ g : A.T.S ⟶ C.T.S, g ≫ C.f = A.f ≫ P.f → Function.Surjective g →
      ∀ (d : ℕ) (e : C.T.F →+* A.T.F),
        A.T.S.fromSpecStalk (genericPoint A.T.S) ≫ g =
          Spec.map (CommRingCat.ofHom e) ≫ C.T.S.fromSpecStalk (genericPoint C.T.S) →
        (letI := e.toAlgebra; Module.finrank C.T.F A.T.F = d) →
        ∀ y : ℝ, GraphDegree (S.G i) C y → GraphDegree (S.total i) A (d*y) := by
  obtain ⟨j,_,R,c,r,-,hj,hfr,hr,hb⟩ := S.map i
  let a := (S.T i).φ.a
  let q := chainMod c a
  have := isProper_of_isProjectiveMorphism a.f a.projective.1
  have := isProper_of_isProjectiveMorphism q.f q.projective.1
  obtain ⟨O,ho,hi⟩ := isoOpenOfBirational a.f a.birational
  obtain ⟨V,hv,hq⟩ := isoOpenOfBirational q.f q.birational
  apply VeryGeneral.ofOpenCurve _ (O ⊓ V) (nonempty_preirreducible_inter O.isOpen V.isOpen ho hv)
  rintro A ⟨hO,hV⟩ hA C g hg hs d e he hd y ⟨l,hl,D,hD,rfl⟩
  obtain ⟨u,hu⟩ := liftCurveOverOpen A q.f V hV
  have hlu : Lifts (S.total i).toMapGraph A (u ≫ c.f) :=
    ⟨(Category.assoc _ _ _).trans hu,O,hO,hi⟩
  have hk : g ≫ C.T.toSpec = A.T.toSpec := by
    rw [← C.overK,← Category.assoc,hg,Category.assoc,P.contraction.1.2,A.overK]
  have hc : (l ≫ (S.G i).b) ≫ (S.G i).Y.toSpec = C.T.toSpec := by
    rw [← (S.G i).projective.2, Category.assoc, ← Category.assoc (S.G i).b, (S.G i).compatible,
      Category.assoc (S.G i).a.f, P.base.2, ← Category.assoc, hl.1, C.overK]
  have hj' : j.hom ≫ (S.T i).C.toSpec = (S.G i).Y.toSpec := by
    rw [← (S.T i).projective.2,← Category.assoc,hj,(S.G i).projective.2]
  have hf : (g ≫ l ≫ (S.G i).b) ≫ (S.G i).Y.toSpec = A.T.toSpec :=
    by rw [Category.assoc,hc,hk]
  have hn : ∃ x y, (g ≫ C.f) x ≠ (g ≫ C.f) y := by
    obtain ⟨x,y,hne⟩ := C.nonconstant
    obtain ⟨x,rfl⟩ := hs x
    obtain ⟨y,rfl⟩ := hs y
    exact ⟨x,y,hne⟩
  let C' : Curve Z := ⟨A.T,A.normal,A.dim,A.proper,g ≫ C.f,
    by rw [Category.assoc,C.overK,hk],hn⟩
  have hl' : Lifts (S.G i).toMapGraph C' (g ≫ l) := by
    obtain ⟨he,O,ho,hi⟩ := hl
    refine ⟨(Category.assoc _ _ _).trans (congrArg (fun m => g ≫ m) he),O,?_,hi⟩
    obtain ⟨x,hx⟩ := hs (genericPoint C.T.S)
    exact ((genericPoint_specializes x).map (g ≫ C.f).continuous).mem_open O.isOpen
      (show C.f (g x) ∈ O from hx.symm ▸ ho)
  have hlr : u ≫ r = g ≫ l := by
    refine Lifts.unique ⟨?_,hl'.2⟩ hl'
    change (u ≫ r) ≫ (S.G i).a.f = g ≫ C.f
    rw [Category.assoc,hr,← Category.assoc c.f,← Category.assoc u, hg]
    exact congrArg (fun m => m ≫ P.f) hu
  have : IsIso ((S.total i).a.f ∣_ O) := hi
  obtain ⟨v,⟨l',hl'',B,hB,rfl⟩,_⟩ := graphHasDegree P.projective (S.total i) A hA O hO

  have hK : (l' ≫ (S.total i).b) ≫ (S.total i).Y.toSpec = A.T.toSpec := by
    rw [← (S.total i).projective.2, Category.assoc, ← Category.assoc (S.total i).b,
      (S.total i).compatible,Category.assoc (S.total i).a.f, P.projective.2, ← Category.assoc,
      hl''.1, A.overK]
  refine ⟨l',hl'',B,hB,?_⟩
  rw [← mapDegEval P.normal (S.total i).normalY A hK hB,
    ← mapDegEval P.contraction.2.1 (S.G i).normalY C hc hD,
    ← mapDegCover P.normal P.contraction.2.1 (S.G i).normalY A C hc hk hs d e he hd
      (ampleReal (S.G i).ample),
    mapDegRestriction P.normal (S.G i).normalY (S.T i).stein.2.1 A hf hj' hfr,
    hl''.unique hlu]
  change mapDeg A ((u ≫ c.f) ≫ (S.T i).φ.b.f ≫ (S.T i).g) (S.T i).L = _
  rw [Category.assoc,← hb,← Category.assoc u,hlr]
  simp only [Category.assoc]

theorem horizontalNullLift [IsAlgClosed k] (S : MovingSequence P) :
    VeryGeneral X fun x => ∀ A : Curve X, Meets A x → ∀ C : Curve Z,
      NullCurve S.G C → ∀ g : A.T.S ⟶ C.T.S, AlgebraicGeometry.IsFinite g →
        Function.Surjective g → g ≫ C.f = A.f ≫ P.f → NullCurve S.total A := by
  apply (VeryGeneral.forallNat _ (horizontalFrame S)).imp
  rintro x hx A hA C ⟨hv,y,hy,ht⟩ g hg hs he
  have ha : A.Vertical π := by
    intro a b
    rw [← P.comp]
    change ζ ((A.f ≫ P.f) a) = ζ ((A.f ≫ P.f) b)
    rw [← he]
    exact hv _ _
  obtain ⟨d,e,-,hd,he'⟩ := coverDegree g hs
  exact ⟨ha,fun i => d * y i,fun i => hx i A hA ha C g he hs d e hd he' _ (hy i),
    by simpa using ht.const_mul (d : ℝ)⟩

end BCHM.NV
