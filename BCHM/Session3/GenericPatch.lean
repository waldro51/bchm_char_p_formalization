module
public import BCHM.Session3.GenericGood
public import BCHM.Session3.PencilPatch
import BCHM.Session3.OpenModel
import BCHM.Session3.FlipOpen
import BCHM.Session3.GMainHistory

/-! An affine pencil chart at the chosen generic failure. The projective
modification over an open of the coordinate graph is compactified only
to compare orders of the old rational functions. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.Reduction
open Session3 Session3.Zero Discard Session1 Session4
variable {k : Type u} [Field k] {X W U Y T : Variety k} {p n b : ℕ}
  {a : Modification X W} {D : Prime W} {F : Finset X.F}
  {R : CoordinateGraph a D F} {E : SlopeEquations a D F}

theorem Window.fails_at {c : Modification Y T} {K B : Divisor Y}
    (J : Window c K B) (hf : QFactorial Y) :
    FailsAt J.b (Open.divisor J.i K) (Open.divisor J.i B) J.x := by
  intro V hv h
  exact J.fail (J.j ''ᵁ V) ⟨J.x,hv,rfl⟩ (Open.flip_image c J.b J.i J.j J.hi J.hj J.comm
    J.image ((Open.proper J.i).mpr ⟨realCartierOfFactorial hf _,fun _ => rfl⟩)
      ((Open.proper J.i).mpr ⟨realCartierOfFactorial hf _,fun _ => rfl⟩) h)

structure OverGenericPoint (R : CoordinateGraph a D F) (E : SlopeEquations a D F)
    (g : W.S ⟶ U.S) (c : Modification Y T) (K B : Divisor Y) where
  patch : Patch R E c B
  overK : patch.r ≫ W.toSpec = T.toSpec
  x : T.S
  horizontal : g (patch.r x) = genericPoint U.S
  fail : FailsAt c K B x

variable [IsAlgClosed k] [CharP k p]

/-- Retain the given failure when passing to the affine chart. -/
theorem initial_over (hp : p.Prime) (hzero : ZeroFloorInput k p n) (E : SlopeEquations a D F)
    (g : W.S ⟶ U.S) (hg : g ≫ U.toSpec = W.toSpec)
    (hu : Regular U) (hdim : topologicalKrullDim U.S = b) (hi : LargerBases k n b)
    (z : W.S) (hzg : g z = genericPoint U.S)
    (s : Stage R.Z)
    (hfloor : ∀ P : Prime s.X, s.π P.val ∈ support R.H → s.B P = 1)
    (hred : ∀ P : Prime s.X, s.B P ≠ 1 → Order.coheight (R.b.f (s.π P.val)) = 1)
    (A : History R.b.f z p n s) (Q : GraphFailure A.T.stage) (hr : RationalDiv A.T.stage.B)
    (y : Q.T.S) (hy : FailsAt Q.f A.T.stage.K A.T.stage.B y)
    (heq : R.b.f (A.j (Q.q y)) = z) :
    ∃ J : Window Q.f A.T.stage.K A.T.stage.B,
      Data p J.b (Open.divisor J.i A.T.stage.K) (Open.divisor J.i A.T.stage.B) ∧
      Nonempty (OverGenericPoint R E g J.b (Open.divisor J.i A.T.stage.K)
        (Open.divisor J.i A.T.stage.B)) ∧
      (∃ P : Prime J.Y, Open.divisor J.i A.T.stage.B P = 1) ∧
      ∀ P : Prime J.Y, Open.divisor J.i A.T.stage.B P = 1 → Ample J.b.f (-P.divisor) := by
  obtain ⟨O,hO,havoid,hneg⟩ := A.clear_at hp hzero g hg hzg hu hdim hi R.b.projective
    R.H R.ample.1 R.effective hfloor Q hr y hy heq
  let r := Q.q ≫ A.j ≫ R.b.f
  obtain ⟨V,t,m,hV,ht,ht0,hm,ho⟩ := E.local_eq (r y)
  obtain ⟨J,hj',hj⟩ := window Q.contraction y hy (O ⊓ r ⁻¹ᵁ V) ⟨hO,hV⟩
  have d : Data p Q.f A.T.stage.K A.T.stage.B :=
    ⟨A.range,A.T.fac,Q.small,Q.contraction,Q.rank,A.T.stage.pair,hr,Q.negative⟩
  have hmem (w : J.Y.S) : Q.f.f (J.i w) ∈ O ⊓ r ⁻¹ᵁ V :=
    hj (show J.i w ∈ Q.f.f ⁻¹' Set.range J.j by rw [← J.image]; exact Set.mem_range_self _)
  obtain ⟨c,hc⟩ := A.T.modification A.b A.base_map
  change c.f = A.T.stage.π at hc
  have := A.openImage
  obtain ⟨Z,d',i,hZ,hopen,hd'⟩ := Open.extend A.j A.overK c A.T.stage.pair.1.2.1.1
  have hbase : i ≫ Z.toSpec = A.T.stage.X.toSpec := by
    rw [← d'.projective.2,← Category.assoc,hd',Category.assoc,A.overK,c.projective.2]
  have e (x : A.T.stage.X.S) : d'.f (i x) = A.j (A.T.stage.π x) := by
    rw [← hc]
    exact congrArg (fun q : A.T.stage.X.S ⟶ R.Z.S => q x) hd'
  have hpatch : ∃ C : Patch R E J.b (Open.divisor J.i A.T.stage.B), C.r = J.j ≫ r := by
    refine ⟨⟨Z,hZ,d',J.i ≫ i,inferInstance,by rw [Category.assoc,hbase,J.hi],
      J.j ≫ r,?_,?_,?_,V,t,m,ht,ht0,hm,?_,ho⟩,rfl⟩
    · change (J.i ≫ i) ≫ d'.f ≫ R.b.f = J.b.f ≫ J.j ≫ Q.q ≫ A.j ≫ R.b.f
      rw [Category.assoc,← Category.assoc i,hd',hc,← Q.overBase,Category.assoc Q.f.f,
        Category.assoc Q.f.f,Category.assoc Q.q,← Category.assoc J.i,J.comm,Category.assoc]
    · intro P hP
      obtain ⟨P',hπ,hB,_⟩ := A.prime (Open.prime J.i P)
      change Order.coheight (R.b.f (d'.f (i (J.i P.val)))) = 1
      rw [e]
      change Order.coheight (R.b.f (A.j (A.T.stage.π (Open.prime J.i P).val))) = 1
      rw [hπ]
      exact hred _ (fun h => hP (hB.trans h))
    · intro w
      change d'.f (i (J.i w)) ∉ _
      rw [e,← Q.overBase]
      exact havoid _ (hmem w).1
    · intro w
      change R.b.f (d'.f (i (J.i w))) ∈ _
      rw [e,← Q.overBase]
      exact (hmem w).2
  obtain ⟨C,hC⟩ := hpatch
  refine ⟨J,J.restrict d,⟨⟨C,?_,J.x,?_,J.fails_at A.T.fac⟩⟩,?_,
    fun P h => J.anti P (hneg _ (hmem P.val).1 h)⟩
  · rw [hC,Category.assoc]
    unfold r
    rw [Category.assoc,Category.assoc,R.b.projective.2,A.overK,Q.proj.2,J.hj]
  · rw [hC,Scheme.Hom.comp_apply,hj']
    exact (congrArg g heq).trans hzg
  · obtain ⟨S,hS,hs⟩ := Q.crosses
    obtain ⟨P,hP⟩ := J.survives d S (Q.anti S hs)
    exact ⟨P,(congrArg A.T.stage.B hP).trans hS⟩

end BCHM.Graphs.Reduction
end
