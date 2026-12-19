module
public import BCHM.Session3.GraphClean
public import BCHM.Session3.GraphSingle
import BCHM.Session3.GStepsSupport
import BCHM.Session2.ResolutionProduct
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! On the open where the distinguished graph coordinate is nonzero, every
prescribed function is regular on all higher models. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
open Session3.Open Session3.Glue Session3.Zero
variable {k : Type u} [Field k] {X W Y M V : Variety k}
  {a : Modification X W} {D : Prime W} {F : Finset X.F}
  {R : CoordinateGraph a D F}

theorem CoordinateGraph.regular_away (R : CoordinateGraph a D F)
    (d : Modification M R.Z) (E : Prime M) (h : d.f E.val ∉ support R.H) :
    ∀ t ∈ F, 0 ≤ ord E ((Resolution.compose R.b d).pull (a.pull.symm t)) := by
  intro t ht
  let f := R.b.pull (a.pull.symm t)
  let U : R.Z.S.Opens := ⟨(support R.H)ᶜ,(support_closed _).isOpen_compl⟩
  have hreg (Q : Prime R.Z) (hq : Q.val ∈ U) : 0 ≤ ord Q f := by
    have hz : R.H Q = 0 := by_contra fun e => hq (support_of_coeff e)
    rcases R.sections t (R.contains ht) with he|he
    · change f = 0 at he
      simp [he,ord]
    simpa [hz,f] using he Q trivial
  obtain ⟨s,hs⟩ := pullRegularGerm d R.normal U E.val h f hreg
  rw [← R.b.pull_comp d (Resolution.compose R.b d) rfl]
  change 0 ≤ ord E (d.pull f)
  rw [← hs]
  by_cases hz : s = 0
  · simp [hz,ord]
  exact Scheme.ord_algebraMap_nonneg hz

theorem CoordinateGraph.not_pole (R : CoordinateGraph a D F)
    (hw : IsNormal W.S) (d : Modification M R.Z)
    (y : M.S) (h : d.f y ∉ support R.H) : (Resolution.compose R.b d).f y ≠ D.val := by
  intro e
  change R.b.f (d.f y) = D.val at e
  have ht := Resolution.coheight_one R.b hw (d.f y) (by rw [e]; exact D.property)
  exact h (support_of_coeff (R.pole ⟨_,ht⟩ e).ne')

variable [IsAlgClosed k] {p : ℕ} [CharP k p]

theorem MissingGraph.clear (hp : p.Prime) (hz : ZeroFloorInput k p (topologicalKrullDim W.S)) (M : MissingGraph R p) :
    ∃ (x : M.f.T.S) (U : M.f.T.S.Opens), FailsAt M.f.f M.s.K M.s.B x ∧ x ∈ U ∧
      (∀ y ∈ U, M.f.q y ∉ support R.H) ∧
      ∀ Q : Prime M.s.X, M.f.f.f Q.val ∈ U → M.s.B Q = 1 →
        Ample M.f.f.f (-Q.divisor) := by
  obtain ⟨x,U,hx,hu,hH,hn⟩ := M.clean hp hz
  refine ⟨x,U,hx,hu,fun y hy he => ?_,hn⟩
  obtain ⟨z,rfl⟩ := Resolution.surjective M.f.f y
  have hmem : z ∈ support M.H := by
    rw [pull_support_eq R.normal M.s.pair.1.2.1.1 ⟨1,one_pos,by simpa using R.ample.1⟩
      R.effective M.pull]
    change M.d.f z ∈ support R.H
    rw [M.overBase,← M.f.overBase]
    exact he
  obtain ⟨Q,hQ,hz⟩ := Set.mem_iUnion₂.mp hmem
  have hsp := (specializes_iff_mem_closure.mpr hz).map M.f.f.f.continuous
  exact Finsupp.mem_support_iff.mp hQ (hH Q (hsp.mem_open U.isOpen hy))

/-- A final affine pencil chart over the original graph. Only the
distinguished prime may still be exceptional over the old base. -/
structure SingleFloor (R : CoordinateGraph a D F) (E : SlopeEquations a D F) where
  Y : Variety k
  V : Variety k
  b : Modification Y V
  affine : IsAffine V.S
  small : Small b
  contraction : Contraction b.f
  rank : RankOne b.f
  fac : QFactorial Y
  K : Divisor Y
  P : Prime Y
  plt : Plt K P.divisor
  neg : Ample b.f (-P.divisor)
  missing : ∀ G : Divisor V, PushesTo b P.divisor G → ¬Model G
  M : Variety k
  normal : IsNormal M.S
  d : Modification M R.Z
  i : Y.S ⟶ M.S
  immersion : IsOpenImmersion i
  overBase : i ≫ M.toSpec = Y.toSpec
  r : V.S ⟶ W.S
  dominant : IsDominant r
  comm : i ≫ (Resolution.compose R.b d).f = b.f ≫ r
  ordinary : ∀ Q : Prime Y, Q ≠ P →
    Order.coheight ((Resolution.compose R.b d).f (i Q.val)) = 1
  clear : ∀ y : Y.S, d.f (i y) ∉ support R.H
  patch : ∃ (U : W.S.Opens) (t : X.F) (n : ℕ), t ∈ F ∧ t ≠ 0 ∧ 0 < n ∧
    (∀ Q : Prime Y, (Resolution.compose R.b d).f (i Q.val) ∈ U) ∧
    ∀ Q : Prime W, Q ≠ D → Q.val ∈ U → (ord Q (a.pull.symm t) : ℝ) = (n:ℝ)*E.Θ Q

theorem SingleFloor.transition {E : SlopeEquations a D F} (C : SingleFloor R E)
    {S : Prime X} {K B : Divisor X} (hw : IsAffine W.S) (ha : NegativeFloor a K S B)
    (he : a.f S.val = D.val) (hdesc : ∀ P, QCartier P → NumEq a.f P 0 → Descends a.f P) :
    ∃ Z : Chart X, Z.Failed ∧ (F : Set X.F) ⊆ Z.A ∧
      ∃ s ∈ Complement a D, s ≠ 0 ∧ s ∈ Z.A ∧ s⁻¹ ∈ Z.A ∧
        Z.C = Invert (Complement a D) s := by
  have := C.immersion
  have := C.dominant
  have hn := ha.2.2.2.2.2.2.1.2.1
  have ho (Q : Prime C.Y) := R.not_pole hn C.d (C.i Q.val) (C.clear _)
  have hg (t : X.F) (ht : t ∈ F) (Q : Prime C.Y) :=
    R.regular_away C.d (prime C.i Q) (C.clear Q.val) t ht
  obtain ⟨U,t,n,ht,ht0,hn',hu,ht'⟩ := C.patch
  obtain ⟨q,hq⟩ := E.bare (Resolution.compose R.b C.d) C.normal C.i C.overBase C.plt.1.2.1.1
    C.plt.1.2.1.2.1 C.P C.ordinary ho hu t ht0 n hn' ht' (hg t ht C.P)
  have hb := hq.negative C.b C.fac C.plt C.small C.contraction C.rank C.neg
  obtain ⟨Z,x,r,hr,hx,hord,hf,hr'⟩ := single_chart hn a D F C.b C.affine C.K C.P q hq hb
    C.missing C.r _ C.normal C.i C.overBase C.comm C.ordinary ho hg
  obtain ⟨Y,hY,hA,h⟩ := hord.transition hw ha he hdesc x hx r hr'
  exact ⟨Y,hY,hf.trans hA,h⟩

end BCHM.Graphs
end
