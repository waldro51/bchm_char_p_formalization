module
public import BCHM.Session3.GenericSaved
public import BCHM.Session3.GenericReduction
public import BCHM.Session3.GMainRemembered
import BCHM.Session3.GraphSingle
import BCHM.Session3.GraphAvoid
import BCHM.Session3.GraphCut
import BCHM.Session3.SpreadGeometry
import BCHM.Session3.ZeroSlopes
import BCHM.Session4.ExDimension
import BCHM.Session5.Vertices
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport

/-! A principal restriction of a bare failure still has a failure
over the generic point. The second unmarked graph construction therefore
gives a prime of the new complement avoiding nonzero base elements. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Graphs.Generic
open Session3 Session3.Zero Comparison Reduction CoordinateGraph.MarkedOpen
variable {k : Type u} [Field k] [IsAlgClosed k] {T X W U : Variety k}
    {Z Y : Chart T} {F : Finset Z.Y.F} {G : CoordinateGraph Z.a Z.D F}
    {M : Marks Z} {I : Finset T.F} {t : ℚ} {m : ℕ} {f : Fin m → T.F} {p b n : ℕ}
    {E : SlopeEquations Z.a Z.D F} {a : Modification X W} {K B : Divisor X} {P : Prime X}
    {A : Subring T.F}

variable [IsAffine U.S] [CharP k p]

private theorem pull_app_pair {Y V W U : Scheme.{u}}
    [IsIntegral Y] [IsIntegral V] [IsIntegral W]
    (j : Y ⟶ V) [IsDominant j] (r : V ⟶ W) [IsDominant r]
    (g : W ⟶ U) (y : Y) (t : Γ(U,⊤)) :
    dominantFunctionFieldMap j (dominantFunctionFieldMap r (W.germToFunctionField ⊤ (g.appTop t))) =
      Y.germToFunctionField ⊤ ((j ≫ r ≫ g).appTop t) := by
  have step {X Z : Scheme.{u}} [IsIntegral X] [IsIntegral Z] (i : X ⟶ Z) [IsDominant i]
      (x : X) (b : Γ(Z,⊤)) :
      dominantFunctionFieldMap i (Z.germToFunctionField ⊤ b) =
        X.germToFunctionField ⊤ (i.appTop b) := by
    rw [← Z.algebraMap_germ_eq_germToFunctionField (Opens.mem_top (i x)),
      dominant_stalk,i.germ_stalkMap_apply]
    exact X.algebraMap_germ_eq_germToFunctionField (Opens.mem_top x) _
  rw [step r (j y),step j y]
  rfl

theorem retained_above (H : Above U A Z) (D : ReductionData k p n)
    (hp : p.Prime) (hd : InRange p T) (hu : Regular U)
    (dim : ∀ Y : Graphs.Chart T, topologicalKrullDim Y.Y.S = topologicalKrullDim T.S)
    (hn : topologicalKrullDim T.S = n) (hb : topologicalKrullDim U.S = b)
    (hi : LargerBases k n b)
    (V Y : Graphs.Chart Z.Y) (x : V.W.S)
    (r : V.W.S ⟶ Z.W.S) [IsDominant r]
    (hr : r ≫ Z.W.toSpec = V.W.toSpec)
    (hx : H.g (r x) = genericPoint U.S)
    (hfield : ∀ t, V.a.pull.symm (V.ι (Z.a.pull t)) = dominantFunctionFieldMap r t)
    (hres : V.Retains Y x) :
    ∃ X : Chart T, X.base = reindex Z.base Y ∧ Tree.Live (LiveOver U A) X := by
  obtain ⟨j,hj,y,hk,hy,hfail,he⟩ := hres
  let C := reindex Z.base Y
  let g := j ≫ r ≫ H.g
  have hg : g ≫ U.toSpec = C.W.toSpec := by
    unfold g
    rw [Category.assoc,Category.assoc,H.overK,hr,hk]
    rfl
  have hgy : g y = genericPoint U.S := by
    simp only [g,Scheme.Hom.comp_apply,hy,hx]
  have hgd : DenseRange g := by
    intro z
    exact closure_mono (show {genericPoint U.S} ⊆ Set.range g from
      Set.singleton_subset_iff.mpr ⟨y,hgy⟩)
      (specializes_iff_mem_closure.mp (genericPoint_specializes z))
  have := Open.dominant j
  have hA : (A : Set T.F) = Set.range fun t : Γ(U.S,⊤) =>
      C.ι.symm (C.a.pull (C.W.S.germToFunctionField ⊤ (g.appTop t))) := by
    rw [H.coords]
    refine congrArg Set.range (funext fun t => ?_)
    apply C.ι.injective
    rw [C.ι.apply_symm_apply]
    apply C.a.pull.symm.injective
    rw [RingEquiv.symm_apply_apply]
    change Y.a.pull.symm (Y.ι (Z.ι (Z.ι.symm _))) = Y.W.S.germToFunctionField ⊤ _
    rw [Z.ι.apply_symm_apply,he,hfield]
    exact pull_app_pair j r H.g y t
  apply above_of_nonfinite C g hg hgd hA
  have hd' : InRange p C.Y := ⟨hd.1,(dim C).trans_lt hd.2⟩
  exact fun h => D.nonfinite hp hd' C.a C.affine C.S C.K C.data C.D C.image g hg hu
    ((dim C).trans hn) hb hi ⟨y,hgy,hfail⟩ _ (base_on_chart C g hA) (generic_on_chart C h)

set_option maxHeartbeats 3800000 in
theorem MarkedPatch.localized (H : Above U A Z) (D : ReductionData k p n)
    (hp : p.Prime) (hd : InRange p T) (hU : Regular U)
    (dim : ∀ Y : Graphs.Chart T, topologicalKrullDim Y.Y.S = topologicalKrullDim T.S)
    (hn₀ : topologicalKrullDim T.S = n) (hb₀ : topologicalKrullDim U.S = b)
    (hi : LargerBases k n b)
    (L : MarkedPatch Z G M I t f E a B P) (hr : L.Horizontal H.g K)
    (d : Data p a K B) (hw : IsAffine W.S) (hone : B P = 1) (hn : Ample a.f (-P.divisor))
    (hu : ∀ Q, B Q = 1 → Q = P)
    (hdesc : ∀ A, QCartier A → NumEq Z.a.f A 0 → Descends Z.a.f A) :
    ∃ Y : Chart T, Tree.Live (LiveOver U A) Y ∧ Nonempty (Saved Z G M I t f Y.K Y.S Y.ι) ∧
      ∃ V : Graphs.Chart Z.Y, Y.base = reindex Z.base V ∧ (F : Set Z.Y.F) ⊆ V.A ∧
      ∃ s ∈ Complement Z.a Z.D, s ≠ 0 ∧ s ∈ V.A ∧ s⁻¹ ∈ V.A ∧
        V.C = Invert (Complement Z.a Z.D) s := by
  let C := L.C
  have := Open.dominant C.i
  let b := Resolution.compose G.b C.d
  have : IsDominant b.f := ⟨(Resolution.surjective b).denseRange⟩
  have : IsDominant (a.f ≫ C.r) := by rw [← C.comm]; infer_instance
  have := IsDominant.of_comp a.f C.r
  have hnW := Z.data.2.2.2.2.2.2.1.2.1
  have ho (Q : Prime X) := G.not_pole hnW C.d (C.i Q.val) (C.clear _)
  have hg (u : Z.Y.F) (ht : u ∈ F) (Q : Prime X) :=
    G.regular_away C.d (Open.prime C.i Q) (C.clear Q.val) u ht
  obtain ⟨V₀,r,m,hrF,hr0,hm,hpatch,hord⟩ := C.patch
  have hplt := bare_plt d P hone
  have hordinary (Q : Prime X) (hq : Q ≠ P) := C.ordinary Q (fun e => hq (hu Q e))
  obtain ⟨q,hq⟩ := E.bare b C.normal C.i C.hi hplt.1.2.1.1 hplt.1.2.1.2.1
    P hordinary ho (fun Q => hpatch Q.val) r hr0 m hm hord (hg r hrF P)
  have hb := hq.negative a d.fac hplt d.small d.contraction d.rank hn
  obtain ⟨x,hx,hg₀⟩ := hr
  have hdZ : InRange p Z.Y := ⟨hd.1,(dim Z.base).trans_lt hd.2⟩
  have hdim := (dim Z.base).trans hn₀
  have hw' := (Session4.dimensionOfModification Z.a).symm.trans hdim
  have hf : FailsAt a K P.divisor x :=
    d.change (D.pencil.descend (C.dimension.trans hw') d P hone hn) (rat_prime P)
      (by simpa using hb.2.2.2.2.2.2.2.2.2) hx
  have heq : G.b.f (C.d.f (C.i P.val)) = C.r (a.f P.val) :=
    congrArg (fun u : X.S ⟶ Z.W.S => u P.val) C.comm
  have hcentre : G.b.f (C.d.f (C.i P.val)) = Z.x := by
    apply H.closed hp hdZ hU hdim hb₀ hi _ (specializes_iff_mem_closure.mp L.centre)
    rw [heq]
    exact negative_horizontal P hb (C.r ≫ H.g) x hg₀ hf
  obtain ⟨V,x',π,hπ,hx',hpt,hbase,ha,hF,⟨R⟩,he⟩ :=
    single_chart_at hnW Z.a Z.D F a hw K P q hq hb x hf
      (fun u => H.g u = genericPoint U.S) C.r b C.normal C.i C.hi C.comm hordinary ho
      (fun {_} K S e => Nonempty (Saved Z G M I t f K S (Z.ι.trans e)))
      (fun j hj => by
        have hj' : j = openField C.i := by ext u; exact hj u
        subst j
        exact ⟨⟨B,d.dlt,hone,hu,L.orders,C.Z,C.normal,C.d,C.i,C.oi,C.hi,
          hcentre,C.clear,hordinary,fun _ => rfl⟩⟩) hg hg₀
  obtain ⟨Y,_,hres,hkeep,hA,hcut⟩ :=
    ha.transition_at Z.affine Z.data Z.image hdesc x' hx' π he
  obtain ⟨J,hJ,hj⟩ := retained_above H D hp hd hU dim hn₀ hb₀ hi V Y x' π hbase hpt he hkeep
  refine ⟨J,hj,?_,Y,hJ,hF.trans hA,hcut⟩
  change Nonempty (Saved Z G M I t f J.base.K J.base.S J.base.ι)
  rw [hJ]
  exact R.restrict hres

end BCHM.Graphs.Generic
end
