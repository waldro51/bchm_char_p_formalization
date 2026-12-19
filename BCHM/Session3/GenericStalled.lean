module
public import BCHM.Types.Induction
public import BCHM.Session3.GenericHistory
import BCHM.Session3.GMainOpenWall
import BCHM.Session3.GMainInactive
import BCHM.Session3.GStepsHistoryRestart
import BCHM.Session3.SpreadGeometry

/-! The second program keeps the marked prime on the base. At a
failed small step, the supporting wall meets a negative prime in
the point trace. Remove the zero components around this failure. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Graphs.Generic.MarkedOpen
open Session3 Session4 Discard
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] [IsAlgClosed k] {X W V T U : Variety k}
    {a : Modification X W} {z : W.S} {K B C E L H : Divisor X} {v : ℝ}
    {Z : Chart T} {M : Marks Z} {I : Finset T.F}
    {m : ℕ} {f : Fin m → T.F} {t : ℚ}
    {p n : ℕ} [CharP k p] {F : Finset Z.Y.F}
    {G : CoordinateGraph Z.a Z.D F} {j : W.S ⟶ G.Z.S}
    {Ω : Type u} [Field Ω] {χ : T.F → Ω}

def Stalled (D : MarkedOpen Z G χ) (p : ℕ)
    (M : Marks Z) (I : Finset T.F) (t : ℚ) (f : Fin m → T.F) : Prop :=
  ∃ (V : Variety k) (u : V.S ⟶ G.Z.S) (_ : IsOpenImmersion u)
    (s : Stage V) (b : Modification s.X V) (w : GraphFailure s),
    u ≫ G.Z.toSpec = V.toSpec ∧ Set.range u ⊆ D.V ∧ b.f = s.π ∧
    InRange p s.X ∧ RationalDiv s.B ∧ G.OldFloor u b s.B ∧
    MarkOrders M I t f ((G.fieldMap.trans (openField u)).trans b.pull) s.B ∧
    ∃ (P : Prime s.X) (x : w.T.S) (O : w.T.S.Opens),
      s.B P = 1 ∧ u (b.f P.val) = D.z ∧ w.ray P.divisor < 0 ∧
      FailsAt w.f s.K s.B x ∧ u (w.q x) = D.z ∧ x ∈ O ∧
      ∀ Q : Prime s.X, s.B Q = 1 → w.ray Q.divisor = 0 →
        Disjoint (O : Set w.T.S) (w.f.f '' Q.locus)

variable {s : Stage W} {l : ℕ}

set_option maxHeartbeats 3500000 in
theorem second (D : MarkedOpen Z G χ) [IsOpenImmersion j]
    (hp : p.Prime) (input : GraphWallInput k p n) (zero : ZeroFloorInput k p n)
    (ih : BCHM.Through.{u} p (n-1))
    (r : Z.W.S ⟶ U.S) (hr : r ≫ U.toSpec = Z.W.toSpec) (hx : r Z.x = genericPoint U.S)
    (hu : Regular U) (hl : topologicalKrullDim U.S = l) (hi : LargerBases k n l)
    (hj : j ≫ G.Z.toSpec = W.toSpec) (hz : j z = D.z) (hjV : Set.range j ⊆ D.V)
    (a : Modification s.X W) (ha : a.f = s.π)
    (hw : IsNormal W.S) (hd : InRange p s.X) (hn : topologicalKrullDim s.X.S = n)
    {E L : Divisor s.X} (ht : PointTrace a z s.K s.B s.C E L)
    (ho : G.OldFloor j a s.B) (hs : FloorSpan a s.B)
    (hm : MarkOrders M I t f ((G.fieldMap.trans (openField j)).trans a.pull) s.B)
    (v : ℝ) (hv : 0 < v) (hnef : Nef s.π (s.D+v • s.C))
    (hc : 0 ≤ s.C) (hδ : ∃ δ : ℝ, 0 < δ ∧ δ • s.C ≤ Fraction s.B)
    (hre : Restart s v) : D.Stalled p M I t f := by
  have hf : ProjectiveOver (𝟙 W.S) := (Modification.identity W).projective
  have hmem : z ∈ Set.range (𝟙 W.S) := ⟨z,rfl⟩
  let g := j ≫ G.b.f ≫ r
  have hg : g ≫ U.toSpec = W.toSpec := by
    unfold g
    rw [Category.assoc,Category.assoc,hr,G.b.projective.2,hj]
  have hzg : g z = genericPoint U.S := by
    simp only [g,Scheme.Hom.comp_apply,hz,D.image,hx]
  have form : FloorForm s.π s.B s.D E := by
    rw [← ha]
    exact ht.form s.pair.1.2.1.1 s.fac
  by_contra bad
  have good (A : History (𝟙 W.S) z p n s) (F : GraphFailure A.T.stage)
      (hrat : RationalDiv A.T.stage.B) :
      ∃ O : W.S.Opens, z ∈ O ∧ ∀ y : F.T.S, (𝟙 W.S) (A.j (F.q y)) ∈ O →
        ¬FailsAt F.f A.T.stage.K A.T.stage.B y := by
    let badset := {y : F.T.S | FailsAt F.f A.T.stage.K A.T.stage.B y}
    have := A.openImage
    have : IsProper F.q := isProper_of_isProjectiveMorphism _ F.proj.1
    have hoff : ∀ u ∈ F.q '' badset, (𝟙 W.S) (A.j u) ≠ z := by
      rintro _ ⟨y,hy,rfl⟩ heq
      obtain ⟨b,w,E',L',hb,hw,ht',ho',_,hm'⟩ := D.along hj hz a ha ht ho hs hm A
      obtain ⟨u,hu',hneg,hwall⟩ := F.wall
      obtain ⟨P,hP,hz',hn'⟩ := ht'.at_wall A.T.stage.pair.1.2.1.1 A.T.fac
        (by rw [hb];exact F.extremal.1) hneg hu' hwall
      obtain ⟨O,hO,hclean⟩ := A.clean_at hp zero g hg hzg hu hl hi hf F hrat y hy heq
      refine bad ⟨A.B,A.j ≫ j,inferInstance,A.T.stage,b,F,
        by rw [Category.assoc,hj,A.overK],?_,hb,A.range,hrat,ho',hm',P,y,O,hP,?_,hn',hy,?_,hO,hclean⟩
      · rintro _ ⟨x,rfl⟩
        exact hjV ⟨_,rfl⟩
      · rw [Scheme.Hom.comp_apply,hz',hw,hz]
      · change A.j (F.q y) = z at heq
        rw [Scheme.Hom.comp_apply,heq,hz]
    obtain ⟨O,hO,hgood⟩ := away_base A.model hf _
      (F.q.isClosedMap _ (failureClosed F.f _ _)) hoff
    exact ⟨O,hO,fun y hy h => hgood _ ⟨y,h,rfl⟩ hy⟩
  obtain ⟨A,hA⟩ := histories_restart hp a ha hmem hf hw hd hn v hv hnef hc hδ hre ih
    (History.next_given_good hp input hmem ht.rat ht.rc form good)
  have := A.openImage
  obtain ⟨b,w,E',L',hb,hw',ht',ho',hs',_⟩ := D.along hj hz a ha ht ho hs hm A
  apply D.no_nef (j := A.j ≫ j) (by rw [Category.assoc,hj,A.overK])
    (by rw [Scheme.Hom.comp_apply,hw',hz]) A.T.stage.pair.1.2.1.1 A.T.fac ht' ho' hs'
  rw [hb]
  exact hA

end BCHM.Graphs.Generic.MarkedOpen
end
