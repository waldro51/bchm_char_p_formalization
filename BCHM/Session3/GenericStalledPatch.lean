module
public import BCHM.Session3.GenericStalled
public import BCHM.Session3.GenericMarkedPencil
import BCHM.Session3.OpenModel
import BCHM.Session3.GraphClean
import BCHM.Session3.OpenDiscrepancy
import BCHM.Session3.ZeroCase
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport

/-! Start the pencil on the affine neighbourhood of the specified
failure, using only the primes meeting that neighbourhood. -/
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

open Reduction

theorem clear (D : MarkedOpen Z G χ) (x : G.Z.S) (hx : x ∈ D.V) : x ∉ support G.H := by
  intro h
  obtain ⟨P,hP,hxP⟩ := Set.mem_iUnion₂.mp h
  exact (Finsupp.mem_support_iff.mp hP)
    (D.noPole _ ((specializes_iff_mem_closure.mpr hxP).mem_open D.V.isOpen hx))

set_option maxHeartbeats 3000000 in
theorem Stalled.initial (D : MarkedOpen Z G χ) (h : D.Stalled p M I t f)
    (r₀ : Z.W.S ⟶ U.S) (hx₀ : r₀ Z.x = genericPoint U.S)
    (E : SlopeEquations Z.a Z.D F) :
    ∃ (Y V : Variety k) (b : Modification Y V) (N A : Divisor Y) (P : Prime Y),
      (∃ L : MarkedPatch Z G M I t f E b A P, L.Horizontal r₀ N) ∧
      Data p b N A ∧ IsAffine V.S ∧ A P = 1 ∧ ∀ Q, A Q = 1 → Ample b.f (-Q.divisor) := by
  obtain ⟨V,u,hu,s,b,w,hk,hr,he,hd,hrat,ho,hm,S,x,O,hS,hs,hneg,hx,hz,hxO,hclean⟩ := h
  have data : Data p w.f s.K s.B :=
    ⟨hd,s.fac,w.small,w.contraction,w.rank,s.pair,hrat,w.negative⟩
  let r := w.q ≫ u ≫ G.b.f
  obtain ⟨A,g,m,ha,hg,hg0,hm0,hord⟩ := E.local_eq (r x)
  obtain ⟨J,hjx,hj⟩ := window w.contraction x hx (O ⊓ r ⁻¹ᵁ A) ⟨hxO,ha⟩
  have hmem (y : J.Y.S) : w.f.f (J.i y) ∈ O ⊓ r ⁻¹ᵁ A :=
    hj (show J.i y ∈ w.f.f ⁻¹' Set.range J.j by rw [← J.image]; exact Set.mem_range_self _)
  obtain ⟨P,hP⟩ := J.survives data S (w.anti S hneg)
  obtain ⟨U,d,i,hU,hi,hd'⟩ := Open.extend u hk b s.pair.1.2.1.1
  have hik : i ≫ U.toSpec = s.X.toSpec := by
    rw [← d.projective.2,← Category.assoc,hd',Category.assoc,hk,b.projective.2]
  have hq : b.f = w.f.f ≫ w.q := he.trans w.overBase.symm
  have hee (y : J.Y.S) : d.f ((J.i ≫ i) y) = u (b.f (J.i y)) :=
    congrArg (fun q : s.X.S ⟶ G.Z.S => q (J.i y)) hd'
  have hmap : (J.i ≫ i) ≫ (Resolution.compose G.b d).f = J.b.f ≫ J.j ≫ r := by
    change (J.i ≫ i) ≫ d.f ≫ G.b.f = J.b.f ≫ J.j ≫ w.q ≫ u ≫ G.b.f
    rw [Category.assoc,← Category.assoc i,hd',hq]
    simp only [Category.assoc]
    rw [← Category.assoc,J.comm,Category.assoc]
  have ordinary (Q : Prime J.Y) (hQ : Open.divisor J.i s.B Q ≠ 1) :
      Order.coheight ((Resolution.compose G.b d).f ((J.i ≫ i) Q.val)) = 1 := by
    change Order.coheight (G.b.f (d.f ((J.i ≫ i) Q.val))) = 1
    rw [hee]
    exact by_contra fun e => hQ ((ho (Open.prime J.i Q)).mpr e)
  have clear' (y : J.Y.S) : d.f ((J.i ≫ i) y) ∉ support G.H :=
    D.clear _ (hr ⟨_,(hee y).symm⟩)
  have inA (y : J.Y.S) : (Resolution.compose G.b d).f ((J.i ≫ i) y) ∈ A := by
    change G.b.f (d.f ((J.i ≫ i) y)) ∈ A
    rw [hee,hq]
    exact (hmem y).2
  let C : Patch G E J.b (Open.divisor J.i s.B) :=
    ⟨U,hU,d,J.i ≫ i,inferInstance,by rw [Category.assoc,hik,J.hi],J.j ≫ r,
      hmap,ordinary,clear',A,g,m,hg,hg0,hm0,inA,hord⟩
  refine ⟨J.Y,J.T,J.b,_,_,P,⟨⟨C,?_,?_⟩,J.x,J.fails_at s.fac,?_⟩,J.restrict data,J.affine,
    (congrArg s.B hP).trans hS,?_⟩
  · have hcentre : d.f ((J.i ≫ i) P.val) = D.z :=
      (hee P.val).trans ((congrArg (fun P : Prime s.X => u (b.f P.val)) hP).trans hs)
    exact specializes_of_eq ((congrArg G.b.f hcentre).trans D.image).symm
  · have := Open.dominant i
    have := Open.dominant u
    have hfield : (G.fieldMap.trans d.pull).trans (openField i) =
        (G.fieldMap.trans (openField u)).trans b.pull := by
      ext t
      exact (Open.pull_square b d u i hd' (G.fieldMap t)).symm
    change MarkOrders _ _ _ _ ((G.fieldMap.trans d.pull).trans (openField (J.i ≫ i))) _
    rw [openField_comp]
    change MarkOrders _ _ _ _
      (((G.fieldMap.trans d.pull).trans (openField i)).trans (openField J.i)) _
    rw [hfield]
    exact hm.restrict J.i
  · change r₀ (G.b.f (u (w.q (J.j J.x)))) = _
    rw [hjx,hz,D.image,hx₀]
  · intro Q hQ
    apply J.anti Q
    apply w.anti
    apply lt_of_le_of_ne (w.nonpos _ hQ)
    intro hz
    exact Set.disjoint_left.mp (hclean _ hQ hz) (hmem Q.val).1
      ⟨_,subset_closure (Set.mem_singleton _),rfl⟩

end BCHM.Graphs.Generic.MarkedOpen
end
