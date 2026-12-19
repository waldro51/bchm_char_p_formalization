module

public import BCHM.Session3.GMainSpan
public import BCHM.Session3.GMainCoordinate
public import BCHM.Session3.OpenDiscrepancy
import BCHM.Session2.ResolutionStalk
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport

/-! Read the nonfloor prime condition in the original coordinate field.
The criterion uses only codimension-one isomorphisms and survives every
birational contraction in both programs. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X Y T W V : Variety k}
attribute [local instance] Variety.scalars

theorem transport_finite (e : T.F ≃+* X.F)
    (he : ∀ t : k, e (scalar T t) = scalar X t)
    {S : Set T.F} {R : Set X.F} (h : ∀ f, f ∈ S ↔ e f ∈ R)
    (hr : FiniteType X R) : FiniteType T S := by
  obtain ⟨E,hE⟩ := hr
  have hm : e.symm.toRingHom '' (Set.range (scalar X) ∪ (E : Set X.F)) =
      Set.range (scalar T) ∪ ((E.image e.symm : Finset T.F) : Set T.F) := by
    rw [Set.image_union,← Set.range_comp]
    have eq : (e.symm.toRingHom ∘ scalar X) = scalar T := by
      funext t
      exact e.symm_apply_eq.mpr (he t).symm
    rw [eq,Finset.coe_image]
    rfl
  refine ⟨E.image e.symm,?_⟩
  rw [← hm,← RingHom.map_closure]
  ext f
  rw [h,hE]
  change _ ↔ f ∈ e.symm '' (Subring.closure
    (Set.range (scalar X) ∪ (E : Set X.F)) : Set X.F)
  exact ⟨fun hf => ⟨e f,hf,e.symm_apply_apply _⟩,by
    rintro ⟨g,hg,rfl⟩
    rwa [e.apply_symm_apply]⟩

namespace CoordinateGraph
open Session3
variable {Z : Chart T} {F : Finset Z.Y.F} {G : CoordinateGraph Z.a Z.D F}
    {χ : T.F → k} {j : W.S ⟶ G.Z.S} {a : Modification X W} {B : Divisor X}

/-- A prime does not belong to the floor exactly when it lies over
a prime of the original chart. -/
def OldFloor (G : CoordinateGraph Z.a Z.D F)
    (j : W.S ⟶ G.Z.S) (a : Modification X W) (B : Divisor X) : Prop :=
  ∀ P : Prime X, B P = 1 ↔ Order.coheight (G.b.f (j (a.f P.val))) ≠ 1

theorem OldFloor.transform (h : G.OldFloor j a B)
    {π : X.S ⟶ V.S} (φ : BirationalContraction π)
    (b : Modification φ.Y W) (he : φ.a.f ≫ a.f = φ.b.f ≫ b.f)
    {B' : Divisor φ.Y} (hb : TransformsTo φ B B') :
    G.OldFloor j b B' := by
  intro Q
  obtain ⟨J,hJ⟩ := (φ.b.primeOver φ.normal Q).exists
  let P : Prime X := ⟨φ.a.f J.val,φ.noExtraction J (by rw [hJ];exact Q.property)⟩
  have hP : a.f P.val = b.f Q.val := by
    change (φ.a.f ≫ a.f) J.val = _
    rw [he,Scheme.Hom.comp_apply,hJ]
  rw [hb J P Q rfl hJ,h P,hP]

theorem OldFloor.restrict (h : G.OldFloor j a B) (b : Modification Y V)
    (i : Y.S ⟶ X.S) [IsOpenImmersion i] (u : V.S ⟶ W.S)
    (he : i ≫ a.f = b.f ≫ u) : G.OldFloor (u ≫ j) b (Open.divisor i B) := by
  intro Q
  have he' : a.f (Open.prime i Q).val = u (b.f Q.val) :=
    congrArg (fun f : Y.S ⟶ W.S => f Q.val) he
  rw [Open.coeff,h,he',Scheme.Hom.comp_apply]

theorem MarkedOpen.obstruction [IsAlgClosed k] (D : G.MarkedOpen χ)
    (s : Γ(G.Z.S,D.V)) (hs : D.z ∈ G.Z.S.basicOpen s)
    [IsOpenImmersion j] (hj : j ≫ G.Z.toSpec = W.toSpec)
    (him : Set.range j = (G.Z.S.basicOpen s : Set G.Z.S))
    (hw : IsNormal W.S) (ha : IsAffine W.S) (hx : IsNormal X.S) (hf : QFactorial X)
    {z : W.S} {K C E L : Divisor X} (t : PointTrace a z K B C E L)
    (h : G.OldFloor j a B) (hsp : FloorSpan a B) :
    ¬Nef a.f (K+B) := by
  intro hn
  apply D.obstruct s hs
  have := Open.dominant j
  let u : G.Z.F ≃+* W.F := RingEquiv.ofBijective (dominantFunctionFieldMap j)
    (Open.open_bijective j)
  let e : T.F ≃+* X.F := (G.fieldMap.trans u).trans a.pull
  have he (c : k) : e (scalar T c) = scalar X c := by
    have h' : G.fieldMap (scalar T c) = scalar G.Z c := by
      change G.b.pull (Z.a.pull.symm (Z.ι (scalar T c))) = _
      have hs' : Z.a.pull.symm (Z.ι (scalar T c)) = scalar Z.W c :=
        Z.a.pull.symm_apply_eq.mpr ((Z.const c).trans (Z.a.pull_constants c).symm)
      exact (congrArg G.b.pull hs').trans (G.b.pull_constants c)
    change a.pull (dominantFunctionFieldMap j (G.fieldMap (scalar T c))) = _
    rw [h']
    exact (congrArg a.pull (Open.constants j hj c)).trans (a.pull_constants c)
  refine transport_finite e he (fun f => ?_) (t.nef_finite hsp hx hf hw ha hn)
  have ho (P : Prime X) (Q : Prime W) (hp : a.f P.val = Q.val) :
      ord P (e f) = ord (Open.prime j Q) (G.fieldMap f) := by
    change ord P (a.pull (dominantFunctionFieldMap j (G.fieldMap f))) = _
    rw [a.ord_pull hw hx P Q hp,ord,ord_dominantFunctionFieldMap_of_isOpenImmersion]
    rfl
  constructor
  · intro g P hP
    have hi : Order.coheight (G.b.f (j (a.f P.val))) = 1 :=
      not_not.mp (mt (h P).mpr hP)
    let Q : Prime W := ⟨_,(coheight_eq_of_isOpenImmersion j).symm.trans
      (Resolution.coheight_one G.b Z.data.2.2.2.2.2.2.1.2.1 _ hi)⟩
    rw [ho P Q rfl]
    exact g (Open.prime j Q) (him.le (Set.mem_range_self _)) hi
  · intro g R hR h₁
    obtain ⟨w,hw'⟩ := him.ge hR
    let Q : Prime W := ⟨w,(coheight_eq_of_isOpenImmersion j).symm.trans (by rw [hw']; exact R.property)⟩
    obtain ⟨P,hP⟩ := (a.primeOver hw Q).exists
    have hr : R = Open.prime j Q := Subtype.ext hw'.symm
    rw [hr,← ho P Q hP]
    exact g P (fun hp => (h P).mp hp (by rw [hP];change Order.coheight (G.b.f (j w)) = 1; rwa [hw']))

end CoordinateGraph
end BCHM.Graphs
end
