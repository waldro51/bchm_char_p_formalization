module
public import BCHM.Session3.GMainStart
import BCHM.Session4.ExDimension
import BCHM.Session4.RealLength
import BCHM.Session4.ExPullback
import Mathlib.Tactic.Linarith

/-! Transport of the two distinguished divisors at the marked point.
The adjoint is positive on the entire floor. The negative of the
second scaling class is supported over the retained fibre. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
open Comparison Session1 Session3 Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y Z U W : Variety k}
    {a : Modification X W} {z : W.S} {K B C E L H : Divisor X} {v : ℝ}
    {π : X.S ⟶ U.S}

structure PointTrace (a : Modification X W) (z : W.S) (K B C E L : Divisor X) : Prop where
  adjoint : QPrincipal (K+B-E)
  effective : 0 ≤ E
  floor : ∀ P, 0 < E P ↔ B P = 1
  scaling : QPrincipal (C - (-L))
  positive : 0 ≤ L
  vertical : ∀ P : Prime X, L P ≠ 0 → B P = 1 ∧ a.f P.val = z
  rat : RationalDiv B
  rc : RationalDiv C

theorem PointTrace.transform (t : PointTrace a z K B C E L)
    (φ : BirationalContraction π) (hx : IsNormal X.S)
    (b : Modification φ.Y W) (he : φ.a.f ≫ a.f = φ.b.f ≫ b.f)
    {K' B' C' E' L' : Divisor φ.Y} (hk : TransformsTo φ K K')
    (hb : TransformsTo φ B B') (hc : TransformsTo φ C C')
    (he' : TransformsTo φ E E') (hl : TransformsTo φ L L') :
    PointTrace b z K' B' C' E' L' := by
  have lift (Q : Prime φ.Y) : ∃ P : Prime X, a.f P.val = b.f Q.val ∧
      B' Q = B P ∧ E' Q = E P ∧ C' Q = C P ∧ L' Q = L P := by
    obtain ⟨J,hJ⟩ := (φ.b.primeOver φ.normal Q).exists
    let P : Prime X := ⟨φ.a.f J.val,φ.noExtraction J (by rw [hJ]; exact Q.property)⟩
    refine ⟨P,?_,hb J P Q rfl hJ,he' J P Q rfl hJ,hc J P Q rfl hJ,hl J P Q rfl hJ⟩
    change (φ.a.f ≫ a.f) J.val = _
    rw [he,Scheme.Hom.comp_apply,hJ]
  constructor
  · refine qprincipal_transform φ hx t.adjoint fun J P Q hP hQ => ?_
    simp only [Finsupp.sub_apply,Finsupp.add_apply,hk J P Q hP hQ,hb J P Q hP hQ,
      he' J P Q hP hQ]
  · intro Q
    obtain ⟨P,_,_,h,_⟩ := lift Q
    exact (t.effective P).trans_eq h.symm
  · intro Q
    obtain ⟨P,_,h,h',_⟩ := lift Q
    rw [h,h',t.floor]
  · refine qprincipal_transform φ hx t.scaling fun J P Q hP hQ => ?_
    simp only [Finsupp.sub_apply,Finsupp.neg_apply,hc J P Q hP hQ,hl J P Q hP hQ]
  · intro Q
    obtain ⟨P,_,_,_,_,h⟩ := lift Q
    exact (t.positive P).trans_eq h.symm
  · intro Q hQ
    obtain ⟨P,h,h',_,_,hL⟩ := lift Q
    rw [h',← h]
    exact t.vertical P (hL ▸ hQ)
  · intro Q
    obtain ⟨P,_,h,_⟩ := lift Q
    rw [h]; exact t.rat _
  · intro Q
    obtain ⟨P,_,_,_,h,_⟩ := lift Q
    rw [h]; exact t.rc _

theorem PointTrace.form (t : PointTrace a z K B C E L)
    (hx : IsNormal X.S) (hf : QFactorial X) : FloorForm a.f B (K+B) E :=
  ⟨t.effective,fun P h => (t.floor P).mp (lt_of_le_of_ne (t.effective P) h.symm),
    num_of_qprincipal hx hf _ _ _ t.adjoint⟩

/-- A supporting wall of the second scaling meets a component over z. -/
theorem PointTrace.at_wall (t : PointTrace a z K B C E L)
    (hx : IsNormal X.S) (hf : QFactorial X)
    {α : CurveClass X} (ha : α ∈ Cone a.f) (hneg : α (K+B) < 0)
    (hv : 0 < v) (hwall : α (K+B+v • C) = 0) :
    ∃ P : Prime X, B P = 1 ∧ a.f P.val = z ∧ α P.divisor < 0 := by
  have hform : FloorForm a.f B L L :=
    ⟨t.positive,fun P h => (t.vertical P h).1,by
      refine ⟨realCartierOfFactorial hf _,fun T _ => ?_⟩
      rw [sub_self,degreeZero hx]⟩
  have rc := realCartierOfFactorial hf
  have hnum := num_of_qprincipal hx hf a.f _ _ t.scaling
  have hC : 0 < α C := by
    rw [cone_linear hx (rc _) (rc _) v ha] at hwall
    exact pos_of_mul_pos_right (show 0 < v*α C by linarith) hv.le
  rw [cone_eq (rc _) (rc _) (fun _ h => degree_eq hx (rc _) (rc _) hnum h) ha,
    ← neg_one_smul ℝ L,coneSmul hx (rc _) _ ha,neg_one_mul,neg_pos] at hC
  rw [hform.expression hx hf ha] at hC
  by_contra hn
  apply hC.not_ge
  refine Finset.sum_nonneg fun P hP => mul_nonneg (t.positive P) ?_
  obtain ⟨h₁,h₂⟩ := t.vertical P (Finsupp.mem_support_iff.mp hP)
  exact not_lt.mp fun h => hn ⟨P,h₁,h₂,h⟩
variable {n : ℕ}

/-- At the endpoint of the first program the ground comparison for
the second program is witnessed by the same common model. -/
theorem FloorStart.second (g : FloorStart a K B H E v)
    (hf : QFactorial X)
    (d : Modification X Z) (e : Modification Z W) (he : d.f ≫ e.f = a.f)
    (hz : IsNormal Z.S) {A : Divisor Z} (ha : AmpleCartier e.f A)
    (hh : PullsTo d A H) (hv : 2*((n:ℝ)-1) ≤ v)
    (t : PointTrace a z K g.G g.C g.E (-H))
    (φ : BirationalContraction π) (d' : Modification φ.Y Z)
    (hφ : φ.a.f ≫ d.f = φ.b.f ≫ d'.f)
    (len : LengthOn φ.Y) (hn : topologicalKrullDim φ.Y.S = n) (hf' : QFactorial φ.Y)
    {K' B' : Divisor φ.Y} (hb : Dlt K' B')
    (hk : TransformsTo φ K K') (hg : TransformsTo φ g.G B')
    (hneg : Negative φ (K+g.G) (K'+B')) (hnef : Nef d'.f (K'+B')) :
    let b := composeModification d' e
    ∃ C' E' L' : Divisor φ.Y, PointTrace b z K' B' C' E' L' ∧
      TransformsTo φ g.E E' ∧ TransformsTo φ (-H) L' ∧
      Nef b.f (K'+B'+v • C') ∧ 0 ≤ C' ∧
      (∃ r : ℝ, 0 < r ∧ r • C' ≤ Fraction B') ∧
      Restart ⟨φ.Y,b.f,b.projective,hf',K',B',C',hb⟩ v := by
  let b := composeModification d' e
  have hx := g.pair.1.2.1.1
  have hbase : φ.a.f ≫ a.f = φ.b.f ≫ b.f := by
    change _ = φ.b.f ≫ d'.f ≫ e.f
    rw [← he,← Category.assoc,hφ,Category.assoc]
  obtain ⟨H',hh',_,_⟩ := pullbackExists hz φ.normal d' A (realCartier ha.1)
  have hH := equal_pulls_graph φ d d' hφ hx hz (realCartier ha.1) hh hh'
  obtain ⟨C',ht,_⟩ := transformUnique hx φ g.C
  obtain ⟨E',htE,_⟩ := transformUnique hx φ g.E
  have htL : TransformsTo φ (-H) (-H') := by
    intro J P Q hP hQ
    simp only [Finsupp.neg_apply,hH.transform hx J P Q hP hQ]
  have hC := hH.move hx (realCartierOfFactorial hf _) g.scaling ht
  have t' := t.transform φ hx b hbase hk hg ht htE htL
  have heq : QPrincipal (C'-H') := by simpa only [neg_neg] using t'.scaling
  obtain ⟨h₀,hδ⟩ := transform_reserve φ ht hg g.effective g.reserve
  exact ⟨C',E',-H',t',htE,htL,
    charged_upper len heq (t'.form φ.normal hf') n hn hf' hb d' e rfl hz ha hh' hnef v hv,
    h₀,hδ,g.restart hf φ _ b hbase hf' hb rfl hk hg hneg hC⟩

end BCHM.Graphs
end
