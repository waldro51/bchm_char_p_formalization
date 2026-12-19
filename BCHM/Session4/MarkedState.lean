module

public import BCHM.Session4.MarkedSigns
public import BCHM.Session4.ExFloorWall
public import BCHM.Session4.ExComposeComparison
public import BCHM.Session4.ExMarkedModification
public import BCHM.Session4.ExDiscrepancyComparison
public import BCHM.Session4.DirRestart
public import BCHM.Session4.Negativity
import BCHM.Session5.MovContractions

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4.Marked
open BPF Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X : Variety k}

/-- The signed numerical representative, with marks on precisely its
negative coefficients, is kept on each successive modification. -/
structure State (X : Variety k) where
  s : Stage X
  a : Modification s.X X
  overBase : a.f = s.π
  err : Divisor s.X
  num : NumEq s.π s.D err
  rat : RationalDiv err
  sign : ∀ E, ¬ Exceptional a E → err E ≤ 0
  exc : ∀ E, Exceptional a E → s.B E = 1
  marked : ∀ E, err E < 0 → s.B E = 1
  upper : ℝ
  pos : 0 < upper
  Ceff : 0 ≤ s.C
  lc : LC s.K (s.B+upper • s.C)
  nef : Nef s.π (s.D+upper • s.C)

theorem State.endpoint (S : State X) (hx : IsNormal X.S) (hn : Nef S.s.π S.s.D) :
    Nef S.s.π (-(mark S.err)) := by
  have hy := S.s.pair.1.2.1.1
  have hr := realCartierOfFactorial S.s.fac S.err
  have hn' : Nef S.s.π S.err := (nefCurveCriterion _ S.s.proj hy _ hr).mpr (by
    intro C hc
    rw [← degree_eq hy hn.1 hr S.num hc]
    exact (nefCurveCriterion _ S.s.proj hy _ hn.1).mp hn C hc)
  have hle : S.err ≤ 0 := by
    apply nefNonpositive S.a hx hy (by rwa [S.overBase])
    intro Q E he
    exact S.sign E (fun h => h (by rw [he,Q.property]))
  rwa [mark,sup_eq_left.mpr (neg_nonneg.mpr hle),neg_neg]

theorem State.transport (S : State X) {u : ℝ} {t : Stage X} (w : Wall S.s t u)
    (hu : 0 < u) (hle : u ≤ S.upper) (ht : Nef t.π (t.D+u • t.C)) :
    ∃ T : State X, T.s = t ∧ T.upper = u ∧
      ∃ G : Divisor t.X, SameTransform w.a w.b (mark S.err) G ∧
        (ConnectedOver T.s.π (support (mark T.err)) ↔ ConnectedOver t.π (support G)) := by
  let q := factorModification S.a w.f w.q w.proj (w.left.trans S.overBase.symm)
  let b := composeModification w.g q
  have hx := S.s.pair.1.2.1.1
  have hy := t.pair.1.2.1.1
  let φ := mapOfWall w
  obtain ⟨D,hD,_⟩ := transformUnique hx φ S.err
  have hd : TransformsTo φ S.s.D t.D := by
    intro E P Q hp hq
    rw [Stage.D,Stage.D,Finsupp.add_apply,Finsupp.add_apply,w.boundary E P Q hp hq,
      transformsWallCanonical w E P Q hp hq]
  have hnum := numericalStrictTransform φ hx t.fac (realCartierOfFactorial S.s.fac _)
    (realCartierOfFactorial S.s.fac _) hd hD S.num
  have hmark : SameTransform w.a w.b (mark S.err) (mark D) := by
    intro E P Q hp hq
    rw [coeff,coeff,hD E P Q hp hq]
  have lift (Q : Prime t.X) : ∃ P : Prime S.s.X,
      D Q = S.err P ∧ t.B Q = S.s.B P ∧ (Exceptional b Q ↔ Exceptional S.a P) := by
    obtain ⟨E,hE⟩ := (w.b.primeOver hy Q).exists
    let P : Prime S.s.X := ⟨w.a.f E.val,φ.noExtraction E (hE.symm ▸ Q.property)⟩
    refine ⟨P,hD E P Q rfl hE,w.boundary E P Q rfl hE,?_⟩
    have he : b.f Q.val = S.a.f P.val := by
      change (w.g.f ≫ w.q) Q.val = S.a.f (w.a.f E.val)
      rw [← hE,← Scheme.Hom.comp_apply,← Category.assoc,← w.comm,Category.assoc,
        w.left,S.overBase,Scheme.Hom.comp_apply]
    simp only [Exceptional,he]
  have hr : RationalDiv D := by
    intro Q
    obtain ⟨P,hP,_⟩ := lift Q
    rw [hP]
    exact S.rat P
  have hsign (Q : Prime t.X) (hQ : ¬ Exceptional b Q) : D Q ≤ 0 := by
    obtain ⟨P,hP,_,he⟩ := lift Q
    rw [hP]
    exact S.sign P (mt he.mpr hQ)
  have hexc (Q : Prime t.X) (hQ : Exceptional b Q) : t.B Q = 1 := by
    obtain ⟨P,_,hP,he⟩ := lift Q
    exact hP.trans (S.exc P (he.mp hQ))
  have hfloor (Q : Prime t.X) (hQ : D Q < 0) : t.B Q = 1 := by
    obtain ⟨P,hD',hP,_⟩ := lift Q
    exact hP.trans (S.marked P (hD' ▸ hQ))
  have hLC : LC S.s.K (S.s.B+u • S.s.C) := lcLower S.lc
    (realCartierOfFactorial S.s.fac _) (add_nonneg S.s.pair.1.1 (smul_nonneg hu.le S.Ceff))
    (add_le_add_right (smul_le_smul_of_nonneg_right hle S.Ceff) S.s.B)
  let T : State X := ⟨t,b,w.right,D,hnum,hr,hsign,hexc,hfloor,u,hu,
    Directed.transform_nonneg φ w.scaling S.Ceff,upperLcAtWall w hu hLC,ht⟩
  exact ⟨T,rfl,rfl,mark D,hmark,Iff.rfl⟩

end BCHM.Session4.Marked
end
