module

public import BCHM.Session4.InductionBound
public import BCHM.BasePointFreeStages
public import BCHM.Session4.DirFaceGap
public import BCHM.Session4.ExFloorWall
public import BCHM.Session4.QuotientTwist
public import BCHM.Session4.DirWall
import BCHM.Session4.DirTail
import BCHM.Session4.ExDiscrepancyComparison
import BCHM.Session1.Linear
import BCHM.Session5.MovContractions
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.Tactic.Linarith

/-! View a face step over the individual contraction. Its scaled divisor
is numerically trivial there irrespective of nefness on the ambient model. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BPF.Face
open Session1 Session4 _root_.BCHM.Directed
variable {k : Type u} [Field k] {U X Y Z : Variety k} {S T : FaceModel U} {u : ℝ}

def stageOver (s : Stage U) (f : Modification s.X Z) : Stage Z :=
  ⟨s.X,f.f,f.projective,s.fac,s.K,s.B,s.C,s.pair⟩

theorem projective_id (Z : Variety k) : ProjectiveOver (𝟙 Z.S) :=
  ⟨⟨0,(projectiveSpaceOver.zeroIsoBase Z.S).inv,inferInstance,by rw [projectiveSpaceOver.zeroIsoBase_inv_comp_over]⟩,Category.id_comp _⟩

theorem restrict_qpull {g : X.S ⟶ Y.S} {A : Divisor X} {P : Divisor Y}
    (h : QPull g A P) : Restricts g P A := by
  obtain ⟨m,hm,hr⟩ := h.exact
  have he : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  refine ⟨1,fun _ => (m : ℝ)⁻¹,fun _ => m • P,fun _ => m • A,fun _ => hr,?_,?_⟩ <;>
    rw [Fin.sum_univ_one,← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ he]

theorem normal (S : FaceModel U) : IsNormal S.s.X.S := S.s.pair.1.2.1.1
theorem nef (S : FaceModel U) : Nef S.s.π S.M := S.valid.2.2.2.2.2.1
theorem weight (S : FaceModel U) : QCartier S.M := S.valid.2.2.2.2.1
theorem support_eq (S : FaceModel U) : support S.C = FloorLocus S.s.B := S.valid.2.2.2.2.2.2.2.2.1
theorem remainder (S : FaceModel U) : QCartier S.C ∧ 0 ≤ S.C :=
  ⟨S.valid.2.2.2.2.2.2.1,S.valid.2.2.2.2.2.2.2.1⟩
theorem semi (S : FaceModel U) : SemiOn S.s.π S.M (FloorLocus S.s.B) :=
  S.valid.2.2.2.2.2.2.2.2.2.2

theorem range_next {p : ℕ} [InductionBound.{u} p] (w : FaceStep S T u) (hr : InScope p S.s.X) : InScope p T.s.X :=
  ⟨hr.1,((dimensionOfModification w.g).trans (dimensionOfModification w.f).symm).trans_lt hr.2⟩

theorem sum_transform {W : Variety k} {a : Modification W X} {b : Modification W Y}
    {D G : Divisor X} {H L : Divisor Y} (hd : SameTransform a b D H)
    (hg : SameTransform a b G L) : SameTransform a b (D+G) (H+L) := by
  intro E P Q hP hQ
  rw [Finsupp.add_apply,Finsupp.add_apply,hd E P Q hP hQ,hg E P Q hP hQ]

theorem sub_transform {W : Variety k} {a : Modification W X} {b : Modification W Y}
    {D G : Divisor X} {H L : Divisor Y} (hd : SameTransform a b D H)
    (hg : SameTransform a b G L) : SameTransform a b (D-G) (H-L) := by
  intro E P Q hP hQ
  rw [Finsupp.sub_apply,Finsupp.sub_apply,hd E P Q hP hQ,hg E P Q hP hQ]

theorem smul_transform {W : Variety k} {a : Modification W X} {b : Modification W Y}
    {D : Divisor X} {H : Divisor Y} (c : ℝ) (hd : SameTransform a b D H) :
    SameTransform a b (c • D) (c • H) := by
  intro E P Q hP hQ
  rw [Finsupp.smul_apply,Finsupp.smul_apply,hd E P Q hP hQ]

variable [IsAlgClosed k]

def localWall (w : FaceStep S T u) :
    Wall (stageOver S.s w.f) (stageOver T.s w.g) u where
  Z := w.Z
  q := 𝟙 w.Z.S
  proj := projective_id w.Z
  f := w.f
  g := w.g
  left := Category.comp_id _
  right := Category.comp_id _
  cf := w.contraction.1
  cg := w.contraction.2.1
  rank := w.contraction.2.2.1
  small := w.contraction.2.2.2
  step := w.type
  neg := w.signs.1
  pos := w.signs.2
  W := w.W
  normal := w.normal
  a := w.a
  b := w.b
  comm := w.comm
  canonical := w.frame
  boundary := w.transform.1
  scaling := w.transform.2.1
  nef := by
    obtain ⟨H,hH,_⟩ := w.wall
    exact (nefCurveCriterion _ w.f.projective (normal S) _ (realCartierOfFactorial S.s.fac _)).mpr
      fun C hv => (contract_degree _ w.f.projective (normal S) w.contraction.1.2.1 hH C hv).ge
  descent := w.wall

theorem next_lc (w : FaceStep S T u) (hu : 0 < u) {v : ℝ} (hv : 0 ≤ v) (hle : v ≤ u)
    (h : LC S.s.K (S.s.B+u • S.s.C)) : LC T.s.K (T.s.B+v • T.s.C) := by
  have hp : LC T.s.K (T.s.B+u • T.s.C) :=
    upperLcAtWall (s := stageOver S.s w.f) (t := stageOver T.s w.g) (localWall w) hu h
  apply lcLower hp (realCartierOfFactorial T.s.fac _)
    (add_nonneg T.s.pair.1.1 (smul_nonneg hv T.scaling.2))
  exact add_le_add_right (smul_le_smul_of_nonneg_right hle T.scaling.2) _

theorem remainder_trivial (w : FaceStep S T u) : NumEq w.f.f 0 (S.s.D + S.C) := by
  obtain ⟨_,_,_,_,hM,_,hC,_,_,hrel,_⟩ := S.valid
  have hD := S.s.pair.1.2.1.2.2
  have hm := realCartierOfFactorial S.s.fac S.M
  have hc := realCartierOfFactorial S.s.fac S.C
  have hd : RCartier (S.s.D + S.C) := realAdd hD hc
  refine ⟨realCartierOfFactorial S.s.fac _, fun C hv => ?_⟩
  obtain ⟨_,_,hp,_⟩ := w.weight
  have hv' : C.Vertical S.s.π := by
    rw [← w.«over».1]
    exact fun x y => congrArg w.q (hv x y)
  have hzero := degreeQPull (normal S) w.contraction.1.2.1 hM hp C hv
  have heq := degreeEqQRel (normal S) C hD (realSub hm hc) hrel hv'
  rw [degreeSub (normal S) C hm hc,hzero] at heq
  rw [zero_sub,degreeNeg (normal S) C hd,← one_smul ℝ S.C,
    linearDegree (normal S) C _ _ _ hD hc]
  change degree C S.s.D = _ at heq
  linarith

theorem map_weight (w : FaceStep S T u) {V : Variety k} (hv : IsNormal V.S) (C : Curve V)
    (a : C.T.S ⟶ S.s.X.S) (b : C.T.S ⟶ T.s.X.S)
    (ha : a ≫ S.s.X.toSpec = C.T.toSpec) (hb : b ≫ T.s.X.toSpec = C.T.toSpec)
    (he : a ≫ w.f.f = b ≫ w.g.f) :
    NV.mapDeg C a S.M = NV.mapDeg C b T.M := by
  obtain ⟨P,_,hl,hr⟩ := w.weight
  rw [NV.mapDegRestriction hv (normal S) w.contraction.1.2.1 C ha w.f.projective.2
        (restrict_qpull hl),
      NV.mapDegRestriction hv (normal T) w.contraction.2.1.2.1 C hb w.g.projective.2
        (restrict_qpull hr),he]

end BCHM.BPF.Face
end
