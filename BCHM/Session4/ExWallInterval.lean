module

public import BCHM.Session4.ExFloorWall
import BCHM.Session5.MovNef
import BCHM.Session4.ExDltComparison
import BCHM.Session4.DirWall
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical
universe u
namespace BCHM.Session4
open Session1

variable {k : Type u} [Field k] [IsAlgClosed k] {X Y U : Variety k}

private theorem ampleBeforeEndpoint (f : Modification X Y) (hx : IsNormal X.S)
    (hy : IsNormal Y.S) {D C : Divisor X} {G : Divisor Y}
    (hD : RCartier D) (hC : RCartier C) (hA : Ample f.f D)
    {u x : ℝ} (hu : 0 < u) (hx' : x < u) (hG : Restricts f.f G (D+u • C)) :
    Ample f.f (D+x • C) := by
  let q := 1-x/u
  have hq : 0 < q := sub_pos.mpr ((div_lt_one hu).mpr hx')
  have hReal := realAdd hD (realSmul hC x)
  have he (Z : Curve X) (hZ : Z.Vertical f.f) :
      degree Z (D+x • C) = degree Z (q • D) := by
    have h₀ : degree Z (D+u • C) = 0 := by
      rcases NV.restrictDegree hy hx f.f f.projective.2 hG Z with h | ⟨Z',hr,_⟩
      · exact h
      · obtain ⟨a,b,hab⟩ := Z'.nonconstant
        obtain ⟨j,hj⟩ := hr ▸ Set.mem_range_self (f := Z'.f) a
        obtain ⟨m,hm⟩ := hr ▸ Set.mem_range_self (f := Z'.f) b
        exact (hab (hj.symm.trans ((hZ j m).trans hm))).elim
    rw [linearDegree hx Z D C u hD hC] at h₀
    rw [linearDegree hx Z D C x hD hC,degree_smul hx Z hD]
    have hMul := congrArg (fun a : ℝ => x*a) h₀
    dsimp [q]
    field_simp [hu.ne']
    nlinarith only [hMul]
  apply (ampleConeCriterion _ f.projective hx _ hReal).mpr
  intro α hα hα₀
  have hzero : α 0 = 0 := by
    simpa using (cone_linear hx (realZero (X := X)) realZero 1 hα).symm
  have hscale : α (q • D) = q*α D := by
    simpa only [zero_add,hzero] using cone_linear hx realZero hD q hα
  rw [cone_eq hReal (realSmul hD q) he hα,hscale]
  exact mul_pos hq ((ampleConeCriterion _ f.projective hx _ hD).mp hA α hα hα₀)

/-- At any parameter strictly below a wall, dlt is preserved across it. -/
theorem dltBelowWall {s t : Stage U} {u : ℝ} (w : Wall s t u) (hu : 0 < u)
    (x : ℝ) (hx : x < u) (h : Dlt s.K (s.B+x • s.C)) :
    Dlt t.K (t.B+x • t.C) := by
  let φ : BirationalContraction w.f.f :=
    ⟨t.X,t.pair.1.2.1.1,w.g.f,w.g.projective,w.W,w.normal,w.a,w.b,w.comm,(mapOfWall w).noExtraction⟩
  obtain ⟨H,_,hH⟩ := w.descent
  have hA := ampleBeforeEndpoint w.g t.pair.1.2.1.1 w.cg.2.1
    (realCartierOfFactorial t.fac t.D) (realCartierOfFactorial t.fac t.C) w.pos hu hx hH
  have hK : TransformsTo φ s.K t.K := transformsWallCanonical w
  have hB : TransformsTo φ (s.B+x • s.C) (t.B+x • t.C) := by
    intro E P Q hP hQ
    change (t.B+x • t.C) Q = (s.B+x • s.C) P
    simp only [Finsupp.add_apply,Finsupp.smul_apply,w.boundary E P Q hP hQ,w.scaling E P Q hP hQ]
  obtain ⟨M,N,hM,hN,hle⟩ := Directed.wall_effective w x hx.le hu
  have hneg : Ample w.f.f (-(s.K+(s.B+x • s.C))) := by
    simpa only [Stage.D,add_assoc] using antiAmpleBelowWall w hu x hx
  have hpos : Ample w.g.f (t.K+(t.B+x • t.C)) := by
    simpa only [Stage.D,add_assoc] using hA
  have hM' : PullsTo φ.a (s.K+(s.B+x • s.C)) M := by simpa only [Stage.D,add_assoc] using hM
  have hN' : PullsTo φ.b (t.K+(t.B+x • t.C)) N := by simpa only [Stage.D,add_assoc] using hN
  exact dltFromAmpleComparison w.f φ w.g rfl w.cf w.cg h t.pair.1.2.1.2.1
    (realCartierOfFactorial t.fac _) hK hB hneg hpos hM' hN' hle

/-- Nefness at both endpoints of an affine segment implies nefness
throughout the segment. -/
theorem nefBetweenParameters {π : X.S ⟶ U.S} (hπ : ProjectiveOver π) (hx : IsNormal X.S)
    (hf : QFactorial X) (D C : Divisor X) {a b x : ℝ} (hax : a ≤ x) (hxb : x ≤ b)
    (ha : Nef π (D+a • C)) (hb : Nef π (D+b • C)) : Nef π (D+x • C) := by
  have hReal := realCartierOfFactorial hf
  apply (nefCurveCriterion _ hπ hx _ (hReal _)).mpr
  intro Z hZ
  have ha' := (nefCurveCriterion _ hπ hx _ ha.1).mp ha Z hZ
  have hb' := (nefCurveCriterion _ hπ hx _ hb.1).mp hb Z hZ
  rw [linearDegree hx Z D C a (hReal D) (hReal C)] at ha'
  rw [linearDegree hx Z D C b (hReal D) (hReal C)] at hb'
  rw [linearDegree hx Z D C x (hReal D) (hReal C)]
  rcases le_total 0 (degree Z C) with h | h
  · exact ha'.trans (add_le_add_right (mul_le_mul_of_nonneg_right hax h) _)
  · exact hb'.trans (add_le_add_right (mul_le_mul_of_nonpos_right hxb h) _)

end BCHM.Session4
end
end
