module

public import BCHM.Session5.WitnessData
import BCHM.Session5.JointStein
import BCHM.Session5.DesFreePull
import BCHM.Session5.MovNef
import BCHM.Session5.NullResolutionField
import BCHM.Session1.Linear

/-! The two globally generated divisors of a free system give a joint
contraction. Keeping the second summand makes the cost visible on curves. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Filter TopologicalSpace Stacks.HProjective
open scoped Classical Topology
universe u
namespace BCHM.NV.FreeLimit
open Session1
variable {k : Type u} [Field k] {X U Z V Y : Variety k}
  {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S} {P : LimitProblem π ζ}
  {S : MovingSequence P} {Q : MapGraph π} (D : FreeLimit S Q)

theorem projectiveBase : ProjectiveOver D.base :=
  ⟨IsProjectiveMorphism.comp D.b.projective.1 Q.projective.1,
    by unfold base; rw [Category.assoc,Q.projective.2,D.b.projective.2]⟩

theorem comm : D.g ≫ D.base = D.a.f ≫ π := by
  rw [base,← Category.assoc]
  exact NullResolution.overBase _ _ _ D.resolves

variable {D}

private theorem partsFrame {A : Divisor V} (L : Parts A) (y : L.Y.S) :
    ∃ t, IsSection (L.m • L.Q) ⊤ 1 t ∧ GeneratesAt (L.m • L.Q) 1 t y := by
  obtain ⟨s,hs,hg⟩ := L.gen y
  refine ⟨L.a.pull s,?_,?_⟩
  · simpa only [IsSection,Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_one,one_mul] using
      L.allSections s hs
  · simpa only [GeneratesAt,Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_one,one_mul] using hg

private theorem frameGenerated {A : Divisor V} (hA : Cartier A)
    (h : ∀ x : V.S, ∃ t, IsSection A ⊤ 1 t ∧ GeneratesAt A 1 t x)
    (f : V.S ⟶ U.S) : Generated f A := by
  refine ⟨hA,fun O x _ => ?_⟩
  obtain ⟨s,hs,hg⟩ := h x
  exact ⟨s,hs.imp_right (fun h E _ => h E trivial),hg⟩

theorem veryGenerated {A : Divisor V} (h : VeryAmple A) (f : V.S ⟶ U.S) :
    Generated f A := by
  obtain ⟨ha,r,s,hs,hg,_⟩ := h
  refine frameGenerated ha (fun x => ?_) f
  obtain ⟨i,hi⟩ := hg x
  exact ⟨s i,(hs i).2,hi⟩

namespace Series
variable [IsAlgClosed k] (J : D.Series)

theorem projective (j : ℕ) : ProjectiveOver ((J.part j).a.f ≫ D.base) :=
  ⟨IsProjectiveMorphism.comp (J.part j).a.projective.1 D.projectiveBase.1,
    by rw [Category.assoc,D.projectiveBase.2,(J.part j).a.projective.2]⟩

theorem model (j : ℕ) : Nonempty (J.Model j) := by
  let L := J.part j
  obtain ⟨H,hH,_,_⟩ := pullbackExists D.contraction.2.1 L.normal L.a _ (realCartier J.ampleH.1)
  have hgen := generatedPull L.a D.contraction.2.1 L.normal (veryGenerated J.ampleH D.base) hH
  let R : Fin 2 → Divisor L.Y := ![L.Q,H]
  have hr : ∀ i, SemiampleQ (L.a.f ≫ D.base) (R i) := by
    intro i
    fin_cases i
    · exact ⟨L.m,L.pos,frameGenerated L.freeCartier (partsFrame L) _⟩
    · exact ⟨1,one_pos,by simpa [R] using hgen⟩
  obtain ⟨T,g,q,A,hg,hq,he,ha,hamp⟩ :=
    Session5.semiampleStein (J.projective j) L.normal R hr
  have ht : ∀ i : Fin 2, (![1,J.t j] : Fin 2 → ℝ) i > 0 := by
    intro i
    fin_cases i
    · exact one_pos
    · exact J.pos j
  have h := hamp _ ht
  rw [Fin.sum_univ_two] at h
  change Ample q ((1 : ℝ) • A 0 + J.t j • A 1) at h
  rw [one_smul] at h
  exact ⟨⟨T,hg.2.1,g,q,hq,he,_,h,H,hH,
    Session1.restrictLinear (ha 0).2 (ha 1).2 _⟩⟩

theorem dominantCost (M : ∀ j, J.Model j) (j : ℕ) :
    ∃ L H : Divisor (polar (M j)).W, Restricts (polar (M j)).b (polar (M j)).L L ∧
      PullsTo (polar (M j)).a J.H H ∧ Nef ((polar (M j)).a.f ≫ D.base) (L - J.t j • H) := by
  let L := J.part j
  refine ⟨_,_,(M j).free,(M j).pull,?_⟩
  change Nef (L.a.f ≫ D.base) (L.Q + J.t j • (M j).H - J.t j • (M j).H)
  rw [add_sub_cancel_right]
  have hm : (0 : ℝ) < L.m := Nat.cast_pos.mpr L.pos
  have hr := realSmul (realCartier L.freeCartier) (L.m : ℝ)⁻¹
  rw [← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ hm.ne'] at hr
  refine (nefCurveCriterion _ (J.projective j) L.normal _ hr).mpr fun C _ => ?_
  obtain ⟨s,hs,hg⟩ := partsFrame L (C.f (genericPoint C.T.S))
  have h := sectionDegree L.normal C L.freeCartier hs hg
  rw [← Nat.cast_smul_eq_nsmul ℝ,degree_smul L.normal C hr] at h
  exact nonneg_of_mul_nonneg_right h hm

end Series

end BCHM.NV.FreeLimit
end
