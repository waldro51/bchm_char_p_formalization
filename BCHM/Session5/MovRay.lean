module

public import BCHM.Session4.InductionBound
public import BCHM.Session5.MovLateFibre
public import BCHM.Moving
import BCHM.Session5.DropClasses
import BCHM.Session4.ExDimension
import BCHM.Session4.Lengths
import Mathlib.Tactic.Linarith

/-! The two different adjoints in the short ray argument. Use the cone
of the restored boundary first. The shorter representative is then
chosen for the boundary with the vertical cost subtracted. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV.MovingPlace
open Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X Z U : Variety k}
    {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S}

lemma nonnegativeAt (hx : IsNormal X.S) (C : Curve X) {D : Divisor X}
    (hd : RCartier D) (he : 0 ≤ D) {x : C.T.S} (hx' : C.f x ∉ support D) :
    0 ≤ degree C D := by
  have hc : IsClosed (support D) := isClosed_biUnion_finset fun _ _ => isClosed_closure
  refine degreeOffOpen hx C hd he ⟨_,hc.isOpen_compl⟩
    (((genericPoint_specializes x).map C.f.continuous).mem_open hc.isOpen_compl hx')
    fun P hp => ?_
  by_contra hn
  exact hp (Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr hn,subset_closure rfl⟩)

lemma rayTest {K B L : Divisor X} {p n : ℕ} [CharP k p] [InductionBound.{u} p] (hp : p.Prime) (hr : InScope p X)
    (hπ : ProjectiveOver π) (hd : topologicalKrullDim X.S = n)
    (h : LC K B) (hl : Nef π L) {a : ℝ} (ha : 0 ≤ a)
    (test : ∀ C : Curve X, Ray π C → 0 ≤ degree C (K+B) + a * degree C L) :
    Nef π (K+B + a • L) := by
  have hx := h.2.1.1
  have hk := h.2.1.2.2
  have hd' := realAdd hk (realSmul hl.1 a)
  have hpos := (nefCurveCriterion π hπ hx L hl.1).mp hl
  obtain ⟨S,_,hs,_,dec⟩ := coneDecomposition hp hr hπ hd K B h
  refine (nefCurveCriterion π hπ hx _ hd').mpr fun C hv => ?_
  obtain ⟨β,hβ,hβk,r,F,t,hf,he⟩ := dec _ (curve_mem hv)
  have hβl := cone_nonneg hl.1 hpos hβ
  have heval : degree C (K+B+a • L) = C.cls (K+B+a • L) := by
    simp only [Curve.cls,ite_eq_left hd']
  rw [heval,he,Pi.add_apply,Finset.sum_apply,cone_linear hx hk hl.1 a hβ]
  refine add_nonneg (add_nonneg hβk (mul_nonneg ha hβl)) (Finset.sum_nonneg fun i _ => ?_)
  simp only [Pi.smul_apply,smul_eq_mul,Curve.cls,ite_eq_left hd',
    linearDegree hx _ _ _ _ hk hl.1]
  exact mul_nonneg (hf i).2 (test _ (hs _ (hf i).1).1)

lemma shorter {K B D : Divisor X} {p n : ℕ} [CharP k p] [InductionBound.{u} p] (hp : p.Prime) (hr : InScope p X)
    (hπ : ProjectiveOver π) (hd : topologicalKrullDim X.S = n)
    (h : LC K B) (hD : RCartier D) (C : Curve X) (hray : Ray π C)
    (hn : degree C (K+B) < 0) (hn' : degree C D < 0) :
    ∃ A : Curve X, A.Vertical π ∧ degree A D < 0 ∧ -degree A (K+B) ≤ 2*n := by
  have hneg : C.cls (K+B) < 0 := by simpa [Curve.cls,h.2.1.2.2] using hn
  obtain ⟨A,hv,_,⟨t,ht,he⟩,hpos,hbound⟩ :=
    (realLength hp hr hπ hd K B h _ hray.2 hneg).1
  have hne : t ≠ 0 := by
    intro e
    have h₀ := congrFun he (K+B)
    simp [Curve.cls,h.2.1.2.2,e] at h₀
    exact hpos.ne (by rw [h₀,neg_zero])
  have h₀ := congrFun he D
  simp [Curve.cls,hD] at h₀
  exact ⟨A,hv,h₀.trans_lt (mul_neg_of_pos_of_neg (lt_of_le_of_ne ht hne.symm) hn'),hbound⟩

variable {P : LimitProblem π ζ} {s m η : ℝ} {S : PositivePart P s} {y : S.C.S}
    {J : Marked S m η y} {A : Extraction J.v} {R : Tilt J A}
namespace Late
variable (M : Late R)

lemma positiveH : 0 ≤ M.H :=
  transformsLe M.φ (show TransformsTo M.φ 0 0 from fun _ _ _ _ _ => rfl)
    M.th (fun E => (R.hyp E).nonneg S.φ.normal (modelEffective S))

lemma negData (hy : IsClosed ({y} : Set S.C.S)) {a : ℝ} (hm : 0 ≤ m) (ha : 0 ≤ a)
    (C : Curve M.φ.Y) (hv : C.Vertical (M.φ.ρ ≫ S.b))
    (hn : degree C (M.K+(M.B+(η+m*s) • M.H)+a • M.L) < 0) :
    (∃ x, M.φ.ρ (C.f x) = y) ∧ 0 < degree C M.L ∧ 0 ≤ degree C M.H ∧
    (m+a)*degree C M.L < degree C M.F.divisor/2 ∧
    degree C M.F.divisor/2 + (η+m*s)*degree C M.H - m*degree C M.L =
      -degree C (M.K+M.B) := by
  have hπ := projectiveCompose M.φ.projective S.projective
  have h₀ := (numericalOfLinear _ hπ M.φ.normal _ _ M.corr).2 C hv
  rw [sub_eq_add_neg,← neg_smul,linearDegree M.φ.normal C _ _ _
    (realCartierOfFactorial M.qfact _) M.nefL.1,← add_assoc,linearDegree M.φ.normal C _ _ _
    M.restored.1.2.2 (realCartierOfFactorial M.qfact _)] at h₀
  rw [linearDegree M.φ.normal C _ _ _ M.restored.1.2.2 M.nefL.1] at hn
  have hpos := (nefCurveCriterion _ hπ M.φ.normal _ M.nefL.1).mp M.nefL C hv
  have hlt : (m+a)*degree C M.L < degree C M.F.divisor/2 := by linarith
  have hF : 0 < degree C M.F.divisor := by
    linarith [mul_nonneg (add_nonneg hm ha) hpos]
  have hmeet : ∃ x, M.φ.ρ (C.f x) = y := by
    by_contra! h
    exact hF.ne' (degreeZeroAway M.φ.normal (primeQC M.qfact M.F) C
      (fun x hx => h x (M.lies hy _ hx)))
  obtain ⟨x,hx⟩ := hmeet
  have hp : 0 < degree C M.L := by
    have h := mapDegRestriction M.φ.normal M.φ.normal S.stein.2.1 C C.overK
      M.φ.projective.2 M.pulls
    have hd := mapDegAmple M.φ.normal S.stein.2.1 C
      (show (C.f ≫ M.φ.ρ) ≫ S.C.toSpec = C.T.toSpec by
        rw [Category.assoc,M.φ.projective.2,C.overK]) S.ample (fun x t => hv x t)
    by_contra! hn'
    have hz := hd.2 (h.symm.trans_le hn')
    exact hF.not_ge (M.fibreAnti C fun t => (hz t x).trans hx)
  refine ⟨⟨x,hx⟩,hp,nonnegativeAt M.φ.normal C (realCartierOfFactorial M.qfact _)
    M.positiveH (M.miss _ hx),hlt,?_⟩
  rw [← add_assoc,linearDegree M.φ.normal C _ _ _ M.klt.1.2.2
    (realCartierOfFactorial M.qfact _)] at h₀
  linarith

end Late
end BCHM.NV.MovingPlace
end

/-! The uniform upper bound for the intersection with the marked divisor. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV.MovingPlace
open Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X Z U : Variety k}
    {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S}
    {P : LimitProblem π ζ} {s m η : ℝ} {S : PositivePart P s} {y : S.C.S}
    {J : Marked S m η y} {A : Extraction J.v} {R : Tilt J A}
namespace Late
variable (M : Late R)

lemma dimension : topologicalKrullDim M.φ.Y.S = topologicalKrullDim X.S := by
  rw [← Session4.dimensionOfModification M.φ.b,Session4.dimensionOfModification M.φ.a,
    Session4.dimensionOfModification A.a,← Session4.dimensionOfModification S.φ.b,
    Session4.dimensionOfModification S.φ.a]

set_option maxHeartbeats 1200000 in
theorem bound {p n : ℕ} [CharP k p] [InductionBound.{u} p] (hp : p.Prime) (hr : InScope p X)
    (hd : topologicalKrullDim X.S = n) (hn : 0 < n) (hy : IsClosed ({y} : Set S.C.S))
    {a t : ℝ} (hm : 0 < m) (hη : 0 < η) (ht : 0 < t) (ha : η/t < a)
    (hupper : ∀ C : Curve M.φ.Y, C.Vertical (M.φ.ρ ≫ S.b) →
      (∃ x, M.φ.ρ (C.f x) = y) → 0 < degree C M.L →
      6*(n:ℝ)*t/η < degree C M.L + (t-s)*degree C M.H)
    (C : Curve M.φ.Y) (hv : C.Vertical (M.φ.ρ ≫ S.b)) :
    degree C M.F.divisor ≤ 2*(m+a)*degree C M.L := by
  have hπ := projectiveCompose M.φ.projective S.projective
  have hd' := M.dimension.trans hd
  have hr' : InScope p M.φ.Y := ⟨hr.1,M.dimension.trans_lt hr.2⟩
  have ha' := (div_pos hη ht).trans ha
  let D := M.K+(M.B+(η+m*s) • M.H)+a • M.L
  have hD : RCartier D := realCartierOfFactorial M.qfact _
  have hN : Nef (M.φ.ρ ≫ S.b) D := by
    refine rayTest hp hr' hπ hd' (Session4.lcOfKlt M.restored) M.nefL ha'.le ?_
    intro C hC
    by_contra! hneg
    have hneg' : degree C D < 0 := by
      rw [show D = _ from rfl,linearDegree M.φ.normal C _ _ _ M.restored.1.2.2 M.nefL.1]
      exact hneg
    obtain ⟨_,_,hH,_,he⟩ := M.negData hy hm.le ha'.le C hC.1 hneg'
    have hn' : degree C (M.K+M.B) < 0 := by
      rw [← add_assoc,linearDegree M.φ.normal C _ _ _ M.klt.1.2.2
        (realCartierOfFactorial M.qfact _)] at hneg
      have hL := (nefCurveCriterion _ hπ M.φ.normal _ M.nefL.1).mp M.nefL C hC.1
      linarith [mul_nonneg (add_nonneg hη.le (mul_nonneg hm.le S.pos.le)) hH,
        mul_nonneg ha'.le hL]
    obtain ⟨B,hB,hneg'',hb⟩ := shorter hp hr' hπ hd' (Session4.lcOfKlt M.klt)
      hD C hC hn' hneg'
    obtain ⟨hx,hL,hH,hlt,he⟩ := M.negData hy hm.le ha'.le B hB hneg''
    exact impossibleRay _ _ _ _ _ _ _ _ _ _ (Nat.cast_pos.mpr hn) hm.le hη S.pos ht ha
      hH hL hlt (he.trans_le hb) (hupper B hB hx hL) le_rfl
  have hpos := (nefCurveCriterion _ hπ M.φ.normal _ hD).mp hN C hv
  have h₀ := (numericalOfLinear _ hπ M.φ.normal _ _ M.corr).2 C hv
  rw [sub_eq_add_neg,← neg_smul,linearDegree M.φ.normal C _ _ _
    (realCartierOfFactorial M.qfact _) M.nefL.1,← add_assoc,linearDegree M.φ.normal C _ _ _
    M.restored.1.2.2 (realCartierOfFactorial M.qfact _)] at h₀
  unfold D at hpos
  rw [linearDegree M.φ.normal C _ _ _ M.restored.1.2.2 M.nefL.1] at hpos
  linarith

end Late
end BCHM.NV.MovingPlace
end
