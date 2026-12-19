module

public import BCHM.Session5.WitnessData
public import BCHM.Session5.MovPartDegree
import BCHM.Session5.MovSingle
import BCHM.Session5.Ample
import Mathlib.Tactic.Linarith

/-! Compare the two point ideals with a weighted sequence of free classes
on one common model of the quotient. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.FreeLimit.Series
open Session1 MovingJet Bounded.Generation BB
variable {k : Type u} [Field k] {X U Z Y : Variety k}
  {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S} {P : LimitProblem π ζ}
  {S : MovingSequence P} {Q : MapGraph π} {D : FreeLimit S Q}
  (J : D.Series) (M : ∀ j, J.Model j) {s : ℕ} (i : Fin s → ℕ) (m : Fin s → ℚ)

def ExceptionalData (c : ℝ) (d : Y.S ⟶ D.V.S) (v : D.V.S) (F : Divisor Y) : Prop :=
  IsClosed ({v} : Set D.V.S) ∧ (∀ j, IsoAt (J.part j).a.f v) ∧
  (∀ C : Curve D.V, C.Vertical D.base → Meets C v →
    ∀ r : ℕ, pointOrder C v r → ∃ e : Fin s → ℝ,
      (∀ j, GraphDegree (polar (M (i j))) C (e j)) ∧ 2*c*r < ∑ j, (m j : ℝ) * e j) ∧
  ∃ (V : Variety k) (a : Modification V D.V) (E : Divisor V) (p : Y.S ⟶ V.S),
    IsNormal V.S ∧ Cartier E ∧ AmpleCartier a.f (-E) ∧ PointFrames a v E ∧
      p ≫ a.f = d ∧ RestrictsCartier p E F

variable [IsAlgClosed k]

set_option maxHeartbeats 1700000 in
private theorem onePoint (hm : ∀ j, 0 < m j) {c : ℝ} (hc : 0 < c)
    (d : Y.S ⟶ D.V.S) (hy : IsNormal Y.S) (hd : ProjectiveOver (d ≫ D.base))
    (r : ∀ j, Y.S ⟶ (J.part (i j)).Y.S) (hr : ∀ j, r j ≫ (J.part (i j)).a.f = d)
    (A : Fin s → Divisor Y)
    (ha : ∀ j, Restricts (r j) ((J.part (i j)).Q + J.t (i j) • (M (i j)).H) (A j))
    {v : D.V.S} {F : Divisor Y} (hv : J.ExceptionalData M i m c d v F)
    (C : Curve Y) (hC : C.Vertical (d ≫ D.base)) :
    2*c*degree C F ≤ ∑ j, (m j : ℝ) * degree C (A j) := by
  obtain ⟨hcl,_,hb,V,a,E,p,hn,he,he',hf,hp,hF⟩ := hv
  have hdk : d ≫ D.V.toSpec = Y.toSpec := by
    rw [← (baseProjective D).2,← Category.assoc,hd.2]
  have hpk : p ≫ V.toSpec = Y.toSpec := by
    rw [← a.projective.2,← Category.assoc,hp,hdk]
  have hrk (j) : r j ≫ (J.part (i j)).Y.toSpec = Y.toSpec := by
    rw [← (J.part (i j)).a.projective.2,← Category.assoc,hr,hdk]
  have hA (j) : degree C (A j) =
      mapDeg C (C.f ≫ r j) ((J.part (i j)).Q + J.t (i j) • (M (i j)).H) :=
    mapDegRestriction hy hy (J.part (i j)).normal C C.overK (hrk j) (ha j)
  have hpos : 0 ≤ ∑ j, (m j : ℝ) * degree C (A j) := by
    refine Finset.sum_nonneg fun j _ => mul_nonneg (by exact_mod_cast (hm j).le) ?_
    let N := M (i j)
    have hk : N.b ≫ N.Y.toSpec = (J.part (i j)).Y.toSpec := bOverK (baseProjective D) (polar N)
    rw [hA,mapDegRestriction hy (J.part (i j)).normal N.normal C
      (by rw [Category.assoc,hrk,C.overK]) hk N.free]
    refine (mapDegAmple hy N.normal C (by rw [Category.assoc,hk,Category.assoc,hrk,C.overK])
      N.ample ?_).1
    intro x y
    change (r j ≫ N.b ≫ N.ρ) (C.f x) = (r j ≫ N.b ≫ N.ρ) (C.f y)
    rw [N.comm,← Category.assoc,hr]
    exact hC x y
  have hEF : degree C F = mapDeg C (C.f ≫ p) E :=
    mapDegRestriction hy hy hn C C.overK hpk
      ⟨1,fun _ => 1,fun _ => E,fun _ => F,fun _ => hF,by simp,by simp⟩
  rw [hEF]
  by_cases h : ∃ x y, (C.f ≫ p) x ≠ (C.f ≫ p) y
  · let B : Curve V := { C with
      f := C.f ≫ p
      overK := by rw [Category.assoc,hpk,C.overK]
      nonconstant := h }
    change 2*c*degree B E ≤ _
    by_cases ht : B.Vertical a.f
    · have hle := (mapDegAmple hn hn B B.overK (ampleOfCartier he') ht).1
      change 0 ≤ degree B (-E) at hle
      rw [← neg_one_smul ℝ E,degree_smul hn B (realCartier he),neg_one_mul] at hle
      exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonneg.mp hle)) hpos
    obtain ⟨n,hord,heq,hzero⟩ := exceptionalOrder a hn hcl he hf B ht
    rw [heq]
    let T := pushCurve a B ht
    by_cases hv : Meets T v
    · have heT : T.f = C.f ≫ d := by
        change (C.f ≫ p) ≫ a.f = _
        rw [Category.assoc,hp]
      have hT : T.Vertical D.base := by
        unfold Curve.Vertical
        rw [heT]
        exact hC
      obtain ⟨e,he,hlt⟩ := hb T hT hv n hord
      refine hlt.le.trans_eq (Finset.sum_congr rfl fun j _ => congrArg ((m j : ℝ) * ·) ?_)
      rw [hA]
      exact (J.partDegree (M (i j)) T (C.f ≫ r j)
        (by rw [Category.assoc,hr,heT]) (he j)).symm
    rw [hzero hv,Nat.cast_zero,mul_zero]
    exact hpos
  push Not at h
  rw [mapDegVertical hy C h (realCartier he),mul_zero]
  exact hpos

set_option maxHeartbeats 1300000 in
theorem nef (hm : ∀ j, 0 < m j) {c : ℝ} (hc : 0 < c)
    (d : Y.S ⟶ D.V.S) (hy : IsNormal Y.S) (hd : ProjectiveOver (d ≫ D.base))
    (r : ∀ j, Y.S ⟶ (J.part (i j)).Y.S) (hr : ∀ j, r j ≫ (J.part (i j)).a.f = d)
    (hs : ∀ j, Function.Surjective (r j)) (A : Fin s → Divisor Y)
    (ha : ∀ j, ProperRestriction (r j) ((J.part (i j)).Q + J.t (i j) • (M (i j)).H) (A j))
    {v w : D.V.S} {F G : Divisor Y} (hv : J.ExceptionalData M i m c d v F)
    (hw : J.ExceptionalData M i m c d w G) :
    Nef (d ≫ D.base) ((∑ j, (m j : ℝ) • A j) - c • (F + G)) := by
  have h (j) := properToRestricts (hs j) (J.part (i j)).normal (ha j)
  have hA (j) : RCartier (A j) := by
    obtain ⟨n,u,B,L,hr,_,he⟩ := h j
    exact ⟨n,u,L,fun l => (hr l).2.1,he⟩
  have hF : RCartier F := by
    obtain ⟨_,_,_,_,_,_,_,_,_,h⟩ := hv.2.2.2
    exact realCartier h.2.1
  have hG : RCartier G := by
    obtain ⟨_,_,_,_,_,_,_,_,_,h⟩ := hw.2.2.2
    exact realCartier h.2.1
  have hM (j) := realSmul (hA j) (m j : ℝ)
  have hB := realSum Finset.univ _ hM
  refine (nefCurveCriterion _ hd hy _ (realSub hB (realSmul (realAdd hF hG) c))).mpr ?_
  intro C hC
  have he : degree C (F+G) = degree C F + degree C G := by
    simpa using linearDegree hy C F G 1 hF hG
  rw [sub_eq_add_neg,← neg_smul,linearDegree hy C _ _ _ hB (realAdd hF hG),he,
    degree_sum hy C _ _ hM]
  simp_rw [degree_smul hy C (hA _)]
  have hv' := J.onePoint M i m hm hc d hy hd r hr A h hv C hC
  have hw' := J.onePoint M i m hm hc d hy hd r hr A h hw C hC
  linarith

end BCHM.NV.FreeLimit.Series
end
