module

public import BCHM.Session4.Rays
public import BCHM.Session4.CompactHull

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4
open Session1
variable {k : Type u} [Field k] {X U : Variety k}
  {π : X.S ⟶ U.S} {D H : Divisor X} {α β : CurveClass X}

theorem coneZero (π : X.S ⟶ U.S) : (0 : CurveClass X) ∈ Cone π := by
  apply subset_closure
  exact ⟨0, fun i => Fin.elim0 i, 0, fun i => Fin.elim0 i, by simp⟩

theorem coneAdd (hα : α ∈ Cone π) (hβ : β ∈ Cone π) : α + β ∈ Cone π := by
  have hc : IsClosed (Cone π) := isClosed_closure
  refine closure_minimal (t := {x | x + β ∈ Cone π}) ?_
    (hc.preimage (continuous_id.add continuous_const)) hα
  rintro _ ⟨m, C, a, ha, rfl⟩
  refine closure_minimal (t := {x | (∑ i, a i • (C i).cls) + x ∈ Cone π}) ?_
    (hc.preimage (continuous_const.add continuous_id)) hβ
  rintro _ ⟨n, E, b, hb, rfl⟩
  apply subset_closure
  refine ⟨m+n, Fin.append C E, Fin.append a b, ?_, ?_⟩
  · intro i
    cases i using Fin.addCases with
    | left j => simpa using ha j
    | right j => simpa using hb j
  · simp [Fin.sum_univ_add]

def slice (π : X.S ⟶ U.S) (H : Divisor X) := {α ∈ Cone π | α H = 1}

theorem convexSlice (π : X.S ⟶ U.S) (H : Divisor X) : Convex ℝ (slice π H) := by
  intro x hx y hy a b ha hb hab
  exact ⟨coneAdd (cone_scale hx.1 ha) (cone_scale hy.1 hb),
    by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx.2, hy.2, mul_one, hab]⟩

theorem extremeSlice [IsAlgClosed k] (hp : ProjectiveOver π) (hx : IsNormal X.S)
    (ha : AmpleCartier π H) (hα : α ∈ (slice π H).extremePoints ℝ) : Extremal π α := by
  have hpos := (compactBase hx π hp H ha).2
  have hn : α ≠ 0 := by
    intro he
    have h1 := hα.1.2
    simp [he] at h1
  refine ⟨hα.1.1, hn, ?_⟩
  intro x hx' y hy h
  have hz : OnRay α 0 := ⟨0, le_rfl, (zero_smul _ _).symm⟩
  have ho : OnRay α α := ⟨1, zero_le_one, (one_smul _ _).symm⟩
  by_cases h₁ : x = 0
  · rw [h₁, zero_add] at h
    rw [h₁, ← h]
    exact ⟨hz, ho⟩
  by_cases h₂ : y = 0
  · rw [h₂, add_zero] at h
    rw [h₂, ← h]
    exact ⟨ho, hz⟩
  have ha' := hpos x hx' h₁
  have hb' := hpos y hy h₂
  have hn' (z : CurveClass X) (hz : z ∈ Cone π) (hp : 0 < z H) :
      (z H)⁻¹ • z ∈ slice π H :=
    ⟨cone_scale hz (inv_pos.mpr hp).le, by simp [hp.ne']⟩
  have hab : x H + y H = 1 := (congrFun h H).symm.trans hα.1.2
  obtain ⟨he, he'⟩ := (mem_extremePoints.mp hα).2 _ (hn' x hx' ha') _ (hn' y hy hb')
    ⟨x H, y H, ha', hb', hab, by rw [smul_inv_smul₀ ha'.ne', smul_inv_smul₀ hb'.ne', h]⟩
  exact ⟨⟨x H, ha'.le, by rw [← he, smul_inv_smul₀ ha'.ne']⟩,
    ⟨y H, hb'.le, by rw [← he', smul_inv_smul₀ hb'.ne']⟩⟩

def evaluations (b : CartierCoordinates π) : CurveClass X →ₗ[ℝ] (Fin b.rank → ℝ) where
  toFun a i := a (b.basis i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem evaluationsContinuous (b : CartierCoordinates π) : Continuous (evaluations b) :=
  continuous_pi fun i => continuous_apply (b.basis i)

private theorem evalSum [IsAlgClosed k] (hx : IsNormal X.S) (b : CartierCoordinates π)
    (hα : α ∈ Cone π) (hd : RCartier D) :
    α D = ∑ i, b.coord D i * α (b.basis i) := by
  let A := fun i => b.coord D i • b.basis i
  have hA : ∀ i, RCartier (A i) := fun i => realSmul (realCartier (b.cartier i)) _
  have aux (C : Curve X) (hv : C.Vertical π) :
      C.cls D = ∑ i, b.coord D i * C.cls (b.basis i) := by
    simp only [Curve.cls, ite_eq_left hd, ite_eq_left (realCartier (b.cartier _))]
    rw [degree_eq hx hd (realSum Finset.univ A hA) (b.expression D hd) hv,
      degree_sum hx C _ A hA]
    exact Finset.sum_congr rfl fun i _ => degree_smul hx C (realCartier (b.cartier i)) _
  refine closure_minimal (t := {a : CurveClass X | a D = ∑ i, b.coord D i * a (b.basis i)}) ?_
    (isClosed_eq (continuous_apply D) (continuous_finsetSum _ fun i _ =>
      continuous_const.mul (continuous_apply (b.basis i)))) hα
  rintro _ ⟨n, C, r, hr, rfl⟩
  simp only [Set.mem_ofPred_eq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin b.rank))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [aux _ (hr i).1, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem evaluationsInj [IsAlgClosed k] (hx : IsNormal X.S) (b : CartierCoordinates π) :
    Set.InjOn (evaluations b) (Cone π) := by
  intro α ha β hb he
  funext D
  by_cases hd : RCartier D
  · rw [evalSum hx b ha hd, evalSum hx b hb hd]
    exact Finset.sum_congr rfl fun i _ => congrArg (b.coord D i * ·) (congrFun he i)
  · have hz : ∀ γ ∈ Cone π, γ D = 0 := by
      refine fun γ hγ => closure_minimal (t := {c : CurveClass X | c D = 0}) ?_
        (isClosed_eq (continuous_apply D) continuous_const) hγ
      rintro _ ⟨n, C, r, _, rfl⟩
      simp [Finset.sum_apply, Curve.cls, hd]
    rw [hz _ ha, hz _ hb]

/-- Numerical coordinates make the convex hull of every compact subset of
the cone closed inside the cone. This removes the outer closure in the
Krein–Milman description after closing the set of extreme points. -/
theorem sliceHull [IsAlgClosed k] (hp : ProjectiveOver π) (hx : IsNormal X.S)
    (ha : AmpleCartier π H) (hα : α ∈ slice π H) :
    α ∈ convexHull ℝ (closure ((slice π H).extremePoints ℝ)) := by
  let S := (slice π H).extremePoints ℝ
  have hc : IsCompact (slice π H) := (compactBase hx π hp H ha).1
  have hs : closure S ⊆ slice π H := closure_minimal extremePoints_subset hc.isClosed
  have ht : IsCompact (closure S) := hc.of_isClosed_subset isClosed_closure hs
  obtain ⟨b⟩ := numericalLattice π hp hx
  have him := compactHull (ht.image (evaluationsContinuous b))
  rw [← LinearMap.image_convexHull] at him
  have hmem : α ∈ closure (convexHull ℝ S) := by
    rw [closure_convexHull_extremePoints hc (convexSlice π H)]
    exact hα
  have hm : evaluations b α ∈ evaluations b '' convexHull ℝ (closure S) :=
    closure_minimal (Set.subset_preimage_image _ _ |>.trans
      (Set.preimage_mono (Set.image_mono (convexHull_mono (𝕜 := ℝ) subset_closure))))
      (him.isClosed.preimage (evaluationsContinuous b)) hmem
  obtain ⟨β, hb, he⟩ := hm
  have hh := convexHull_min hs (convexSlice π H) hb
  exact (evaluationsInj hx b hh.1 hα.1 he) ▸ hb

end BCHM.Session4
end
end
