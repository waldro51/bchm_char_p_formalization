module

public import BCHM.Session4.ConeSlice
import BCHM.Session1.BBRestriction
import BCHM.Session1.BBDegree
import Mathlib.AlgebraicGeometry.Artinian
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Tactic.Linarith

/-! Detecting non-nef divisors on rays and measuring a graph polarization. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
open Session1 Session4
variable {k : Type u} [Field k] {X Y W U : Variety k}

/-- A negative test curve gives a negative extremal ray by minimizing the
degree on the compact slice and taking an extreme point of that face. -/
theorem negative_extremal [IsAlgClosed k] {π : X.S ⟶ W.S} (hπ : ProjectiveOver π)
    (hx : IsNormal X.S) {D : Divisor X} (hd : RCartier D)
    (C : Curve X) (hv : C.Vertical π) (hn : degree C D < 0) :
    ∃ α, Extremal π α ∧ α D < 0 := by
  have hm := curve_mem hv
  have hn' : C.cls D < 0 := by simpa [Curve.cls, hd] using hn
  have h0 : C.cls ≠ 0 := by intro h; simp [h] at hn'
  obtain ⟨A, ha⟩ := ampleForNegative hπ hx hd hm hn'
  obtain ⟨hc, hp⟩ := compactBase hx π hπ A ha
  have hp' := hp _ hm h0
  have hC : (C.cls A)⁻¹ • C.cls ∈ slice π A :=
    ⟨cone_scale hm (inv_pos.mpr hp').le, inv_mul_cancel₀ hp'.ne'⟩
  let l : CurveClass X →L[ℝ] ℝ := -(ContinuousLinearMap.proj D)
  have hl : IsExposed ℝ (slice π A) {y ∈ slice π A | ∀ z ∈ slice π A, l z ≤ l y} :=
    fun _ => ⟨l, rfl⟩
  obtain ⟨z, hz, hz'⟩ := hc.exists_isMaxOn ⟨_, hC⟩ l.continuous.continuousOn
  obtain ⟨α, hα⟩ := (hl.isCompact hc).extremePoints_nonempty ⟨z, hz, hz'⟩
  have he := extremeSlice hπ hx ha (hl.isExtreme.extremePoints_subset_extremePoints hα)
  have hle : -((C.cls A)⁻¹ * C.cls D) ≤ -α D := hα.1.2 _ hC
  exact ⟨α, he, (neg_le_neg_iff.mp hle).trans_lt (mul_neg_of_pos_of_neg
    (inv_pos.mpr hp') hn')⟩

theorem dim_positive_of_curve (C : Curve X) : 0 < topologicalKrullDim X.S := by
  by_contra! h
  have : IsLocallyArtinian X.S := IsLocallyArtinian.of_topologicalKrullDim_le_zero h
  have : DiscreteTopology X.S := inferInstance
  have htop : ({genericPoint X.S} : Set X.S) = Set.univ :=
    (isClosed_discrete _).closure_eq.symm.trans (genericPoint_closure _)
  have eq (v : X.S) : v = genericPoint X.S :=
    Set.mem_singleton_iff.mp (htop ▸ Set.mem_univ v)
  obtain ⟨x, y, hne⟩ := C.nonconstant
  exact hne ((eq _).trans (eq _).symm)

/-- A pulled-back Cartier polarization has degree zero on a contracted
curve and positive integral degree on every other vertical curve. -/
theorem graphDegree [IsAlgClosed k] (a : Modification X Y) (b : Modification Y W)
    (hx : IsNormal X.S) (hy : IsNormal Y.S) {H : Divisor X} {A : Divisor Y}
    (ha : AmpleCartier b.f A) (hr : RestrictsCartier a.f A H)
    (C : Curve X) (hv : C.Vertical (a.f ≫ b.f)) :
    (C.Vertical a.f ∧ degree C H = 0) ∨ 1 ≤ degree C H := by
  have compute (E : Divisor C.T) (he : RestrictsCartier (C.f ≫ a.f) A E) :
      degree C H = E.sum (fun _ x => x) := by
    apply (degreeRestriction C H (realCartier hr.2.1) hx).2
    exact ⟨1, fun _ => 1, fun _ => H, fun _ => E,
      fun _ => restrictCartierThrough hy hr he, by simp, by simp⟩
  by_cases hc : C.Vertical a.f
  · left
    refine ⟨hc, ?_⟩
    have hzero : RestrictsCartier (C.f ≫ a.f) A 0 := by
      obtain ⟨O, t, ho, ht, hu⟩ := ha.1 (a.f (C.f (genericPoint C.T.S)))
      refine ⟨ha.1, ?_, t, 1, ⟨O,ho,ht,hu⟩, one_ne_zero, fun P =>
        ⟨t, 1, ⟨O, ?_, ht, hu⟩, ⟨1, by rw [map_one, div_self ht], map_one _⟩,
          one_ne_zero, by simp [ord]⟩⟩
      · exact fun _ => ⟨⊤, 1, trivial, one_ne_zero, fun P _ => by simp [ord]⟩
      · change a.f (C.f P.val) ∈ O
        rw [hc _ (genericPoint C.T.S)]
        exact ho
    simpa using compute 0 hzero
  · right
    unfold Curve.Vertical at hc
    push Not at hc
    let D : Curve Y := ⟨C.T, C.normal, C.dim, C.proper, C.f ≫ a.f,
      by rw [Category.assoc, a.projective.2, C.overK], hc⟩
    have hd : D.Vertical b.f := hv
    obtain ⟨E, he⟩ := restrictCartier_exists hy D.f ha.1
    have hpos : 0 < degree C H := by
      rw [compute E he]
      exact ampleCurveTotal (C := D) hy ha hd he
    obtain ⟨z, hz⟩ := integralDegree hx C H hr.2.1
    rw [hz] at hpos ⊢
    have hz' : 0 < z := by exact_mod_cast hpos
    exact_mod_cast (show 1 ≤ z by omega)

end BCHM.Graphs
end
end
