module

public import BCHM.Types.Steps
public import BCHM.Session1.Linear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4
open Session1
variable {k : Type u} [Field k] {X U : Variety k}
  {π : X.S ⟶ U.S} {D : Divisor X} {α β : CurveClass X}

theorem onRayTrans (h : OnRay α β) {γ : CurveClass X} (g : OnRay β γ) : OnRay α γ := by
  obtain ⟨a, ha, rfl⟩ := h
  obtain ⟨b, hb, rfl⟩ := g
  exact ⟨b*a, mul_nonneg hb ha, (mul_smul b a _).symm⟩

theorem scaleExtremal (he : Extremal π α) {r : ℝ} (hr : 0 < r) : Extremal π (r • α) := by
  refine ⟨cone_scale he.1 hr.le, smul_ne_zero hr.ne' he.2.1, ?_⟩
  intro β hb γ hg h
  have hh : α = r⁻¹ • β + r⁻¹ • γ := by rw [← smul_add, ← h, inv_smul_smul₀ hr.ne']
  have hpos := (inv_pos.mpr hr).le
  obtain ⟨h₁, h₂⟩ := he.2.2 _ (cone_scale hb hpos) _ (cone_scale hg hpos) hh
  have aux (δ : CurveClass X) (hd : OnRay α (r⁻¹ • δ)) : OnRay (r • α) δ := by
    obtain ⟨t, ht, heq⟩ := hd
    exact ⟨t, ht, by rw [smul_comm, ← heq, smul_inv_smul₀ hr.ne']⟩
  exact ⟨aux _ h₁, aux _ h₂⟩

theorem ampleForNegative [IsAlgClosed k] (hp : ProjectiveOver π) (hx : IsNormal X.S)
    (hd : RCartier D) (hα : α ∈ Cone π) (hn : α D < 0) : ∃ H, AmpleCartier π H := by
  by_contra! h
  have hnef : Nef π D := by
    refine ⟨hd, ?_⟩
    rintro _ ⟨r, c, A, ha, _⟩
    exact (h _ (ha 0).2).elim
  exact hn.not_ge (cone_nonneg hd ((nefCurveCriterion π hp hx _ hd).mp hnef) hα)

theorem negativeLimit [IsAlgClosed k] (hp : ProjectiveOver π) (hx : IsNormal X.S)
    (hd : RCartier D) (n : ℕ) (H : Divisor X) (ha : AmpleCartier π H)
    {V : Set (CurveClass X)} (hv : α ∈ closure V) (hn : α D < 0)
    (gen : ∀ β ∈ V, β D < 0 → β H = 1 ∧ RationalGenerator π D n β) : α ∈ V := by
  let ε := -(α D) / 2
  have hε : 0 < ε := half_pos (neg_pos.mpr hn)
  let S := {γ | ∃ C : Curve X, C.Vertical π ∧ γ = C.cls ∧ degree C H ≤ 2*n/ε}
  let norm := fun γ : CurveClass X => (γ H)⁻¹ • γ
  let T := (norm '' S) ∩ V
  have ht : T.Finite := ((boundedCurveClasses π hp hx H (ampleOfCartier ha)
    (2*n/ε)).image norm).subset Set.inter_subset_left
  have hc : IsClosed (T ∪ {γ : CurveClass X | -ε ≤ γ D}) :=
    ht.isClosed.union (isClosed_le continuous_const (continuous_apply D))
  have hmem : α ∈ T ∪ {γ : CurveClass X | -ε ≤ γ D} := by
    refine closure_minimal ?_ hc hv
    intro β hb
    by_cases h : -ε ≤ β D
    · exact Or.inr h
    obtain ⟨hbH, hg⟩ := gen β hb (by linarith)
    refine Or.inl ⟨?_, hb⟩
    obtain ⟨C, hv, _, ⟨r, hr, heq⟩, hneg, hlen⟩ := hg
    have hH : degree C H = r := by
      simpa only [Curve.cls, ite_eq_left (realCartier ha.1), Pi.smul_apply, smul_eq_mul,
        hbH, mul_one] using congrFun heq H
    have hD : degree C D = r * β D := by
      simpa only [Curve.cls, ite_eq_left hd, Pi.smul_apply, smul_eq_mul] using congrFun heq D
    have hr' : r ≠ 0 := by intro hz; simp [hD, hz] at hneg
    refine ⟨C.cls, ⟨C, hv, rfl, ?_⟩, ?_⟩
    · rw [hH, le_div_iff₀ hε]
      have hmul := mul_le_mul_of_nonneg_left (not_le.mp h).le hr
      rw [hD] at hlen
      linarith
    · simp only [norm, heq, Pi.smul_apply, smul_eq_mul, hbH, mul_one, inv_smul_smul₀ hr']
  exact (hmem.resolve_right (show ¬(-ε ≤ α D) by unfold ε; linarith)).2

/-- Exposed normalized rays with adjoint degree bounded away from zero belong
to a finite set of normalized curve classes. Hence the closure adds no rays
at a negative limit. -/
theorem fromExposed [IsAlgClosed k] (hp : ProjectiveOver π) (hx : IsNormal X.S)
    (hd : RCartier D) (n : ℕ) (he : Extremal π α) (hn : α D < 0)
    (gen : ∀ β, Extremal π β → β D < 0 → ∀ L, SupportsRay π L β →
      RationalGenerator π D n β) : RationalGenerator π D n α := by
  obtain ⟨H, ha⟩ := ampleForNegative hp hx hd he.1 hn
  have hpos := (compactBase hx π hp H ha).2 α he.1 he.2.1
  have hinv := inv_pos.mpr hpos
  have he' := scaleExtremal he hinv
  have hn' : ((α H)⁻¹ • α) D < 0 := mul_neg_of_pos_of_neg hinv hn
  have hcl := exposedApproximation π hp hx H D ha hd _ he' (by simp [hpos.ne']) hn'
  obtain ⟨_, _, _, L, hL⟩ := negativeLimit hp hx hd n H ha hcl hn'
    (fun γ hg hneg => ⟨hg.2.1, by
      obtain ⟨N, hN⟩ := hg.2.2.2
      exact gen γ hg.1 hneg N hN⟩)
  obtain ⟨C, hv, hr, hray, hlen⟩ := gen _ he' hn' L hL
  exact ⟨C, hv, hr, onRayTrans ⟨_, hinv.le, rfl⟩ hray, hlen⟩

end BCHM.Session4
end
end
