module

public import BCHM.Session4.ConeSlice
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4
open Session1
variable {k : Type u} [Field k] {X U : Variety k}
  {π : X.S ⟶ U.S} {D H : Divisor X} {α β : CurveClass X} {n : ℕ}

def GeneratedBy (π : X.S ⟶ U.S) (D : Divisor X) (S : Set (Curve X)) (α : CurveClass X) : Prop :=
  ∃ β ∈ Cone π, 0 ≤ β D ∧ ∃ (r : ℕ) (C : Fin r → Curve X) (t : Fin r → ℝ),
    (∀ i, C i ∈ S ∧ 0 ≤ t i) ∧ α = β + ∑ i, t i • (C i).cls

variable {S : Set (Curve X)}

theorem GeneratedBy.ofNonneg (ha : α ∈ Cone π) (hn : 0 ≤ α D) : GeneratedBy π D S α :=
  ⟨α, ha, hn, 0, fun i => Fin.elim0 i, 0, fun i => Fin.elim0 i, by simp⟩

theorem GeneratedBy.ofMem {C : Curve X} (hc : C ∈ S) : GeneratedBy π D S C.cls :=
  ⟨0, coneZero π, le_rfl, 1, fun _ => C, fun _ => 1, fun _ => ⟨hc, zero_le_one⟩, by simp⟩

theorem GeneratedBy.smul (h : GeneratedBy π D S α) {t : ℝ} (ht : 0 ≤ t) :
    GeneratedBy π D S (t • α) := by
  obtain ⟨a, ha, hn, r, C, c, hc, rfl⟩ := h
  exact ⟨_, cone_scale ha ht, mul_nonneg ht hn, r, C, fun i => t*c i,
    fun i => ⟨(hc i).1, mul_nonneg ht (hc i).2⟩, by rw [smul_add, Finset.smul_sum]; simp [mul_smul]⟩

theorem GeneratedBy.add (h : GeneratedBy π D S α) (h' : GeneratedBy π D S β) :
    GeneratedBy π D S (α + β) := by
  obtain ⟨a, ha, hn, r, C, c, hc, rfl⟩ := h
  obtain ⟨b, hb, hm, s, E, e, he, rfl⟩ := h'
  refine ⟨a+b, coneAdd ha hb, add_nonneg hn hm, r+s, Fin.append C E, Fin.append c e, ?_, ?_⟩
  · intro i
    cases i using Fin.addCases with
    | left j => simpa using hc j
    | right j => simpa using he j
  · simp [Fin.sum_univ_add, add_add_add_comm]

def short (π : X.S ⟶ U.S) (D : Divisor X) (n : ℕ) : Set (Curve X) :=
  {C | Ray π C ∧ C.Rational ∧ 0 < -degree C D ∧ -degree C D ≤ 2*n}

private theorem representatives [IsAlgClosed k] (hp : ProjectiveOver π) (hx : IsNormal X.S)
    (hd : RCartier D) (n : ℕ) (ha : AmpleCartier π H) :
    ∃ S : Set (Curve X), S.Countable ∧ S ⊆ short π D n ∧
    (∀ C ∈ short π D n, ∃ E ∈ S, E.cls = C.cls) ∧
    ∀ A, Ample π A → {C ∈ S | degree C (D+A) < 0}.Finite := by
  let T := Curve.cls '' short π D n
  have ht : T.Countable := by
    let B (m : ℕ) := {γ | ∃ C : Curve X, C.Vertical π ∧ γ = C.cls ∧ degree C H ≤ m}
    refine (Set.countable_iUnion (t := B) fun m => (boundedCurveClasses π hp hx H
      (ampleOfCartier ha) m).countable).mono ?_
    rintro _ ⟨C, hc, rfl⟩
    obtain ⟨m, hm⟩ := exists_nat_gt (degree C H)
    exact Set.mem_iUnion.mpr ⟨m, C, hc.1.1, rfl, hm.le⟩
  choose f hf he using fun x : T => x.property
  have : Countable T := ht.to_subtype
  refine ⟨Set.range f, Set.countable_range f, ?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact hf x
  · intro C hc
    let x : T := ⟨C.cls, C, hc, rfl⟩
    exact ⟨f x, Set.mem_range_self x, he x⟩
  intro A hA
  apply Set.Finite.of_finite_image (f := Curve.cls)
  · refine (boundedCurveClasses π hp hx A hA (2*n)).subset ?_
    rintro _ ⟨C, ⟨⟨x, rfl⟩, hneg⟩, rfl⟩
    refine ⟨_, (hf x).1.1, rfl, ?_⟩
    have hlin := linearDegree hx (f x) D A 1 hd (ampleReal hA)
    rw [one_smul, one_mul] at hlin
    linarith [(hf x).2.2.2]
  · rintro _ ⟨⟨x, rfl⟩, _⟩ _ ⟨⟨y, rfl⟩, _⟩ heq
    exact congrArg f (Subtype.ext ((he x).symm.trans (heq.trans (he y))))

private theorem shortRay (hd : RCartier D) (he : Extremal π α)
    (hg : RationalGenerator π D n α)
    (hs : ∀ C ∈ short π D n, ∃ E ∈ S, E.cls = C.cls) : GeneratedBy π D S α := by
  obtain ⟨C, hv, hr, ⟨r, hr', hcls⟩, hn, hl⟩ := hg
  have hr0 : 0 < r := by
    refine lt_of_le_of_ne hr' (fun h => ?_)
    have hh := congrFun hcls D
    simp [Curve.cls, hd, ← h] at hh
    simp [hh] at hn
  have hc : Extremal π C.cls := hcls.symm ▸ scaleExtremal he hr0
  obtain ⟨E, hE, heq⟩ := hs C ⟨⟨hv, hc⟩, hr, hn, hl⟩
  have hg' : GeneratedBy π D S E.cls := .ofMem hE
  have := hg'.smul (inv_pos.mpr hr0).le
  rwa [heq, hcls, inv_smul_smul₀ hr0.ne'] at this

theorem decompose [IsAlgClosed k] (hp : ProjectiveOver π) (hx : IsNormal X.S)
    (hd : RCartier D) (n : ℕ)
    (gen : ∀ α, Extremal π α → α D < 0 → RationalGenerator π D n α) :
    ∃ S : Set (Curve X), S.Countable ∧ (∀ C ∈ S, C ∈ short π D n) ∧
      (∀ A, Ample π A → {C ∈ S | degree C (D+A) < 0}.Finite) ∧
      ∀ α ∈ Cone π, GeneratedBy π D S α := by
  by_cases hn : ∀ α ∈ Cone π, 0 ≤ α D
  · exact ⟨∅, Set.countable_empty, by simp, by simp, fun α hα => .ofNonneg hα (hn _ hα)⟩
  push Not at hn
  obtain ⟨a, ha, hneg⟩ := hn
  obtain ⟨H, hH⟩ := ampleForNegative hp hx hd ha hneg
  obtain ⟨S, hS, hs, hreps, hf⟩ := representatives hp hx hd n hH
  refine ⟨S, hS, fun _ h => hs h, hf, fun α hα => ?_⟩
  by_cases hneg : 0 ≤ α D
  · exact .ofNonneg hα hneg
  have hpos := (compactBase hx π hp H hH).2 α hα (fun h => hneg (by simp [h]))
  have hnorm : (α H)⁻¹ • α ∈ slice π H :=
    ⟨cone_scale hα (inv_pos.mpr hpos).le, by simp [hpos.ne']⟩
  let V := (slice π H).extremePoints ℝ
  have hV : closure V ⊆ slice π H :=
    closure_minimal extremePoints_subset (compactBase hx π hp H hH).1.isClosed
  have hsub : closure V ⊆ {β | GeneratedBy π D S β} := by
    intro β hb
    by_cases h : 0 ≤ β D
    · exact GeneratedBy.ofNonneg (hV hb).1 h
    have hm := negativeLimit hp hx hd n H hH hb (not_le.mp h) (fun γ hg hn =>
      ⟨hg.1.2, gen γ (extremeSlice hp hx hH hg) hn⟩)
    have he := extremeSlice hp hx hH hm
    exact shortRay hd he (gen _ he (not_le.mp h)) hreps
  have hconv : Convex ℝ {β | GeneratedBy π D S β} :=
    fun _ hx _ hy _ _ ht hu _ => (GeneratedBy.smul hx ht).add (GeneratedBy.smul hy hu)
  have hm : GeneratedBy π D S ((α H)⁻¹ • α) :=
    convexHull_min hsub hconv (sliceHull hp hx hH hnorm)
  simpa only [smul_inv_smul₀ hpos.ne'] using hm.smul hpos.le

end BCHM.Session4
end
end
