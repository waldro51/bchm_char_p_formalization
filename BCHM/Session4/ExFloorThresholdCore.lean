module

public import BCHM.Session4.ExThresholdCore
public import BCHM.Types.Graphs
import BCHM.Session4.ExFractionDlt
import Mathlib.Analysis.Convex.Hull
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical Pointwise
universe u
namespace BCHM.Session4

variable {k : Type u} [Field k] [IsAlgClosed k] {X U : Variety k} {π : X.S ⟶ U.S}

/-- A controlled floor-directed threshold needs only the length bound
obtained by adjunction to a negative floor prime. -/
theorem floorScalingThresholdOfLengths {p n : ℕ} [CharP k p] (hp : p.Prime)
    (hπ : ProjectiveOver π) (hf : QFactorial X)
    (K B C : Divisor X) {v : ℝ} (hv : 0 < v) (h : Dlt K B)
    (hC : 0 ≤ C) (hControl : ∃ δ : ℝ, 0 < δ ∧ δ • C ≤ Fraction B)
    (hn : Nef π (K+B+v • C)) (hNeg : ¬ Nef π (K+B))
    (hFloor : ∀ α, Extremal π α → α (K+B) < 0 → Graphs.SeesFloor B α)
    (length : ∀ (E : Divisor X), Dlt K E → ∀ (α : CurveClass X), Extremal π α →
      Graphs.SeesFloor E α → α (K+E) < 0 →
      ∃ Z : Curve X, Z.Vertical π ∧ Z.Rational ∧ OnRay α Z.cls ∧
        0 < -degree Z (K+E) ∧ -degree Z (K+E) ≤ 2*((n:ℝ)-1)) :
    ∃ (u : ℝ) (α : CurveClass X), 0 < u ∧ u ≤ v ∧
      IsLeast {t : ℝ | 0 ≤ t ∧ Nef π (K+B+t • C)} u ∧
      Extremal π α ∧ α (K+B) < 0 ∧ α (K+B+u • C) = 0 := by
  obtain ⟨η,hη,hCap⟩ := enlargeFractionDlt hp hf h
  obtain ⟨δ,hδ,hReserve⟩ := hControl
  let G := B+η • Fraction B
  let d := (η/2)*δ
  have hd : 0 < d := mul_pos (half_pos hη) hδ
  have hPartial : d • C ≤ (η/2) • Fraction B := by
    rw [show d • C = (η/2) • (δ • C) by rw [smul_smul]]
    exact smul_le_smul_of_nonneg_left hReserve (half_pos hη).le
  have hGOne (P : Prime X) (hP : B P = 1) : G P = 1 := by
    simp [G,Fraction,hP]
  have hCOff (P : Prime X) (hP : B P = 0 ∨ B P = 1) : C P = 0 := by
    have he : Fraction B P = 0 := by
      rcases hP with h₀ | h₁
      · simp [Fraction,h₀]
      · simp [Fraction,h₁]
    have hle := hReserve P
    rw [Finsupp.smul_apply,smul_eq_mul,he] at hle
    exact le_antisymm (nonpos_of_mul_nonpos_right hle hδ) (hC P)
  let S := {E : Divisor X | Dlt K E ∧ QCartier (K+E) ∧ ∀ P, B P = 1 ↔ E P = 1}
  have hB₀ : B ∈ convexHull ℝ S := by
    apply rationalDltHullWithFloor (B := B) (G := G) (D := B)
      hf hCap (fun _ h => h) (fun P hP => ⟨hP,hGOne P hP⟩)
    intro P hp₀ hp₁
    have hpos : 0 < B P := (h.1.1 P).lt_of_ne hp₀.symm
    refine ⟨hpos,?_⟩
    simp only [G,Fraction,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,Finsupp.filter_apply,ite_eq_left hp₁]
    exact lt_add_of_pos_right _ (mul_pos hη hpos)
  have hB₁ : B+d • C ∈ convexHull ℝ S := by
    apply rationalDltHullWithFloor (B := B) (G := G) (D := B+d • C) hf hCap
    · intro P hP
      simp [hP,hCOff P (.inl hP)]
    · intro P hP
      exact ⟨by simp [hP,hCOff P (.inr hP)],hGOne P hP⟩
    · intro P hp₀ hp₁
      have hPos : 0 < B P := (h.1.1 P).lt_of_ne hp₀.symm
      have hF : Fraction B P = B P := by simp [Fraction,hp₁]
      have hLe := hPartial P
      rw [Finsupp.smul_apply,Finsupp.smul_apply,smul_eq_mul,smul_eq_mul,hF] at hLe
      simp only [G,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,hF]
      exact ⟨hPos.trans_le (le_add_of_nonneg_right (mul_nonneg hd.le (hC P))),
        (add_le_add_right hLe _).trans_lt
          (add_lt_add_right (mul_lt_mul_of_pos_right (half_lt_self hη) hPos) _)⟩
  let P : Divisor X → Prop := fun E => Dlt K E ∧ ∀ P, B P = 1 ↔ E P = 1
  let T := {D : Divisor X | ∃ E : Divisor X, D = K+E ∧ LC K E ∧ QCartier D ∧ P E}
  have hShift : K +ᵥ S ⊆ T := by
    rintro _ ⟨E,hE,rfl⟩
    exact ⟨E,rfl,hE.1.1,hE.2.1,hE.1,hE.2.2⟩
  have hHull (E : Divisor X) (hE : E ∈ convexHull ℝ S) : K+E ∈ convexHull ℝ T := by
    apply convexHull_mono hShift
    rw [convexHull_vadd]
    exact ⟨E,hE,rfl⟩
  obtain ⟨F,hF⟩ := scalingVerticesOfHullWith P (hHull B hB₀)
    (by simpa only [add_assoc] using hHull (B+d • C) hB₁)
  have hGen (E : Divisor X) (hE : P E) (α : CurveClass X) (hα : Extremal π α)
      (hBase : α (K+B) < 0) (hNeg' : α (K+E) < 0) :
      ∃ (Z : Curve X) (s : ℝ), Z.Vertical π ∧ 0 < s ∧ Z.cls = s • α ∧
        -(2 * (n : ℝ)) ≤ degree Z (K+E) := by
    obtain ⟨Q,hQ,hQN⟩ := hFloor α hα hBase
    obtain ⟨Z,hZv,_,⟨s,hs,hZ⟩,hPos,hLen⟩ :=
      length E hE.1 α hα ⟨Q,(hE.2 Q).mp hQ,hQN⟩ hNeg'
    have hs' : 0 < s := by
      by_contra! hZ'
      have he₀ : s = 0 := hZ'.antisymm hs
      rw [he₀] at hZ
      have he := congrFun hZ (K+E)
      simp only [zero_smul,Curve.cls,ite_eq_left hE.1.1.2.1.2.2,Pi.zero_apply] at he
      linarith only [he,hPos]
    exact ⟨Z,s,hZv,hs',hZ,by linarith only [hLen]⟩
  have hSamples (α : CurveClass X) (hα : Extremal π α) (hBase : α (K+B) < 0) :
      ∃ (Z : Curve X) (s : ℝ), Z.Vertical π ∧ 0 < s ∧ Z.cls = s • α ∧
        -(2 * (n : ℝ)) ≤ degree Z (K+B) ∧ ∀ i, -(2 * (n : ℝ)) ≤ degree Z (K+F.Δ i) :=
    shortOnRayFromBounds h.1 F α hBase
      (hGen B ⟨h,fun _ => Iff.rfl⟩ α hα hBase hBase)
      (fun i hNeg' => hGen (F.Δ i) (hF i) α hα hBase hNeg')
  exact scalingThresholdOfFiniteRatios hπ h.1 hv (realCartierOfFactorial hf C) hn hNeg
    (finiteHighRatiosFromBounds h.1 F hd (realCartierOfFactorial hf C) n hSamples)

end BCHM.Session4
end
end
