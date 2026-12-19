module

public import BCHM.Session3.GStepsHorizontalThrough
import BCHM.Session3.GStepsDilutedLimit
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Termination over a retained fibre

The point need not be closed. In the model with minimal numerical rank
we can forget the fixed primes whose image closures miss the point.
Every strict comparison above the fibre remains strict on every
subsequent common open.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical Topology
universe u
namespace BCHM.Graphs.OpenSteps
open Cuts
variable {k : Type u} [Field k] [IsAlgClosed k] {p n : ℕ} [CharP k p]
    {U W : Variety k} {f : W.S ⟶ U.S}

/-- After finitely many stages no further change can meet a unit prime
above the retained point. -/
theorem avoids_at (D : OpenSteps f) (hp : p.Prime) (ih : Through.{u} p (n-1))
    (z : U.S) (keeps : ∀ i, f ⁻¹' {z} ⊆ Set.range (D.S i).j)
    (hd : InRange p (D.S 0).stage.X)
    (dim : topologicalKrullDim (D.S 0).stage.X.S = n)
    (hc : 0 ≤ (D.S 0).stage.C)
    (hδ : ∃ δ : ℝ, 0 < δ ∧ δ • (D.S 0).stage.C ≤ Fraction (D.S 0).stage.B)
    (ha : AmpleCartier (D.S 0).stage.π (D.S 0).stage.C)
    (hf : AmpleFraction (D.S 0).stage.π (D.S 0).stage.B) :
    ∀ᶠ i in atTop, ¬ D.activeAt z i := by
  by_contra hn
  have ht : ∃ᶠ i in atTop, D.activeAt z i :=
    (not_eventually.mp hn).mono fun _ h => not_not.mp h
  have ho := D.retains_of_active z keeps ht
  obtain ⟨y,hy,R,h,hfreq⟩ := D.track_at hp hd ho ht
  obtain ⟨B,_,_,step⟩ := h.replace hp hf
  have hz : (D.S 0).stage.C (R 0) = 0 := by
    obtain ⟨δ,hδ,hctl⟩ := hδ
    have hh := hctl (R 0)
    simp only [Fraction,Finsupp.filter_apply,h.unit 0,ne_eq,not_true_eq_false,
      ite_false,Finsupp.smul_apply,smul_eq_mul] at hh
    exact le_antisymm (nonpos_of_mul_nonpos_right hh hδ) (hc _)
  let x := ⨅ i, D.r i
  have hb : BddBelow (Set.range D.r) :=
    ⟨0,by rintro _ ⟨i,rfl⟩; exact (D.pos i).le⟩
  have hx : 0 ≤ x := le_ciInf fun i => (D.pos i).le
  obtain ⟨G,hG,he,hu,hA⟩ := scaling_limit_representative hp _ ha hf x hx
  let u := fun i => Classical.choice (step i)
  obtain ⟨X,w⟩ := path_exists B u hp hd h hz
  have hstop := stops_on_prime (u := u) (X := X) hp hd dim
    (fun d h => (ih k d (by omega)).factorialize) (fun _ => cover_of_range hp ih)
    ho hy h (tendsto_atTop_ciInf D.mono hb)
    (reserve_all hp h (ciInf_le hb) (reserve hp hG he (hu _ (h.unit 0)) hA))
    (fun i => Classical.choice (w i))
  obtain ⟨i,hi,hni⟩ := (hfreq.and_eventually hstop).exists
  exact hni hi

theorem terminates_at (D : OpenSteps f) (hp : p.Prime) (ih : Through.{u} p (n-1))
    (z : U.S) (keeps : ∀ i, f ⁻¹' {z} ⊆ Set.range (D.S i).j)
    (active : ∀ i, ∃ x : (D.S i).stage.X.S, D.projection i x = z ∧
      ¬ IsoAt (D.w i).f.f ((D.w i).f.f x) ∧
      ∃ P : Prime (D.S i).stage.X, (D.S i).stage.B P = 1 ∧ x ∈ P.locus)
    (hd : InRange p (D.S 0).stage.X)
    (dim : topologicalKrullDim (D.S 0).stage.X.S = n)
    (hc : 0 ≤ (D.S 0).stage.C)
    (hδ : ∃ δ : ℝ, 0 < δ ∧ δ • (D.S 0).stage.C ≤ Fraction (D.S 0).stage.B)
    (ha : AmpleCartier (D.S 0).stage.π (D.S 0).stage.C)
    (hf : AmpleFraction (D.S 0).stage.π (D.S 0).stage.B) : False := by
  obtain ⟨i,hi⟩ := (D.avoids_at hp ih z keeps hd dim hc hδ ha hf).exists
  exact hi (active i)

end BCHM.Graphs.OpenSteps
end
