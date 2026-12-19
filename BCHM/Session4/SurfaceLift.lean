module

public import BCHM.Intersection
public import BCHM.Session4.ExDimension
public import BCHM.Resolution
public import BCHM.Session2.FoundationsLift
public import BCHM.Session2.ResolutionLocus
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Applications
variable {k : Type u} [Field k] [IsAlgClosed k] {X : Variety k}

/-- In dimension two no further hyperplane sections are needed.
Resolve the surface, lift the parametrized curve by a finite cover, and
apply the generically finite projection formula to both divisor classes. -/
theorem surfaceLift {p : ℕ} [CharP k p] (hp : p.Prime)
    (hx : IsNormal X.S) (hpr : IsHProjective X.toSpec)
    (I : IntersectionForm X 2) (H : Divisor X) (C : Curve X) :
    ∃ (Y : Variety k) (g : Y.S ⟶ X.S) (J : IntersectionForm Y 2)
      (m : ℕ) (R : Curve Y),
      IsNormal Y.S ∧ (∀ y, IsRegularLocalRing (Y.S.presheaf.stalk y)) ∧
      IsHProjective Y.toSpec ∧ ProjectiveOver g ∧ Set.range (R.f ≫ g) = Set.range C.f ∧
      0 < m ∧ ∀ A B D E, Restricts g A D → Restricts g B E →
        J.value (Fin.cons D (fun _ => E)) = m * I.pair H A B := by
  let : Fact p.Prime := ⟨hp⟩
  have hfr : (frobenius k p).Finite :=
    RingHom.Finite.of_surjective _ (surjective_frobenius k p)
  obtain ⟨Y,a,_,hreg,_⟩ := initialResolution hfr hx
  have hy := Resolution.normal_of_regular (X := Y) hreg
  have hpY : IsHProjective Y.toSpec := by
    rw [← a.projective.2]
    exact IsProjectiveMorphism.comp a.projective.1 hpr
  obtain ⟨J⟩ := intersectionExists hy hpY 2 ((Session4.dimensionOfModification a).trans I.dimension)
  obtain ⟨R,f,_,hf,he⟩ := Foundations.coverLift a.f a.projective (Resolution.surjective a) C
  letI := a.pull.toRingHom.toAlgebra
  have hfin : Module.Finite X.F Y.F :=
    Module.Finite.of_surjective (Algebra.linearMap X.F Y.F) a.pull.surjective
  refine ⟨Y,a.f,J,Module.finrank X.F Y.F,R,hy,hreg,hpY,a.projective,?_,Module.finrank_pos,?_⟩
  · rw [← he]
    change Set.range (C.f ∘ f) = Set.range C.f
    exact Function.Surjective.range_comp hf _
  intro A B D E hA hB
  have hr : ∀ i : Fin 2, Restricts a.f ((Fin.cons A (fun _ => B) : Fin 2 → Divisor X) i)
      ((Fin.cons D (fun _ => E) : Fin 2 → Divisor Y) i) := by
    intro i
    fin_cases i
    · exact hA
    · exact hB
  have heq : (fun _ : Fin 1 => B) = (Fin.cons B (fun _ => H) : Fin 1 → Divisor X) := by
    funext i
    fin_cases i
    rfl
  exact (genericallyFiniteTopDegree hx hpr I J hy hpY a.f a.projective.2
    a.pull.toRingHom a.generic hfin (Fin.cons A (fun _ => B)) (Fin.cons D (fun _ => E)) hr).trans
    (by rw [heq]; rfl)

end BCHM.Applications
end
end
