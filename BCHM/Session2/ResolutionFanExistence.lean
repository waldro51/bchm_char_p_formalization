module

public import BCHM.Session2.ResolutionFanClassification
import BCHM.Divisors
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! The two strict transforms meet the fibre over the crossing. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.Comparison.FanBlowup

variable {k : Type u} [Field k] {X Y W : Variety k} {m N : ℕ}
    {a : Modification Y X} {D : TwoFloors X W} {F : Fan m}

def axisSet (D : TwoFloors X W) (a : Modification Y X) (r : Ray) : Set Y.S :=
  {y | ∃ P : Prime Y, Weight D a P r ∧ y ∈ P.locus}

theorem Model.endpoints (h : Model D F a N) (C : Crossing D) :
    ((a.f ⁻¹' {C.x}) ∩ axisSet D a (F.v 0)).Nonempty ∧
    ((a.f ⁻¹' {C.x}) ∩ axisSet D a (F.v (Fin.last m))).Nonempty := by
  have hx := D.dlt.1.2.1.1
  have := isProper_of_isProjectiveMorphism _ a.projective.1
  have hs : C.x ∈ D.S.locus ∩ D.A.locus := by rw [C.cut];exact subset_closure rfl
  have lift (Q : Prime X) (hq : C.x ∈ Q.locus) (P : Prime Y) (he : a.f P.val = Q.val) :
      ∃ y, a.f y = C.x ∧ y ∈ P.locus := by
    have hh : Q.locus ⊆ a.f '' P.locus :=
      closure_minimal (Set.singleton_subset_iff.mpr ⟨_,subset_closure rfl,he⟩)
        (a.f.isClosedMap _ isClosed_closure)
    obtain ⟨y,hy,hy'⟩ := hh hq
    exact ⟨y,hy',hy⟩
  obtain ⟨P,hP⟩ := (a.primeOver hx D.S).exists
  obtain ⟨Q,hQ⟩ := (a.primeOver hx D.A).exists
  obtain ⟨x,hx,hx'⟩ := lift D.S hs.1 P hP
  obtain ⟨y,hy,hy'⟩ := lift D.A hs.2 Q hQ
  exact ⟨⟨x,hx,P,by simpa [F.first] using h.strict hP,hx'⟩,
    ⟨y,hy,Q,by simpa [F.last,D.distinct] using h.strict hQ,hy'⟩⟩

structure Realized (C : Crossing D) (F : Fan m) (a : Modification Y X) (N : ℕ)
    (E : Fin (m+1) → Prime Y) : Prop where
  model : Model D F a N
  weight : ∀ i, Weight D a (E i) (F.v i)

end BCHM.Comparison.FanBlowup
end
end

