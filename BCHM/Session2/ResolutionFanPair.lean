module

public import BCHM.Session2.ResolutionFanDimension
public import BCHM.Session2.ResolutionFanIdeal
import BCHM.Session2.ResolutionSystems
import Mathlib.Tactic.Ring
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-! On the two-generator charts the fibre has dimension at most one,
and at a prime over the crossing the ratio of the two generators has
transcendental residue. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical nonZeroDivisors IntermediateField.algebraAdjoinAdjoin
universe u
namespace BCHM.Comparison.FanBlowup

section Algebra
variable {R S : Type u} [CommRing R] [IsLocalRing R] [CommRing S]
  [IsDomain S] [IsLocalRing S] [IsIntegrallyClosed S] {f : R →+* S} [IsLocalHom f]
  {r t : R}

omit [IsIntegrallyClosed S] [IsLocalHom f] [IsLocalRing R] in
theorem Initial.compare (h : Initial f (Ideal.span {r,t})) :
    f r ∣ f t ∨ f t ∣ f r := by
  obtain ⟨b,hb,he⟩ := h.1
  let z : Bool → S := fun i => if i then f r else f t
  have hz : Set.range z = {f r,f t} := by
    ext s
    simp only [Set.mem_range,Set.mem_insert_iff,Set.mem_singleton_iff]
    exact ⟨fun ⟨i,hi⟩ => by cases i <;> simp [z] at hi <;> simp [hi],
      fun e => e.elim (fun h => ⟨true,h.symm⟩) (fun h => ⟨false,h.symm⟩)⟩
  rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton,← hz] at he
  obtain ⟨i,hi⟩ := Systems.principal_member z hb he
  have hl : ∀ s ∈ Set.range z, z i ∣ s := fun s hs =>
    Ideal.mem_span_singleton.mp ((he.trans hi) ▸ Ideal.subset_span hs)
  rw [hz] at hl
  cases i
  · exact Or.inr (hl _ (Set.mem_insert _ _))
  · exact Or.inl (hl _ (Set.mem_insert_of_mem _ rfl))

theorem Initial.pair (h : Initial f (Ideal.span {r,t}))
    (hr : f r ≠ 0) {w : S} (hw : f t = f r * w) :
    letI := (ResidueField.map f).toAlgebra
    Algebra.trdeg (ResidueField R) (ResidueField S) ≤ 1 := by
  let := (ResidueField.map f).toAlgebra
  apply h.trdeg r (Ideal.subset_span (Set.mem_insert _ _)) hr (residue S w)
  intro s hs
  obtain ⟨x,y,rfl⟩ := Ideal.mem_span_pair.mp hs
  refine ⟨f x + f y*w,by rw [map_add,map_mul,map_mul,hw];ring,?_⟩
  let B := IntermediateField.adjoin (ResidueField R) ({residue S w} : Set (ResidueField S))
  rw [map_add,map_mul]
  exact B.add_mem (B.algebraMap_mem (residue R x))
    (B.mul_mem (B.algebraMap_mem (residue R y)) (IntermediateField.subset_adjoin _ _ rfl))

theorem Initial.transcendental (h : Initial f (Ideal.span {r,t}))
    (hr : f r ≠ 0) {w : S} (hw : f t = f r * w)
    (hp : letI := (ResidueField.map f).toAlgebra
          Algebra.trdeg (ResidueField R) (ResidueField S) ≠ 0) :
    letI := (ResidueField.map f).toAlgebra
    Transcendental (ResidueField R) (residue S w) := by
  let := (ResidueField.map f).toAlgebra
  intro h'
  have hR (x : R) : IsIntegral (ResidueField R) (residue S (f x)) :=
    isIntegral_algebraMap (x := residue R x) (A := ResidueField S)
  have : Algebra.IsAlgebraic (ResidueField R) (ResidueField S) := by
    apply h.algebraic (ResidueField R) hR r (Ideal.subset_span (Set.mem_insert _ _)) hr
    intro s hs
    obtain ⟨x,y,rfl⟩ := Ideal.mem_span_pair.mp hs
    refine ⟨f x + f y*w,by rw [map_add,map_mul,map_mul,hw];ring,?_⟩
    rw [map_add,map_mul]
    exact (hR x).add ((hR y).mul (isAlgebraic_iff_isIntegral.mp h'))
  exact hp trdeg_eq_zero

end Algebra
end BCHM.Comparison.FanBlowup
end
end
