module

public import BCHM.Session2.Lattice

/-! A common denominator on an affine chart for a finite tuple of rational functions. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Lattice
variable {k : Type u} [Field k] {X Z : Variety k} {r m : ℕ}
    {x : X.S} {W : X.S.Opens} {v : Fin r → X.F}

theorem regSection [Nonempty W] (h : x ∈ W) (f : Γ(X.S,W)) :
    Reg x (X.S.germToFunctionField W f) :=
  ⟨_,X.S.algebraMap_germ_eq_germToFunctionField h f⟩

theorem regInv [Nonempty W] {f : Γ(X.S,W)} (h : x ∈ X.S.basicOpen f) :
    Reg x (X.S.germToFunctionField W f)⁻¹ := by
  have hx := X.S.basicOpen_le f h
  obtain ⟨u,hu⟩ := (X.S.mem_basicOpen f x hx).mp h
  rw [← X.S.algebraMap_germ_eq_germToFunctionField hx,← hu]
  exact ⟨(↑u⁻¹ : X.S.presheaf.stalk x),by simp⟩

theorem clearReg [Nonempty W] (hw : IsAffineOpen W) (hx : x ∈ W) (a : X.F) (h : Reg x a) :
    ∃ s : Γ(X.S,W), x ∈ X.S.basicOpen s ∧
      X.S.germToFunctionField W s*a ∈ (X.S.germToFunctionField W).hom.range := by
  let y : W := ⟨x,hx⟩
  let R := X.S.presheaf.stalk x
  let := X.S.presheaf.algebra_section_stalk y
  let S := (hw.primeIdealOf y).asIdeal.primeCompl
  have : IsLocalization S R := hw.isLocalization_stalk y
  obtain ⟨b,rfl⟩ := h
  obtain ⟨⟨z,s⟩,he⟩ := IsLocalization.surj S (show R from b)
  refine ⟨s.val,(hw.mem_basicOpen_iff_notMem_primeIdealOf y _).mpr s.property,z,?_⟩
  rw [← X.S.algebraMap_germ_eq_germToFunctionField hx,
    ← X.S.algebraMap_germ_eq_germToFunctionField hx,mul_comm,← map_mul]
  exact congrArg (algebraMap R X.S.functionField) he.symm

theorem clearTuple [Nonempty W] (hw : IsAffineOpen W) (hx : x ∈ W) (c : Fin m → X.F)
    (hc : ∀ i, Reg x (c i)) :
    ∃ s : Γ(X.S,W), x ∈ X.S.basicOpen s ∧ ∀ i,
      X.S.germToFunctionField W s*c i ∈ (X.S.germToFunctionField W).hom.range := by
  let φ := X.S.germToFunctionField W
  suffices ∀ J : Finset (Fin m), ∃ s : Γ(X.S,W), x ∈ X.S.basicOpen s ∧
      ∀ i ∈ J, φ s*c i ∈ φ.hom.range by
    obtain ⟨s,hs,h⟩ := this Finset.univ
    exact ⟨s,hs,fun i => h i (Finset.mem_univ _)⟩
  intro J
  induction J using Finset.induction_on with
  | empty => exact ⟨1,by simpa using hx,by simp⟩
  | @insert i J hi ih =>
    obtain ⟨s,hs,h⟩ := ih
    obtain ⟨t,ht,h'⟩ := clearReg hw hx _ (hc i)
    refine ⟨s*t,by simpa [Scheme.basicOpen_mul] using
      (show x ∈ X.S.basicOpen s ⊓ X.S.basicOpen t from ⟨hs,ht⟩),fun j hj => ?_⟩
    rw [map_mul]
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rw [mul_assoc]
      exact φ.hom.range.mul_mem ⟨s,rfl⟩ h'
    rw [mul_comm (φ s),mul_assoc]
    exact φ.hom.range.mul_mem ⟨t,rfl⟩ (h j hj)

end BCHM.Comparison.Lattice
end
