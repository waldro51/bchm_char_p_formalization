module
public import BCHM.Session5.Periods
public import BCHM.Session5.SectionCharts
import Mathlib.Tactic.Ring
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Degreewise finiteness and eventual multiplication from the finite
normalization, using the valuative criterion to test integrality. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Polynomial Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Residues

section
variable {F : Type u} [Field F]

theorem finiteProgression (R : Type u) [CommRing R] [Algebra R F] [IsNagataRing R]
    [Algebra.EssFiniteType R F] (S : ℕ → Set F) (r j : ℕ)
    (T B : Set F) (ht : T.Finite) (hb : B.Finite)
    (h : ∀ (L : Type u) [Field L] (i : F →+* L) (V : ValuationSubring L) (y z : L),
      (∀ c : R, i (algebraMap R F c) ∈ V) →
      (∀ t ∈ T, i t * y ∈ V) → (∀ b ∈ B, i b * z ∈ V) →
      ∀ (a : ℕ) (x : F), x ∈ S (a*r+j) → i x * y^a * z ∈ V) :
    (Submodule.span (weight R T) (progression S r j)).FG := by
  let A := weight R T
  have : Algebra.FiniteType R A := Algebra.FiniteType.adjoin_of_finite (ht.image _)
  have : IsNagataRing A := nagataOfFinite R A inferInstance
  have : Algebra.EssFiniteType R F[X] := Algebra.EssFiniteType.comp R F F[X]
  have : Algebra.EssFiniteType A F[X] := Algebra.EssFiniteType.of_comp R A F[X]
  obtain ⟨Q,hq,hQ⟩ := finiteWeight A (C '' B) (hb.image _)
  refine hq.of_le (Submodule.span_le.mpr ?_)
  rintro p ⟨a,x,hx,rfl⟩
  let L := FractionRing F[X][X]
  let e := algebraMap F[X][X] L
  let f : F[X] →+* L := e.comp C
  let i : F →+* L := f.comp C
  apply hQ
  apply weightedIntegral (L := L)
  intro V ha hb'
  have hc (c : R) : i (algebraMap R F c) ∈ V := ha ⟨_, A.algebraMap_mem c⟩
  have ht' (t : F) (h : t ∈ T) : i t * f Polynomial.X ∈ V := by
    rw [show i t = f (C t) from rfl, ← map_mul]
    exact ha ⟨C t * Polynomial.X, Algebra.subset_adjoin ⟨t,h,rfl⟩⟩
  have hb'' (b : F) (h : b ∈ B) : i b * e Polynomial.X ∈ V := by
    rw [show i b = e (C (C b)) from rfl, ← map_mul]
    exact hb' _ ⟨b,h,rfl⟩
  rw [map_mul, ← C_mul_X_pow_eq_monomial]
  change f (C x * Polynomial.X^a) * e Polynomial.X ∈ V
  rw [map_mul, map_pow]
  exact h L i V (f Polynomial.X) (e Polynomial.X) hc ht' hb'' a x hx
end

variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}
variable {D : Divisor X} {r : ℕ}

theorem finiteSectionProgression (hπ : ProjectiveOver π) (hx : IsNormal X.S)
    (W : U.S.affineOpens) [Nonempty (π ⁻¹ᵁ W.1)] (h : Frame D (π ⁻¹ᵁ W.1) r) (j : ℕ) :
    letI := baseAlgebra π W
    ∃ T : Set X.F, T ⊆ {f | IsSection D (π ⁻¹ᵁ W.1) r f} ∧
      (Submodule.span (weight Γ(U.S,W.1) T)
        (progression (fun m => {f | IsSection D (π ⁻¹ᵁ W.1) m f}) r j)).FG := by
  let := baseAlgebra π W
  have := isProper_of_isProjectiveMorphism π hπ.1
  have := affineNagata U W
  have : Algebra.EssFiniteType Γ(U.S,W.1) X.F := finiteField hπ W
  obtain ⟨T,B,ht,hb,hs,he⟩ := finiteFrame hx h j
  refine ⟨T, fun _ h => hs _ h, finiteProgression Γ(U.S,W.1) _ r j T B ht hb ?_⟩
  intro L _ i V y z hc ht' hb' a x hx
  obtain ⟨p,hp,hr⟩ := centre π W i V hc
  obtain ⟨t,ht,b,hb,h⟩ := he p hp
  obtain ⟨s,rfl⟩ := h a x hx
  rw [map_mul, map_mul, map_pow]
  convert mul_mem (mul_mem (hr s) (pow_mem (ht' _ ht) a)) (hb' _ hb) using 1
  rw [mul_pow]
  ring

theorem generation (hπ : ProjectiveOver π) (hx : IsNormal X.S)
    (W : U.S.affineOpens) [Nonempty (π ⁻¹ᵁ W.1)] (h : Frame D (π ⁻¹ᵁ W.1) r) (j : ℕ) :
    (∃ (n : ℕ) (G : Fin n → X.F), (∀ i, IsSection D (π ⁻¹ᵁ W.1) j (G i)) ∧
      ∀ f : X.F, IsSection D (π ⁻¹ᵁ W.1) j f → ∃ a : Fin n → Γ(U.S,W.1),
        f = ∑ i, scalar π W.1 (a i) * G i) ∧
    multiplies π D W.1 r j := by
  let := baseAlgebra π W
  let S := fun m => {f | IsSection D (π ⁻¹ᵁ W.1) m f}
  obtain ⟨T,ht,hfg⟩ := finiteSectionProgression hπ hx W h j
  have hs (m : ℕ) (c : Γ(U.S,W.1)) (f : X.F) (hf : f ∈ S m) : c • f ∈ S m := by
    have h0 := scalarSection (D := D) (π.app W.1 c)
    have h' := sectionMul D (π ⁻¹ᵁ W.1) 0 m _ _ h0 hf
    rwa [zero_add] at h'
  exact periodData Γ(U.S,W.1) S (fun _ => .inl rfl) (fun _ _ hf _ hg => addSections hx hf hg)
    hs (fun m n x hx y hy => sectionMul D _ m n x y hx hy) r j ht hfg

end BCHM.Residues
end
end
