module

public import BCHM.Session3.SmallModel
public import BCHM.Session4.GroundSections
import BCHM.Session3.ModelGeneration
import BCHM.Session4.GroundDivisor
import BCHM.Session5.Residues
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! # Extending the section inequalities of a small model

A section of the extended linear system is a finite linear combination
of extended sections. Its coefficients are obtained on a small model
carrying a Cartier representative of the divisor. No Cartier hypothesis
is needed on the model where the inequalities are tested. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical TensorProduct
universe u
namespace BCHM.Session3.Models
open Session4.Ground NV.ScalarExtension
variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed k] [IsAlgClosed Ω]
  {X W Y : Variety k} {X' W' Y' : Variety Ω}
attribute [local instance] Variety.scalars

private theorem section_ground (R : Change Y Y') {H : Divisor Y} {t : Y.F}
    (h : IsSection H ⊤ 1 t) : IsSection (R.pull H) ⊤ 1 (R.i t) := by
  by_cases ht : t = 0
  · exact .inl (by rw [ht,map_zero])
  apply (unroundedSectionTest _ _ _ _ ((map_ne_zero _).mpr ht)).mpr
  intro Q _
  rcases R.primeImage Q with he|he
  · rw [R.divisors.generic H Q he,genericOrder R.generic Q he t ht]
    simp
  let P : Prime Y := ⟨_,he⟩
  rw [R.divisors.prime H Q P rfl,primeOrder R.sourceNormal R.normal R.generic
    R.unramified Q he t ht]
  exact (unroundedSectionTest _ _ _ _ ht).mp h P trivial

omit [IsAlgClosed k] in
private theorem small_sections (f : Modification X W) (hw : IsNormal W.S) (hx : IsNormal X.S)
    (hs : Small f) {D : Divisor W} {G : Divisor X} (hg : PushesTo f G D)
    (N : ℕ) (t : W.F) :
    IsSection D ⊤ N t ↔ IsSection (N • G) ⊤ 1 (f.pull t) := by
  have h := smallSections f hw hx hs hg ⊤ N 1 t
  simpa [IsSection,Finsupp.nsmul_apply,nsmul_eq_mul] using h

/-- Extend the degree-`N` inequalities on all sections across a ground
field extension, using a small Cartier model on the source. -/
theorem pulls_ground (A : Change X X') (C : Change W W') (R : Change Y Y')
    (f : Modification X W) (f' : Modification X' W')
    (b : Modification Y W) (b' : Modification Y' W')
    (hf : A.f ≫ f.f = f'.f ≫ C.f) (hb : R.f ≫ b.f = b'.f ≫ C.f)
    (hs : Small f) (hs' : Small f') {D : Divisor W} {G : Divisor X}
    (hg : PushesTo f G D) (hc : Cartier G) {N : ℕ} {H : Divisor Y}
    (h : pulls D N b H) : pulls (C.pull D) N b' (R.pull H) := by
  intro t ht
  by_cases ht0 : t = 0
  · exact .inl (by rw [ht0,map_zero])
  have h₀ := (map_ne_zero f'.pull).mpr ht0
  have ht' := (small_sections f' C.normal A.normal hs' (push C A f f' hf hg) N t).mp ht
  rw [← map_nsmul] at ht'
  have hc' : Cartier (N • G) := by
    intro x
    obtain ⟨U,s,hu,hz,he⟩ := hc x
    refine ⟨U,s^N,hu,pow_ne_zero _ hz,fun P hP => ?_⟩
    rw [Finsupp.nsmul_apply,nsmul_eq_mul,he P hP]
    simp [ord,Scheme.ord_pow]
  have := A.surj
  have : IsAffineHom A.f := MorphismProperty.of_isPullback A.square.flip inferInstance
  obtain ⟨τ,φ,hτ,hi,hφ⟩ := tensorMap A.f A.square
  have eq : τ = A.i := by
    have e : CommRingCat.ofHom τ = CommRingCat.ofHom A.i := by
      apply Spec.map_injective
      apply (cancel_mono (X.S.fromSpecStalk (genericPoint X.S))).mp
      exact hτ.symm.trans A.generic
    exact congrArg CommRingCat.Hom.hom e
  subst τ
  have hz (Q : Prime X') (_ : A.f Q.val ∈ (⊤ : X.S.Opens)) :
      0 ≤ (ord Q (f'.pull t) : ℝ) + A.pull (N • G) Q := by
    simpa using (unroundedSectionTest _ _ _ _ h₀).mp ht' Q trivial
  obtain ⟨z,hz'⟩ := sectionTensor A.normal A.square A.surj.surj A.generic hφ hc'
    (A.frames _) ⊤ trivial hz
  let B := Module.Free.chooseBasis k Ω
  let w := TensorProduct.equivFinsuppOfBasisLeft B z
  let u := fun j => f.pull.symm (w j)
  have hsec (j) (hj : j ∈ w.support) : IsSection D ⊤ N (u j) := by
    rw [small_sections f C.sourceNormal A.sourceNormal hs hg]
    unfold u
    rw [RingEquiv.apply_symm_apply]
    exact regularCoefficient A B hi hφ hc' ⊤ z (by rwa [hz']) (by rw [hz'];exact hz)
      j (Finsupp.mem_support_iff.mp hj)
  have hsum : t = ∑ j ∈ w.support, algebraMap Ω W'.F (B j) * C.i (u j) := by
    apply f'.pull.injective
    have he := (TensorProduct.equivFinsuppOfBasisLeft B).symm_apply_apply z
    rw [TensorProduct.equivFinsuppOfBasisLeft_symm_apply] at he
    have hφ' : φ z = ∑ j ∈ w.support, algebraMap Ω X'.F (B j) * A.i (w j) := by
      simpa [Finsupp.sum,w,hφ] using (congrArg φ he).symm
    rw [← hz',hφ',map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul,f'.pull_constants,← fieldSquare C A f f' hf]
    simp [u]
  rw [hsum,map_sum]
  apply Residues.sumSections R.normal
  intro j hj
  rw [map_mul,b'.pull_constants,← fieldSquare C R b b' hb]
  have hscalar : IsSection (R.pull H) ⊤ 0 (algebraMap Ω Y'.F (B j)) :=
    Residues.scalarSection (Y'.toSpec.appTop ((Scheme.ΓSpecIso (CommRingCat.of Ω)).inv (B j)))
  simpa only [zero_add] using sectionMul _ ⊤ 0 1 _ _ hscalar
    (section_ground R (h _ (hsec j hj)))

end BCHM.Session3.Models
end
