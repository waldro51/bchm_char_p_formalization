module

public import BCHM.Session4.GroundChange
public import BCHM.Session4.DirAmple
import all BCHM.Session5.FieldLift
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! Descend generation by taking coefficients of a generating section. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical TensorProduct
universe u
namespace BCHM.Session4.Ground
open NV.ScalarExtension
variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed k] [IsAlgClosed Ω]
  {X U : Variety k} {Y V : Variety Ω} (C : Change X Y)
attribute [local instance] Variety.scalars

/-- All the coefficients of a regular section are regular downstairs. -/
theorem regularCoefficient {ι : Type u} (B : Module.Basis ι k Ω)
    {φ : Ω ⊗[k] X.F →+* Y.F} (hi : Function.Injective φ)
    (hpure : ∀ a b, φ (a ⊗ₜ[k] b) = algebraMap Ω Y.F a * C.i b)
    {D : Divisor X} (hd : Cartier D) (A : X.S.Opens) (z : Ω ⊗[k] X.F) (hs : φ z ≠ 0)
    (hz : ∀ Q : Prime Y, C.f Q.val ∈ A → 0 ≤ (ord Q (φ z) : ℝ) + C.pull D Q)
    (j : ι) (hn : TensorProduct.equivFinsuppOfBasisLeft B z j ≠ 0) :
    IsSection D A 1 (TensorProduct.equivFinsuppOfBasisLeft B z j) := by
  apply (unroundedSectionTest _ _ _ _ hn).mpr
  intro P hP
  obtain ⟨O,t,ho,ht,heq⟩ := hd P.val
  obtain ⟨U,hu,hx',hle⟩ := exists_isAffineOpen_mem_and_subset
    (show P.val ∈ O ⊓ A from ⟨ho,hP⟩)
  have ht' : C.i t ≠ 0 := (map_ne_zero_iff _ C.i.injective).mpr ht
  have hreg := coefficients C.normal C.square C.surj.surj C.generic hi hpure B
    (z * ((1:Ω) ⊗ₜ[k] t)) j P.val U hu hx' (fun Q hQ => by
      have h₀ := hz Q (hle hQ).2
      rw [C.frames D Q t ⟨O,(hle hQ).1,ht,heq⟩] at h₀
      rw [map_mul,hpure,map_one,one_mul,ord,Scheme.ord_mul hs ht']
      exact_mod_cast h₀)
  rw [scalar_right] at hreg
  have := primeStalkDVR C.sourceNormal P
  have hnn := (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mp hreg
  rw [Scheme.ord_mul hn ht] at hnn
  rw [heq P ho,Nat.cast_one,one_mul]
  exact_mod_cast hnn

/-- A unit in the pulled back local frame cannot be a linear combination
of elements in the maximal ideal of the original stalk. -/
theorem unitCoefficient {ι : Type u} (B : Module.Basis ι k Ω)
    {φ : Ω ⊗[k] X.F →+* Y.F} (hpure : ∀ a b, φ (a ⊗ₜ[k] b) = algebraMap Ω Y.F a * C.i b)
    (y : Y.S) (a : X.F) (z : Ω ⊗[k] X.F)
    (u : Y.S.presheaf.stalk y) (hu : IsUnit u)
    (heu : algebraMap _ Y.S.functionField u = φ z * C.i a)
    (v : ι → X.S.presheaf.stalk (C.f y))
    (hv : ∀ j, algebraMap _ X.S.functionField (v j) =
      TensorProduct.equivFinsuppOfBasisLeft B z j * a) : ∃ j, IsUnit (v j) := by
  letI := Y.stalkScalars y
  let S := Y.S.presheaf.stalk y
  let b := algebraMap Ω S
  have ht (c : Ω) : algebraMap S Y.S.functionField (b c) = algebraMap Ω Y.F c :=
    Y.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top y) _
  let w := TensorProduct.equivFinsuppOfBasisLeft B z
  have he : u = ∑ j ∈ w.support, b (B j) * C.f.stalkMap y (v j) := by
    apply IsFractionRing.injective S Y.S.functionField
    have h := (TensorProduct.equivFinsuppOfBasisLeft B).symm_apply_apply z
    rw [TensorProduct.equivFinsuppOfBasisLeft_symm_apply] at h
    have hφ : φ z = ∑ j ∈ w.support, algebraMap Ω Y.F (B j) * C.i (w j) := by
      simpa [Finsupp.sum,w,hpure] using (congrArg φ h).symm
    rw [heu,hφ,Finset.sum_mul,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul,ht,compatible_stalk C.generic,hv,map_mul,mul_assoc]
  by_contra! hn
  apply (show u ∉ maximalIdeal S from by rw [mem_maximalIdeal,mem_nonunits_iff]; exact not_not.mpr hu)
  rw [he]
  refine Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ ?_
  rw [mem_maximalIdeal,mem_nonunits_iff]
  exact (hn j) ∘ (isUnit_map_iff (C.f.stalkMap y).hom _).mp

theorem generator {D : Divisor X} (hd : Cartier D) (A : X.S.Opens) (y : Y.S)
    (hy : C.f y ∈ A) (s : Y.F) (hs : IsSection (C.pull D) (C.f ⁻¹ᵁ A) 1 s)
    (hg : GeneratesAt (C.pull D) 1 s y) :
    ∃ t : X.F, IsSection D A 1 t ∧ GeneratesAt D 1 t (C.f y) := by
  have := C.surj
  have : IsAffineHom C.f := MorphismProperty.of_isPullback C.square.flip inferInstance
  obtain ⟨τ,φ,hτ,hi,hφ⟩ := tensorMap C.f C.square
  have h : τ = C.i := by
    have e : CommRingCat.ofHom τ = CommRingCat.ofHom C.i := by
      apply Spec.map_injective
      apply (cancel_mono (X.S.fromSpecStalk (genericPoint X.S))).mp
      exact hτ.symm.trans C.generic
    exact congrArg CommRingCat.Hom.hom e
  subst τ
  have hz (Q : Prime Y) (hQ : C.f Q.val ∈ A) : 0 ≤ (ord Q s : ℝ) + C.pull D Q := by
    simpa using (unroundedSectionTest _ _ _ _ hg.1).mp hs Q hQ
  obtain ⟨z,rfl⟩ := sectionTensor C.normal C.square C.surj.surj C.generic hφ hd (C.frames D)
    A ((genericPoint_specializes _).mem_open A.isOpen hy) hz
  let B := Module.Free.chooseBasis k Ω
  let w := TensorProduct.equivFinsuppOfBasisLeft B z
  obtain ⟨O,a,ho,ha,heq⟩ := hd (C.f y)
  have hf : LocalEquation D (C.f y) a := ⟨O,ho,ha,heq⟩
  obtain ⟨u,hu,hg'⟩ := sectionFramePower C.normal (x:=y) hy hg.1 hs (equation (C.frames D) hf)
  rw [pow_one] at hu
  have hc (j) : ∃ v : X.S.presheaf.stalk (C.f y), algebraMap _ X.S.functionField v = w j * a ∧
      (IsUnit v → IsSection D A 1 (w j) ∧ GeneratesAt D 1 (w j) (C.f y)) := by
    by_cases h : w j = 0
    · exact ⟨0,by rw [map_zero,h,zero_mul],fun h => (not_isUnit_zero h).elim⟩
    have hsec := regularCoefficient C B hi hφ hd A z hg.1 hz j h
    obtain ⟨v,hv,hv'⟩ := sectionFramePower C.sourceNormal (x:=C.f y) hy h hsec hf
    rw [pow_one] at hv
    exact ⟨v,hv,fun he => ⟨hsec,hv'.mp he⟩⟩
  choose v hv hv' using hc
  obtain ⟨j,hj⟩ := unitCoefficient C B hφ y a z u (hg'.mpr hg) hu v hv
  exact ⟨w j,hv' j hj⟩

theorem semiample {π : X.S ⟶ U.S} {q : Y.S ⟶ V.S} (j : V.S ⟶ U.S) [IsAffineHom j]
    (he : C.f ≫ π = q ≫ j) {L : Divisor X} (hl : QCartier L) (h : SemiampleQ q (C.pull L)) :
    SemiampleQ π L := by
  obtain ⟨m,hm,_,hg⟩ := h
  obtain ⟨n,hn,hc⟩ := hl
  have hd : Cartier ((m*n) • L) := by
    rw [mul_smul]
    intro x
    obtain ⟨O,t,ho,ht,he⟩ := hc x
    refine ⟨O,t^m,ho,pow_ne_zero _ ht,fun P hP => ?_⟩
    rw [Finsupp.smul_apply,nsmul_eq_mul,he P hP]
    simp [ord,Scheme.ord_pow]
  refine ⟨m*n,mul_pos hm hn,hd,fun A x hA => ?_⟩
  obtain ⟨y,rfl⟩ := C.surj.surj x
  let W : V.S.affineOpens := ⟨j ⁻¹ᵁ A.val,A.property.preimage j⟩
  have eq : C.f ⁻¹ᵁ π ⁻¹ᵁ A.val = q ⁻¹ᵁ W.val := by
    change (C.f ≫ π) ⁻¹ᵁ A.val = (q ≫ j) ⁻¹ᵁ A.val
    rw [he]
  obtain ⟨s,hs,hg'⟩ := hg W y (show y ∈ q ⁻¹ᵁ W.val by rw [← eq]; exact hA)
  obtain ⟨t,ht,ht'⟩ := Directed.raise_generator _ _ _ 1 n (one_dvd _) s hs hg'
  rw [← eq,← mul_smul,mul_comm n m,← map_nsmul] at ht
  rw [← mul_smul,mul_comm n m,← map_nsmul] at ht'
  exact generator C hd _ y hA t ht ht'
end BCHM.Session4.Ground
end
