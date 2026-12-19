module

public import BCHM.Session2.ResolutionFanLocal
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! The residue field of the local chart is algebraic over the field of
the residues of its ratios. Take the inverse image of their relative
algebraic closure to apply the local universal property. -/

@[expose] public section
noncomputable section
open IsLocalRing
open scoped Classical nonZeroDivisors IntermediateField.algebraAdjoinAdjoin
universe u
namespace BCHM.Comparison.FanBlowup
variable {R S L : Type u} [CommRing R] [IsLocalRing R] [CommRing S]
  [IsDomain S] [IsLocalRing S] [IsIntegrallyClosed S] [Field L]

def Preimage (S L : Type u) [CommRing S] [IsLocalRing S] [Field L]
    [Algebra L (ResidueField S)] : Subring S :=
  (integralClosure L (ResidueField S)).toSubring.comap (R := S) (residue S)

theorem preimage_normal [Algebra L (ResidueField S)] :
    IsIntegrallyClosed (Preimage S L) := by
  let A := Preimage S L
  let B := integralClosure L (ResidueField S)
  let f : A →+* B := ((residue S).comp A.subtype).codRestrict B (fun x => x.property)
  have : IsIntegrallyClosedIn A S := by
    apply Subring.isIntegrallyClosedIn_iff.mpr
    intro x hx
    have ht : IsIntegral B (residue S x) :=
      IsIntegral.map_of_comp_eq f (residue S) rfl hx
    exact isIntegral_trans _ ht
  exact IsIntegrallyClosed.of_isIntegrallyClosed_of_isIntegrallyClosedIn A S

omit [IsIntegrallyClosed S] [IsDomain S] in
theorem preimage_local [Algebra L (ResidueField S)] :
    IsLocalRing (Preimage S L) ∧ IsLocalHom (Preimage S L).subtype := by
  let A := Preimage S L
  have hu (x : S) (hx : x ∈ A) (h : IsUnit x) : IsUnit (⟨x,hx⟩ : A) := by
    obtain ⟨y,hy⟩ := isUnit_iff_exists_inv.mp h
    have he : residue S y = (residue S x)⁻¹ :=
      eq_inv_of_mul_eq_one_right (by rw [← map_mul,hy,map_one])
    have hy' : y ∈ A := by
      change IsIntegral L (residue S y)
      rw [he]
      exact (show IsIntegral L (residue S x) from hx).inv
    exact isUnit_iff_exists_inv.mpr ⟨⟨y,hy'⟩,Subtype.ext hy⟩
  exact ⟨A.isLocalRing_of_unit hu,⟨fun x => hu x.val x.property⟩⟩

omit [IsLocalRing R] in
theorem Initial.algebraic {f : R →+* S} {I : Ideal R} (h : Initial f I)
    (L : Type u) [Field L] [Algebra L (ResidueField S)]
    (hf : ∀ r, IsIntegral L (residue S (f r))) (c : R) (hc : c ∈ I) (hc0 : f c ≠ 0)
    (hs : ∀ t ∈ I, ∃ s : S, f t = f c * s ∧ IsIntegral L (residue S s)) :
    Algebra.IsAlgebraic L (ResidueField S) := by
  let A := Preimage S L
  have ⟨ha,hi⟩ := preimage_local (S := S) (L := L)
  have := preimage_normal (S := S) (L := L)
  let g : R →+* A := f.codRestrict A hf
  have hm : I.map g = Ideal.span {g c} := by
    refine le_antisymm (Ideal.map_le_iff_le_comap.mpr ?_)
      ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem g hc))
    intro t ht
    obtain ⟨s,he,hb⟩ := hs t ht
    exact Ideal.mem_span_singleton.mpr ⟨⟨s,hb⟩,Subtype.ext he⟩
  have hs' := h.2 A g rfl ⟨_,fun h0 => hc0 (congrArg Subtype.val h0),hm⟩
  refine ⟨fun x => ?_⟩
  obtain ⟨s,rfl⟩ := residue_surjective x
  obtain ⟨y,hy⟩ := hs' s
  rw [← hy]
  exact (show IsIntegral L (residue S y.val) from y.property).isAlgebraic

theorem Initial.trdeg {f : R →+* S} [IsLocalHom f] {I : Ideal R} (h : Initial f I)
    (c : R) (hc : c ∈ I) (hc0 : f c ≠ 0)
    (z : ResidueField S)
    (hs : letI := (ResidueField.map f).toAlgebra
          ∀ t ∈ I, ∃ s : S, f t = f c * s ∧
            residue S s ∈ IntermediateField.adjoin (ResidueField R) {z}) :
    letI := (ResidueField.map f).toAlgebra
    Algebra.trdeg (ResidueField R) (ResidueField S) ≤ 1 := by
  let := (ResidueField.map f).toAlgebra
  let A := Algebra.adjoin (ResidueField R) ({z} : Set (ResidueField S))
  let B := IntermediateField.adjoin (ResidueField R) ({z} : Set (ResidueField S))
  have hi (w : ResidueField S) (hw : w ∈ B) : IsIntegral B w :=
    isIntegral_algebraMap (x := (⟨w,hw⟩ : B))
  have hb : Algebra.IsAlgebraic B (ResidueField S) := by
    refine h.algebraic B (fun r => hi _ ?_) c hc hc0 (fun t ht => ?_)
    · exact B.algebraMap_mem (residue R r)
    obtain ⟨s,he,hs'⟩ := hs t ht
    exact ⟨s,he,hi _ hs'⟩
  have : Algebra.IsAlgebraic A B := IsLocalization.isAlgebraic B A⁰
  have : Algebra.IsAlgebraic A (ResidueField S) := Algebra.IsAlgebraic.trans A B (ResidueField S)
  simpa using Algebra.IsAlgebraic.trdeg_le_cardinalMk (ResidueField R) ({z} : Set (ResidueField S))

end BCHM.Comparison.FanBlowup
end
end
