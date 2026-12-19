module
public import BCHM.Session4.GroundPair
public import BCHM.Session3.SmallModel
import BCHM.Session3.Projective
import BCHM.Session2.ChartOpen
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.IsoOverDenseOpen
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! Prime divisors above a fixed prime and the exceptional divisors of a
modification after extending algebraically closed constants. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Session3.Ground
open Session4.Ground NV.ScalarExtension
variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed k] [IsAlgClosed Ω]
  {X W : Variety k} {Y Z : Variety Ω} (R : Change X Y) (C : Change W Z)
  (a : Modification X W) (b : Modification Y Z)

theorem above (P : Prime X) : ∃ Q : Prime Y, R.f Q.val = P.val := by
  obtain ⟨y,hy⟩ := R.surj.surj P.val
  have h : IsDiscreteValuationRing (X.S.presheaf.stalk (R.f y)) := by
    rw [hy]
    exact primeStalkDVR R.sourceNormal P
  obtain ⟨t,ht⟩ := IsDiscreteValuationRing.exists_irreducible (X.S.presheaf.stalk (R.f y))
  let u : X.F := algebraMap (X.S.presheaf.stalk (R.f y)) X.S.functionField t
  have hn : u ≠ 0 := Scheme.algebraMap_functionField_ne_zero ht.ne_zero
  have hn' := (map_ne_zero_iff _ R.i.injective).mpr hn
  let A := {Q : Prime Y | ord Q (R.i u) ≠ 0}
  have hfin : A.Finite := finiteOrderSupport _
  let O : Y.S.Opens := ⟨(⋃ Q ∈ A, Q.locus)ᶜ,
    (hfin.isClosed_biUnion fun _ _ => isClosed_closure).isOpen_compl⟩
  by_contra! hex
  have ho : y ∈ O := by
    intro he
    obtain ⟨Q,hQ,hm⟩ := Set.mem_iUnion₂.mp he
    rcases R.primeImage Q with hq|hq
    · exact hQ (genericOrder R.generic Q hq u hn)
    have hs : R.f Q.val ⤳ P.val :=
      hy ▸ (specializes_iff_mem_closure.mpr hm).map R.f.continuous
    exact hex Q (congrArg Subtype.val (Models.prime_eq (P := P) (Q := ⟨_,hq⟩) hs).symm)
  obtain ⟨v,hv,he⟩ := ChartDivisor.germ_unit_of_order_zero R.normal ho _ hn' (by
    intro Q hQ
    by_contra hne
    exact hQ (Set.mem_iUnion₂.mpr ⟨Q,hne,subset_closure (Set.mem_singleton _)⟩))
  have ht' : R.f.stalkMap y t = v := IsFractionRing.injective (Y.S.presheaf.stalk y)
    Y.S.functionField ((compatible_stalk R.generic y t).trans he.symm)
  rw [← ht'] at hv
  exact ht.not_isUnit ((isUnit_map_iff (R.f.stalkMap y).hom _).mp hv)

theorem above_generic (hp : IsPullback R.f b.f a.f C.f)
    (Q : Prime Y) (hq : R.f Q.val = genericPoint X.S) :
    Order.coheight (b.f Q.val) = 1 := by
  have := isProper_of_isProjectiveMorphism _ a.projective.1
  have : Finite (irreducibleComponents X.S) := by rw [irreducibleComponents_eq_singleton]; infer_instance
  have : Finite (irreducibleComponents W.S) := by rw [irreducibleComponents_eq_singleton]; infer_instance
  obtain ⟨V,hd,hi⟩ := exists_dense_open_isIso_morphismRestrict_of_isBirational a.f a.birational
    (Or.inl inferInstance) (Or.inl ⟨inferInstance,inferInstance⟩)
  let D := C.f ⁻¹ᵁ V
  have hd' : IsIso (b.f ∣_ D) := by
    have h := (isPullback_morphismRestrict b.f D).paste_vert hp.flip
    unfold D at h
    rw [← morphismRestrict_ι] at h
    exact (h.of_bot' (isPullback_morphismRestrict a.f V)).isIso_fst_of_isIso hi
  have hm : b.f Q.val ∈ D := by
    change (b.f ≫ C.f) Q.val ∈ V
    rw [← hp.w,Scheme.Hom.comp_apply,hq,Comparison.Refinement.generic a]
    obtain ⟨x,hx⟩ := hd.nonempty
    exact (genericPoint_specializes x).mem_open V.isOpen hx
  exact (Comparison.Refinement.localHeight hd' Q.val hm).trans Q.property

theorem above_prime (hp : IsPullback R.f b.f a.f C.f)
    (Q : Prime Y) (P : Prime X) (hq : R.f Q.val = P.val) :
    Order.coheight (b.f Q.val) = 1 ↔ Order.coheight (a.f P.val) = 1 := by
  have he : C.f (b.f Q.val) = a.f P.val := by
    change (b.f ≫ C.f) Q.val = _
    rw [← hp.w,Scheme.Hom.comp_apply,hq]
  constructor
  · intro h
    rw [← he]
    exact (C.primeImage ⟨_,h⟩).resolve_left
      (fun hz => avoidsGeneric a R.sourceNormal P (he.symm.trans hz))
  intro h
  obtain ⟨V,hv,hi⟩ := a.isoAtPrime C.sourceNormal ⟨_,h⟩
  let D := C.f ⁻¹ᵁ V
  have hd' : IsIso (b.f ∣_ D) := by
    have h := (isPullback_morphismRestrict b.f D).paste_vert hp.flip
    unfold D at h
    rw [← morphismRestrict_ι] at h
    exact (h.of_bot' (isPullback_morphismRestrict a.f V)).isIso_fst_of_isIso hi
  have hm : b.f Q.val ∈ D := by
    change C.f (b.f Q.val) ∈ V
    rw [he]
    exact hv
  exact (Comparison.Refinement.localHeight hd' Q.val hm).trans Q.property

theorem small_iff (hp : IsPullback R.f b.f a.f C.f) : Small b ↔ Small a := by
  constructor
  · intro h P
    obtain ⟨Q,hq⟩ := above R P
    exact (above_prime R C a b hp Q P hq).mp (h Q)
  · intro h Q
    rcases R.primeImage Q with hq|hq
    · exact above_generic R C a b hp Q hq
    exact (above_prime R C a b hp Q ⟨_,hq⟩ rfl).mpr (h _)

end BCHM.Session3.Ground
end
