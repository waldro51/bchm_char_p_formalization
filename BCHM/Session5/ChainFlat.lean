module

public import BCHM.Session5.Universal
public import BCHM.Session5.MovGeneral
import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.DenseFlatLocus

/-! Lifting generalizations at a general point of a chart. We pass
to the reduced component of the target, allowing a nonreduced fibre
square in the inseparable case. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NR.Links
open BCHM.NV
variable {k : Type u} [Field k] {D : Variety k}

theorem generalOpen {O : Set D.S} (ho : IsOpen O) (h : genericPoint D.S ∈ O) :
    VeryGeneral D (fun x => x ∈ O) :=
  ⟨fun _ => Oᶜ,fun _ => ⟨ho.isClosed_compl,fun e => e.ge (Set.mem_univ _) h⟩,
    fun _ _ hx => not_not.mp (hx 0)⟩

def LiftsAt {P : Scheme.{u}} (f : D.S ⟶ P) (d : D.S) : Prop :=
  ∀ p : P, p ⤳ f d → ∃ d' : D.S, d' ⤳ d ∧ f d' = p

private theorem inside {P : Scheme.{u}} [NoetherianSpace P] {p : P}
    (hp : p ∈ genericPoints P) :
    ∃ O : Set P, IsOpen O ∧ p ∈ O ∧ O ⊆ closure {p} := by
  let Z := closure ({p} : Set P)
  let S := irreducibleComponents P \ {Z}
  have hf : S.Finite := NoetherianSpace.finite_irreducibleComponents.sdiff
  have hc : IsClosed (⋃₀ S) := hf.isClosed_sUnion (fun t h =>
    isClosed_of_mem_irreducibleComponents t h.1)
  refine ⟨_,hc.isOpen_compl,?_,subset_closure.trans
    (closure_sUnion_irreducibleComponents_sdiff_singleton
      NoetherianSpace.finite_irreducibleComponents Z hp).le⟩
  rintro ⟨T,⟨ht,ne⟩,hm⟩
  have hle : Z ⊆ T := closure_minimal (Set.singleton_subset_iff.mpr hm)
    (isClosed_of_mem_irreducibleComponents T ht)
  exact ne (Set.Subset.antisymm (hp.2 ht.1 hle) hle)

set_option maxHeartbeats 900000 in
theorem lifts {P : Scheme.{u}} [NoetherianSpace P] (f : D.S ⟶ P)
    [LocallyOfFiniteType f] (hp : f (genericPoint D.S) ∈ genericPoints P) :
    VeryGeneral D (fun d => ∀ z : D.S, z ⤳ d → LiftsAt f z) := by
  let p := f (genericPoint D.S)
  let I := Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({p} : Set P))
  let i := I.subschemeι
  have hi : Set.range i = closure {p} := Scheme.IdealSheafData.range_subschemeι_vanishingIdeal _
  have hir : IsIrreducible (Set.range i) := hi.symm ▸ isIrreducible_singleton.closure
  have : IrreducibleSpace I.subscheme := Scheme.IdealSheafData.irreducibleSpace_subscheme _ _ hir
  have hsub : Set.range f ⊆ Set.range i := by
    rintro _ ⟨d,rfl⟩
    exact hi.ge (specializes_iff_mem_closure.mp ((genericPoint_specializes d).map f.continuous))
  obtain ⟨a,ha⟩ := factorReduced i f hsub
  have := D.compact
  have : AlgebraicGeometry.IsNoetherian D.S := {}
  have : LocallyOfFiniteType (a ≫ i) := ha.symm ▸ inferInstanceAs (LocallyOfFiniteType f)
  have := locallyOfFiniteType_of_comp a i
  obtain ⟨U,hu,hflat,_⟩ := exists_dense_open_flat_finitePresentation_structureSheaf a
  rw [Scheme.Hom.resLE_eq_morphismRestrict] at hflat
  have he (d : D.S) : i (a d) = f d := congrArg (fun l : D.S ⟶ P => l d) ha
  have hη : a (genericPoint D.S) ∈ U := by
    obtain ⟨x,hx⟩ := hu.nonempty
    have hs : a (genericPoint D.S) ⤳ x := by
      apply i.isClosedEmbedding.isEmbedding.isInducing.specializes_iff.mp
      rw [he]
      exact specializes_iff_mem_closure.mpr (hi.le (Set.mem_range_self x))
    exact hs.mem_open U.isOpen hx
  obtain ⟨O,ho,hm,hs⟩ := inside hp
  refine ((generalOpen (D := D) (U.isOpen.preimage a.continuous) hη).inter
    (generalOpen (D := D) (ho.preimage f.continuous) hm)).imp ?_
  rintro x ⟨hx,hx'⟩ d hdx q hq
  have hd := hdx.mem_open (U.isOpen.preimage a.continuous) hx
  have hd' := hdx.mem_open (ho.preimage f.continuous) hx'
  obtain ⟨b,hb⟩ := hi.ge (hs (hq.mem_open ho hd'))
  have hba : b ⤳ a d := by
    apply i.isClosedEmbedding.isEmbedding.isInducing.specializes_iff.mp
    rwa [he,hb]
  let u : U.toScheme := ⟨b,hba.mem_open U.isOpen hd⟩
  let v : (a ⁻¹ᵁ U).toScheme := ⟨d,hd⟩
  have huv : u ⤳ (a ∣_ U) v := by
    apply U.ι.isEmbedding.isInducing.specializes_iff.mp
    change b ⤳ ((a ∣_ U) v).val
    rw [morphismRestrict_base_coe]
    exact hba
  obtain ⟨z,hz,hz'⟩ := Flat.generalizingMap (a ∣_ U) huv
  refine ⟨z.val,hz.map (a ⁻¹ᵁ U).ι.continuous,?_⟩
  rw [← he,← morphismRestrict_base_coe a U z,hz']
  exact hb

end BCHM.NR.Links
end
