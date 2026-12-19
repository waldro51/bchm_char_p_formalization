module

public import BCHM.Session1.KleimanSheaf
import BCHM.Session1.FrameRelations
import StacksFrontier.AlgebraicGeometry.Meromorphic.DenominatorSupport

/-! The quotient by a fixed effective divisor is supported away
from the generic point. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
universe u
namespace BCHM.Session1.Kleiman
open Foundations.Rational
variable {k : Type u} [Field k] {X : Variety k} (hx : IsNormal X.S)
  {T : Divisor X}

lemma section_increase {V : X.S.Opens} {s : X.F} {D E : Divisor X}
    (h : IsSection D V 1 s) (hle : ∀ P : Prime X, P.val ∈ V → D P ≤ E P) :
    IsSection E V 1 s := by
  by_cases hs : s = 0
  · exact Or.inl hs
  apply (unroundedSectionTest _ _ _ _ hs).mpr
  intro P hP
  exact ((unroundedSectionTest _ _ _ _ hs).mp h P hP).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hle P hP) (Nat.cast_nonneg _)))

def effective_inclusion (h : 0 ≤ T) :
    (show X.S.Modules from sheaf hx 0) ⟶ sheaf hx T := by
  refine ⟨{app := fun U => ModuleCat.ofHom ?_,naturality := ?_}⟩
  · exact {
      toFun := fun s => (⟨(show space hx 0 U.unop from s).val,fun a =>
        section_increase ((show space hx 0 U.unop from s).property a) (fun P _ => h P)⟩ :
          space hx T U.unop)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  · intro U V i
    ext s
    rfl

theorem mono_inclusion (h : 0 ≤ T) : Mono (effective_inclusion hx h) := by
  constructor
  intro M f g e
  ext U s
  apply Subtype.ext
  exact congrArg (fun φ : M ⟶ sheaf hx T =>
    (show space hx T U from φ.val.app (op U) s).val) e

theorem inclusion_support (h : 0 ≤ T) :
    _root_.SheafOfModules.supp (cokernel (effective_inclusion hx h)) ≠ Set.univ := by
  have hc : IsClosed (support T) := isClosed_biUnion_finset fun _ _ => isClosed_closure
  let W : X.S.Opens := ⟨_,hc.isOpen_compl⟩
  have hs : _root_.SheafOfModules.supp (cokernel (effective_inclusion hx h)) ⊆ support T := by
    refine AlgebraicGeometry.supp_cokernel_subset X.S (effective_inclusion hx h)
      (support T) (fun x hx' => ⟨W,hx',fun V hv => ?_⟩)
    intro t
    let s : space hx T V := t
    have he (P : Prime X) (hp : P.val ∈ V) : T P ≤ (0 : Divisor X) P := by
      rw [Finsupp.zero_apply]
      apply le_of_eq
      exact Finsupp.notMem_support_iff.mp fun hP =>
        (show P.val ∉ support T from hv hp) (Set.mem_iUnion₂.mpr
          ⟨P,hP,subset_closure (Set.mem_singleton _)⟩)
    exact ⟨(⟨s.val,fun a => section_increase (s.property a) he⟩ : space hx 0 V),rfl⟩
  intro e
  obtain ⟨Q, _, hQ⟩ := Set.mem_iUnion₂.mp (hs (show genericPoint X.S ∈
    _root_.SheafOfModules.supp (cokernel (effective_inclusion hx h)) by rw [e]; trivial))
  have he : Q.val = genericPoint X.S :=
    ((specializes_iff_mem_closure.mpr hQ).antisymm (genericPoint_specializes _)).eq
  have hq := Q.property
  rw [he, show Order.coheight (genericPoint X.S) = 0 from Order.coheight_top _] at hq
  exact zero_ne_one hq

end BCHM.Session1.Kleiman
end
