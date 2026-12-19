module

public import BCHM.Session4.StageIdeal
public import BCHM.Session4.FibreDimensions
public import BCHM.Session2.ResolutionBlowup
public import StacksFrontier.AlgebraicGeometry.Blowup.ReesAlgebra.BlowUp
public import StacksFrontier.AlgebraicGeometry.Descent.SchemeProperty.Regular
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierWeilDivisor
public import StacksFrontier.AlgebraicGeometry.Blowup.SmoothCentre
public import StacksFrontier.AlgebraicGeometry.Variety.Smooth.RegularSmooth
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4
open BPF Resolution
variable {k : Type u} [Field k] {X Y U : Variety k} {π : X.S ⟶ U.S} {L : Divisor X}

private theorem closedPointKer {S : Scheme.{u}} {z : S} (hz : IsClosed ({z} : Set S)) :
    (S.fromSpecResidueField z).ker = Scheme.IdealSheafData.vanishingIdeal ⟨{z},hz⟩ := by
  let i := S.fromSpecResidueField z
  have : IsClosedImmersion i := isClosed_singleton_iff_isClosedImmersion.mp hz
  have he : i.ker.support = (⟨{z},hz⟩ : Closeds S) := by
    ext x
    change x ∈ (i.ker.support : Set S) ↔ x ∈ ({z} : Set S)
    rw [Scheme.Hom.support_ker,Scheme.range_fromSpecResidueField,hz.closure_eq]
  change i.ker = _
  rw [← he,Scheme.IdealSheafData.vanishingIdeal_support]
  refine le_antisymm (Scheme.IdealSheafData.le_radical _) (fun A => ?_)
  rw [Scheme.IdealSheafData.radical_ideal,Scheme.Hom.ker_apply]
  rintro t ⟨n,hn⟩
  rw [RingHom.mem_ker,map_pow] at hn
  exact RingHom.mem_ker.mpr (isNilpotent_iff_eq_zero.mp ⟨n,hn⟩)

private theorem invertibleIdeal {S : Scheme.{u}} {I : S.IdealSheafData}
    (h : ∀ x, InvertibleAt I x) : Stacks.Divisors.IsEffectiveCartierDivisor I := by
  apply Stacks.Divisors.isEffectiveCartierDivisor_of_forall_exists_affineOpen
  intro x
  obtain ⟨A, hx, s, hs, he⟩ := h x
  exact ⟨A.1, A.2, hx, s, isRegular_iff_mem_nonZeroDivisors.mpr hs, he⟩

/-- The supplied universal property identifies the prescribed model with
the projective blowup. This allows the smooth-centre theorem to apply. -/
theorem isoOfBlowup {S T : Scheme.{u}} {I : S.IdealSheafData} {f : T ⟶ S}
    (h : BlowupOf I f) : ∃ e : T ≅ blowUp I, e.hom ≫ blowUpToBase I = f := by
  obtain ⟨hc,⟨t⟩⟩ := Stacks.Blowup.isTerminal_blowUp I
  let Y : Stacks.Blowup.CartierOver I := ⟨Over.mk f, invertibleIdeal h.1⟩
  let D : Stacks.Blowup.CartierOver I := ⟨Over.mk (blowUpToBase I), hc⟩
  let a := (t.from Y).hom.left
  have ha : a ≫ blowUpToBase I = f := Over.w (t.from Y).hom
  obtain ⟨b,hb,hb'⟩ := h.2 (blowUp I) (blowUpToBase I) fun y => by
    obtain ⟨U,hU,hy,s,hs,he⟩ :=
      Stacks.Divisors.exists_affineOpen_ideal_eq_span_of_isEffectiveCartierDivisor
        (I.comap (blowUpToBase I)) hc y
    exact ⟨⟨U,hU⟩,hy,s,isRegular_iff_mem_nonZeroDivisors.mp hs,he⟩
  refine ⟨⟨a,b,?_,?_⟩,ha⟩
  · have hu := h.2 T f h.1
    exact hu.unique (by rw [Category.assoc,hb,ha]) (Category.id_comp _)
  · have he : b ≫ a ≫ blowUpToBase I = blowUpToBase I := by rw [ha,hb]
    exact congrArg (fun q : D ⟶ D => q.hom.left)
      (t.hom_ext (ObjectProperty.homMk (Over.homMk (b ≫ a) (by rwa [Category.assoc])) : D ⟶ D)
        (𝟙 D))

theorem normalPointBlowup [IsAlgClosed k] (R : Quotient π L) (g : Modification Y R.Y)
    (hg : BlowupOf (PointIdeal R) g.f) : IsNormal Y.S := by
  let i := R.Y.S.fromSpecResidueField R.z
  have : IsClosedImmersion i := isClosed_singleton_iff_isClosedImmersion.mp R.closed
  have : LocallyOfFiniteType R.Y.toSpec := finiteTypeStructure R.Y
  have : IsIso (i ≫ R.Y.toSpec) := by
    rw [show i ≫ R.Y.toSpec = _ from (SpecMap_residueFieldIsoBase_inv R.Y.toSpec R.z R.closed).symm]
    infer_instance
  have : Smooth R.Y.toSpec := smooth_of_isRegular_over_perfectField R.Y.toSpec
    ((isRegular_iff_regular_stalks _).mpr ⟨inferInstance,R.smooth⟩)
  have hs := Stacks.AlgebraicGeometry.smooth_blowUpToBase_comp R.Y.toSpec i
  rw [show i.ker = PointIdeal R from closedPointKer R.closed] at hs
  obtain ⟨e,he⟩ := isoOfBlowup hg
  have : Smooth (g.f ≫ R.Y.toSpec) := by rw [← he,Category.assoc]; infer_instance
  exact isNormal_of_isRegular _ (isRegular_of_smooth_over_field (g.f ≫ R.Y.toSpec))

end BCHM.Session4
end
end
