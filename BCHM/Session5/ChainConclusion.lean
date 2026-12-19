module

public import BCHM.Session5.ChainFibre
public import BCHM.Session5.ChainLocus
import BCHM.Session5.MovDetect
import StacksFrontier.AlgebraicGeometry.Varieties.FunctionFieldEquivalence.Basic

/-! Chains through very general points on the normalized fibres of
the rational quotient. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NR.Links
open BCHM.NV
variable {k : Type u} [Field k] [IsAlgClosed k] [Uncountable k]
  {X W U : Variety k} {π : X.S ⟶ U.S} {G : ℕ → Polarized π}
  {Q : MapGraph π} {c : Modification W X} {g : W.S ⟶ Q.Y.S}
attribute [local instance] Variety.scalars

private theorem finiteness {A B : Variety k} (f : A.S ⟶ B.S)
    (h : f ≫ B.toSpec = A.toSpec) : LocallyOfFiniteType f := by
  have : LocallyOfFiniteType (f ≫ B.toSpec) := h.symm ▸ varietyFiniteType A
  exact locallyOfFiniteType_of_comp f B.toSpec

theorem Diagram.good (M : Diagram G Q c g) (hg : g ≫ Q.Y.toSpec = W.toSpec) :
    VeryGeneral M.D M.Good := by
  have := W.compact
  have := M.D.compact
  have : AlgebraicGeometry.IsNoetherian W.S := {}
  have : AlgebraicGeometry.IsNoetherian M.D.S := {}
  have := finiteness g hg
  have : AlgebraicGeometry.IsNoetherian (pullback g g : Scheme.{u}) := {}
  let a := pullback.fst g g
  have hf : M.square ≫ a = M.v 0 := pullback.lift_fst _ _ _
  have : LocallyOfFiniteType (M.square ≫ a) := hf.symm ▸ finiteness _ (M.overK 0)
  have := locallyOfFiniteType_of_comp M.square a
  have h₁ := lifts M.square M.generic
  have h₂ : VeryGeneral M.D (fun d => ∀ i, ∀ t : M.D.S, t ⤳ d → LiftsAt (M.v i) t) := by
    apply allFin
    intro i
    have := finiteness (M.v i) (M.overK i)
    have : IsDominant (M.v i) := ⟨M.dense i⟩
    apply lifts
    rw [map_genericPoint_of_isDominant,genericPoints_eq_singleton]
    exact Set.mem_singleton _
  exact (M.members.inter (h₂.inter h₁)).imp fun d hd =>
    ⟨hd.1,hd.2.1,hd.2.2 d (specializes_refl _)⟩

theorem Diagram.general (M : Diagram G Q c g) (hg : g ≫ Q.Y.toSpec = W.toSpec)
    (hd : DenseRange g) :
    VeryGeneral Q.Y fun y => ∀ F : NormalizedFibre g y, M.Result F := by
  obtain ⟨H,hH,h,hgood⟩ := avoidOfGeneral (M.good hg)
  have he : (M.v 0 ≫ g) ≫ Q.Y.toSpec = M.D.toSpec := by rw [Category.assoc,hg,M.overK]
  have hr : DenseRange (M.v 0 ≫ g) := hd.comp (M.dense 0) g.continuous
  refine (h.push _ he hr).imp ?_
  rintro y ⟨p,hp,hpy,hh⟩ F
  have hy := closedImage _ he p hp
  rw [hpy] at hy
  exact M.specialize hg hy F hH hgood p hp hh hpy

theorem onFibres (hπ : ProjectiveOver π) (h : NullFamily G)
    (e : Q.Y.F →ₐ[k] X.F) (a : X.F →ₐ[k] Q.W.F) (ha : FieldMap Q.a.f a)
    (hb : FieldMap Q.b (a.comp e)) (hl : ChainField G e.fieldRange)
    (hc : Resolves Q c g) (hg : g ≫ Q.Y.toSpec = W.toSpec) :
    VeryGeneral Q.Y fun y => ∀ F : NormalizedFibre g y,
      ∀ (P : F.F.S → F.F.S → Prop) (V : F.F.S → Prop),
        VeryGeneral F.F (fun x => VeryGeneral F.F (P x)) → VeryGeneral F.F V →
          ∃ (n : ℕ) (x : Fin (n+1) → F.F.S), P (x 0) (x (Fin.last n)) ∧
            (∀ i, IsClosed ({x i} : Set F.F.S) ∧ V (x i)) ∧
            ∀ i : Fin n, ∃ C : Curve X, NullCurve G C ∧ Contracted Q C ∧
              Meets C ((F.a.f ≫ F.i ≫ c.f) (x i.castSucc)) ∧
              Meets C ((F.a.f ≫ F.i ≫ c.f) (x i.succ)) := by
  have hf := resolve e a ha hb c g hc
  obtain ⟨Ω,hΩ,halg,hac,hu,x,z,hh,hη⟩ := genericPair g hg
  have he := pointUniqueField ((fieldPoint_comp x hf).symm.trans
    (hh.trans (fieldPoint_comp z hf)))
  have hs : Chain G (x.comp (pull c).toAlgHom) (z.comp (pull c).toAlgHom) := by
    apply chainsOverField hu hπ h hl
    intro t ht
    obtain ⟨s,rfl⟩ := AlgHom.mem_fieldRange.mp ht
    exact DFunLike.congr_fun he s
  obtain ⟨M⟩ := spread e hl c g hf (fun F => incidenceDetection Q F hπ e a ha hb hl)
    x z hh hη hs
  have hd : DenseRange g := fun y => (genericPoint_specializes y).mem_closed
    isClosed_closure (subset_closure ⟨_,hf.generic⟩)
  exact (M.general hg hd).imp fun _ h F P V hp hv => ⟨M.n,h F P V hp hv⟩

end BCHM.NR.Links
end
