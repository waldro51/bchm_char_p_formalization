module

public import BCHM.Session1.KleimanDegree
public import BCHM.Session1.KleimanAdvance
import Mathlib.Topology.KrullDimension
import Mathlib.Tactic.Linarith

/-! The starting dimensions of the induction. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Session1.Kleiman
variable {k : Type u} [Field k] {X : Variety k} {D : Divisor X}

theorem point_ample (hdim : topologicalKrullDim X.S = 0) (hd : Cartier D) :
    AmpleCartier (toBase X) D := by
  letI : PartialOrder X.S :=
    { (inferInstance : Preorder X.S) with
      le_antisymm := fun _ _ h g =>
        ((Scheme.le_iff_specializes.mp g).antisymm (Scheme.le_iff_specializes.mp h)).eq }
  have ho : Order.krullDim X.S = 0 := by
    rw [← Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X.S))]
    exact hdim
  have hS : Subsingleton X.S := Order.krullDim_eq_zero_iff_of_orderTop.mp ho
  have he (P : Prime X) : False := by
    have h := P.property
    rw [Subsingleton.elim P.val (genericPoint X.S),
      show Order.coheight (genericPoint X.S) = 0 from Order.coheight_top _] at h
    exact zero_ne_one h
  refine ample_of_system ⟨hd,fun x => ?_⟩
  obtain ⟨_,⟨U,hu,rfl⟩,hx,_⟩ :=
    X.S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  exact ⟨1,U,hx,one_ne_zero,Or.inr (fun P _ => (he P).elim),hu,fun y =>
    ⟨fun _ => ⟨one_ne_zero,⊤,trivial,fun P _ => (he P).elim⟩,
      fun _ => (Subsingleton.elim x y) ▸ hx⟩⟩

theorem curve_ample (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hdim : topologicalKrullDim X.S = 1) (hd : Cartier D) (h : Uniform D) :
    AmpleCartier (toBase X) D := by
  letI : PartialOrder X.S :=
    { (inferInstance : Preorder X.S) with
      le_antisymm := fun _ _ h g =>
        ((Scheme.le_iff_specializes.mp g).antisymm (Scheme.le_iff_specializes.mp h)).eq }
  have ho : 0 < Order.krullDim X.S := by
    rw [← Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X.S))]
    exact zero_lt_one.trans_eq hdim.symm
  have : Nontrivial X.S := Order.krullDim_pos_iff_of_orderTop.mp ho
  let C : Curve X := ⟨X,hx,hdim,hp,𝟙 _,Category.id_comp _,exists_pair_ne _⟩
  obtain ⟨H,d,hh,hd',h⟩ := h
  have hf : AlgebraicGeometry.IsFinite C.f := inferInstanceAs (AlgebraicGeometry.IsFinite (𝟙 X.S))
  have h₀ := (weight_positive hx C hp hh hf).trans_le (h C hf)
  have h₁ := pos_of_mul_pos_right h₀ (Nat.cast_nonneg _)
  let E : integral X := ⟨D,hd⟩
  rw [weight_eq hx C hd] at h₁
  change 0 < (deg C (Stacks.Picard.schemePullbackClass (𝟙 X.S) (pic hx E)) : ℝ) at h₁
  rw [Stacks.Picard.schemePullbackClass_id,Int.cast_pos] at h₁
  exact (ample_iff C E).mpr h₁

end BCHM.Session1.Kleiman
end
