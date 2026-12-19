module

public import BCHM.Session1.KleimanPicard
import BCHM.Session1.FrameRelations
import Mathlib.Data.Fintype.EquivFin

/-! Choosing integral Cartier frames for finitely many residue classes. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Stacks.Picard
open scoped Classical
universe u
namespace BCHM.Foundations.Picard
open Session1 Session1.Kleiman
variable {k : Type u} [Field k] {X : Variety k}

theorem frame_reps (hx : IsNormal X.S) (ℓ : ℕ)
    {T : Type*} [Finite T] (c : ofScheme X.S → T)
    (h : ∀ x y, c x = c y → ∃ z : ofScheme X.S, ℓ • z = x - y) :
    ∃ (r : ℕ) (D : Fin r → Divisor X), (∀ i, Cartier (D i)) ∧
      ∀ E : Divisor X, Cartier E →
        ∃ (i : Fin r) (G : Divisor X), Cartier G ∧ LinEq E (D i + ℓ • G) := by
  let b : integral X → T := fun F => c (pic hx F)
  letI := Fintype.ofFinite (Set.range b)
  let e := Fintype.equivFin (Set.range b)
  choose A hA using fun z : Set.range b => show ∃ D, b D = z.val from z.property
  refine ⟨_,fun i => (A (e.symm i)).val,fun i => (A (e.symm i)).property,fun E hE => ?_⟩
  let F : integral X := ⟨E,hE⟩
  let z : Set.range b := ⟨b F,F,rfl⟩
  obtain ⟨x,hx'⟩ := h (pic hx F) (pic hx (A z)) (hA z).symm
  obtain ⟨G,hG⟩ := represented hx x
  have heq : pic hx (F - (A z + ℓ • G)) = 0 := by
    rw [map_sub,map_add,map_nsmul,hG,hx',add_sub_cancel,sub_self]
  refine ⟨e z,G.val,G.property,?_⟩
  simp only [e.symm_apply_apply]
  exact restrict_principal hx (of_pull hx hx (𝟙 X.S) 0 (F - (A z + ℓ • G))
    (by rw [schemePullbackClass_id,map_zero,heq]))

end BCHM.Foundations.Picard
end
