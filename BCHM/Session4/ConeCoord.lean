module

public import BCHM.Types.BasePointFree
public import Mathlib.AlgebraicGeometry.AffineSpace

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
universe u

namespace BCHM.BPF.Line
variable {X Y Z : Scheme.{u}} (L : Line X)
namespace Cone

/-- The local affine-line chart over a trivialization. -/
abbrev Piece (i : L.I) := AffineSpace PUnit.{u+1} (L.V i).toScheme
abbrev base (i : L.I) : Piece L i ⟶ (L.V i).toScheme := Piece L i ↘ (L.V i).toScheme
abbrev proj (i : L.I) : Piece L i ⟶ X := base L i ≫ (L.V i).ι
def coord (i : L.I) : Γ(Piece L i,⊤) := AffineSpace.coord _ PUnit.unit

theorem inside {i : L.I} (a : Y ⟶ Piece L i) (y : Y) : (a ≫ proj L i) y ∈ L.V i :=
  (base L i (a y)).property

theorem piece_ext {i : L.I} {a b : Y ⟶ Piece L i}
    (he : a ≫ proj L i = b ≫ proj L i) (ht : a.appTop (coord L i) = b.appTop (coord L i)) :
    a = b := by
  apply AffineSpace.hom_ext
  · apply (cancel_mono (L.V i).ι).mp
    rw [Category.assoc,Category.assoc]
    exact he
  · rintro ⟨⟩
    exact ht

/-- Evaluation of a section on a test scheme mapping into its domain. -/
def evalOn (f : Y ⟶ X) {U : X.Opens} (s : Γ(X,U)) (h : ∀ y, f y ∈ U) : Γ(Y,⊤) :=
  f.appLE U ⊤ (fun y _ => h y) s

theorem evalOn_comp (a : Z ⟶ Y) (f : Y ⟶ X) {U : X.Opens} (s : Γ(X,U)) (h : ∀ y, f y ∈ U) :
    a.appTop (evalOn f s h) = evalOn (a ≫ f) s (fun y => h (a y)) := by
  have h' : (⊤ : Z.Opens) ≤ a ⁻¹ᵁ (⊤ : Y.Opens) := le_top
  have he := Scheme.Hom.appLE_comp_appLE a f U ⊤ ⊤ (fun y _ => h y) h'
  have ea : a.appLE ⊤ ⊤ h' = a.appTop := by
    rw [Scheme.Hom.appLE,show homOfLE h' = 𝟙 _ from Subsingleton.elim _ _]
    simp
    exact Category.comp_id _
  rw [ea] at he
  exact congrArg (fun t : Γ(X,U) ⟶ Γ(Z,⊤) => t s) he

set_option backward.isDefEq.respectTransparency false in
theorem germ_evalOn (f : Y ⟶ X) {U : X.Opens} (s : Γ(X,U)) (h : ∀ y, f y ∈ U) (y : Y) :
    Y.presheaf.germ ⊤ y trivial (evalOn f s h) =
      f.stalkMap y (X.presheaf.germ U (f y) (h y) s) := by
  unfold evalOn Scheme.Hom.appLE
  erw [CommRingCat.comp_apply,TopCat.Presheaf.germ_res_apply,Scheme.Hom.germ_stalkMap_apply]
  rfl

/-- On the dual bundle the parameter in the target chart is obtained
by multiplying the source parameter by this transition unit. -/
def factor (i j : L.I) (f : Y ⟶ X) (hi : ∀ y, f y ∈ L.V i) (hj : ∀ y, f y ∈ L.V j) : Γ(Y,⊤) :=
  evalOn f (L.u i j).val (fun y => ⟨hi y,hj y⟩)

theorem factor_self (i : L.I) (f : Y ⟶ X) (hi : ∀ y, f y ∈ L.V i) :
    factor L i i f hi hi = 1 := by
  apply TopCat.Presheaf.section_ext Y.sheaf
  intro y _
  unfold factor
  erw [germ_evalOn,map_one]
  have e := L.cocycle i i (f y) ⟨hi y,hi y⟩ i (hi y)
  have hu := (L.u i i).isUnit.map (X.presheaf.germ (L.V i ⊓ L.V i) (f y) ⟨hi y,hi y⟩).hom
  have h := hu.mul_right_cancel (e.trans (one_mul _).symm)
  rw [h,map_one]

theorem factor_mul (i j k : L.I) (f : Y ⟶ X)
    (hi : ∀ y, f y ∈ L.V i) (hj : ∀ y, f y ∈ L.V j) (hk : ∀ y, f y ∈ L.V k) :
    factor L i j f hi hj * factor L j k f hj hk = factor L i k f hi hk := by
  apply TopCat.Presheaf.section_ext Y.sheaf
  intro y _
  unfold factor
  erw [map_mul,germ_evalOn,germ_evalOn,germ_evalOn,← map_mul,L.cocycle i j (f y) ⟨hi y,hj y⟩ k (hk y)]

end Cone
end BCHM.BPF.Line
end
