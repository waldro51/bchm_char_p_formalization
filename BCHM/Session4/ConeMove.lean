module

public import BCHM.Session4.ConeCoord
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF.Line.Cone
variable {X Y Z : Scheme.{u}} {L : Line X} {i j k : L.I}

theorem inChart {f g : Y ⟶ X} (e : f = g) (h : ∀ y, g y ∈ L.V j) :
    ∀ y, f y ∈ L.V j := by rw [e]; exact h

theorem factor_congr {f g : Y ⟶ X} (e : f = g)
    {hi : ∀ y, f y ∈ L.V i} {hj : ∀ y, f y ∈ L.V j}
    {hi' : ∀ y, g y ∈ L.V i} {hj' : ∀ y, g y ∈ L.V j} :
    factor L i j f hi hj = factor L i j g hi' hj' := by subst g; rfl

/-- Transition between two vector coordinates over a common test scheme. -/
structure Move (a : Y ⟶ Piece L i) (b : Y ⟶ Piece L j) : Prop where
  base_eq : a ≫ proj L i = b ≫ proj L j
  scale : b.appTop (coord L j) = a.appTop (coord L i) *
    factor L i j (a ≫ proj L i) (inside L a) (inChart (L := L) base_eq (inside L b))

namespace Move
variable {a : Y ⟶ Piece L i} {b : Y ⟶ Piece L j} {c : Y ⟶ Piece L k}

theorem eq {d : Y ⟶ Piece L i} (h : Move a d) : a = d := by
  apply piece_ext L h.base_eq
  rw [h.scale,factor_self,mul_one]

theorem unique {d : Y ⟶ Piece L j} (h : Move a b) (g : Move a d) : b = d := by
  apply piece_ext L (h.base_eq.symm.trans g.base_eq)
  rw [h.scale,g.scale]

theorem trans (h : Move a b) (g : Move b c) : Move a c := by
  refine ⟨h.base_eq.trans g.base_eq,?_⟩
  have hk := inChart (L := L) (h.base_eq.trans g.base_eq) (inside L c)
  rw [g.scale,h.scale,mul_assoc]
  have he := factor_congr (L := L) (i := j) (j := k) h.base_eq.symm
    (hi := inside L b) (hj := inChart (L := L) g.base_eq (inside L c))
    (hi' := inChart (L := L) h.base_eq (inside L b)) (hj' := hk)
  rw [he,factor_mul]

theorem precomp (h : Move a b) (d : Z ⟶ Y) : Move (d ≫ a) (d ≫ b) := by
  refine ⟨by rw [Category.assoc,Category.assoc,h.base_eq],?_⟩
  change d.appTop (b.appTop _) = d.appTop (a.appTop _) * _
  rw [h.scale,map_mul]
  unfold factor
  erw [evalOn_comp]
  exact congrArg (fun t => d.appTop (a.appTop (coord L i)) * t)
    (factor_congr (L := L) (i := i) (j := j) (Category.assoc d a (proj L i)).symm
      (hi := fun z => inside L a (d z)) (hi' := inside L (d ≫ a))
      (hj := fun z => inChart (L := L) h.base_eq (inside L b) (d z))
      (hj' := inChart (L := L) (by rw [Category.assoc,h.base_eq,← Category.assoc]) (inside L (d ≫ b))))

end Move

/-- Form a morphism to a chart with chosen coordinate. -/
def vector (f : Y ⟶ X) (h : ∀ y, f y ∈ L.V i) (t : Γ(Y,⊤)) : Y ⟶ Piece L i :=
  AffineSpace.homOfVector (IsOpenImmersion.lift (L.V i).ι f
    (by rw [(L.V i).range_ι]; rintro _ ⟨y,rfl⟩; exact h y)) (fun _ => t)

@[reassoc (attr := simp)]
theorem vector_proj (f : Y ⟶ X) (h : ∀ y, f y ∈ L.V i) (t : Γ(Y,⊤)) :
    vector (L:=L) f h t ≫ proj L i = f := by
  unfold vector proj base
  rw [← Category.assoc,AffineSpace.homOfVector_over,IsOpenImmersion.lift_fac]

@[simp]
theorem vector_coord (f : Y ⟶ X) (h : ∀ y, f y ∈ L.V i) (t : Γ(Y,⊤)) :
    (vector (L:=L) f h t).appTop (coord L i) = t :=
  AffineSpace.homOfVector_appTop_coord _ _ _

def move (a : Y ⟶ Piece L i) (j : L.I) (h : ∀ y, (a ≫ proj L i) y ∈ L.V j) :
    Y ⟶ Piece L j :=
  vector (L:=L) _ h (a.appTop (coord L i) * factor L i j _ (inside L a) h)

theorem move_spec (a : Y ⟶ Piece L i) (j : L.I) (h : ∀ y, (a ≫ proj L i) y ∈ L.V j) :
    Move a (move a j h) := by
  refine ⟨by unfold move; rw [vector_proj],?_⟩
  unfold move
  rw [vector_coord]

end BCHM.BPF.Line.Cone
end
