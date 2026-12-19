module

public import BCHM.Session4.ConeGlue
public import BCHM.Session4.StagePatchSection
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF.Line
variable {X Y Z : Scheme.{u}} {m : ℕ} (L : Line X)
namespace Cone
variable (s : PatchSection L (𝟙 X) m)

/-- Local coefficient pulled back to a test scheme lying in the chart. -/
def localCoeff (i : L.I) (f : Y ⟶ X) (h : ∀ y, f y ∈ L.V i) : Γ(Y,⊤) :=
  evalOn f (s.coeff i) (fun y => ⟨trivial,h y⟩)

theorem localCoeff_comp (i : L.I) (a : Z ⟶ Y) (f : Y ⟶ X) (h : ∀ y, f y ∈ L.V i) :
    a.appTop (localCoeff L s i f h) = localCoeff L s i (a ≫ f) (fun z => h (a z)) :=
  evalOn_comp a f _ _

theorem localCoeff_congr {i : L.I} {f g : Y ⟶ X} (e : f = g)
    {hf : ∀ y, f y ∈ L.V i} {hg : ∀ y, g y ∈ L.V i} :
    localCoeff L s i f hf = localCoeff L s i g hg := by subst g; rfl

theorem germ_localCoeff (i : L.I) (f : Y ⟶ X) (h : ∀ y, f y ∈ L.V i) (y : Y) :
    Y.presheaf.germ ⊤ y trivial (localCoeff L s i f h) =
      f.stalkMap y (s.value i (f y) (h y)) :=
  germ_evalOn _ _ _ _

theorem localCoeff_change (i j : L.I) (f : Y ⟶ X) (hi : ∀ y, f y ∈ L.V i)
    (hj : ∀ y, f y ∈ L.V j) :
    localCoeff L s i f hi = factor L i j f hi hj ^ m * localCoeff L s j f hj := by
  apply TopCat.Presheaf.section_ext Y.sheaf
  intro y _
  have he := s.value_match i j (f y) (hi y) (hj y)
  rw [Scheme.Hom.stalkMap_id] at he
  unfold factor
  erw [germ_localCoeff,map_mul,map_pow,germ_evalOn,germ_localCoeff,he,map_mul,map_pow]
  rfl

def polynomial (i : L.I) : Γ(Piece L i,⊤) :=
  localCoeff L s i (proj L i) (fun y => inside L (𝟙 _) y) * coord L i ^ m

theorem polynomial_pull (i : L.I) (a : Y ⟶ Piece L i) :
    a.appTop (polynomial L s i) =
      localCoeff L s i (a ≫ proj L i) (inside L a) * a.appTop (coord L i) ^ m := by
  unfold polynomial
  erw [map_mul,map_pow,localCoeff_comp]

theorem polynomial_agree {i j : L.I} {a : Y ⟶ Piece L i} {b : Y ⟶ Piece L j} (h : Move a b) :
    a.appTop (polynomial L s i) = b.appTop (polynomial L s j) := by
  have hj := inChart (L := L) h.base_eq (inside L b)
  have he := localCoeff_congr L s (i:=j) h.base_eq (hf:=hj) (hg:=inside L b)
  rw [polynomial_pull,polynomial_pull,localCoeff_change L s i j _ _ hj,he,h.scale]
  ring

def valueOnChart (i : L.I) : Piece L i ⟶ 𝔸(PUnit.{u+1}; X) :=
  AffineSpace.homOfVector (proj L i) (fun _ => polynomial L s i)

theorem valueOnChart_agree {i j : L.I} {a : Y ⟶ Piece L i} {b : Y ⟶ Piece L j} (h : Move a b) :
    a ≫ valueOnChart L s i = b ≫ valueOnChart L s j := by
  unfold valueOnChart
  rw [AffineSpace.comp_homOfVector,AffineSpace.comp_homOfVector,h.base_eq]
  congr 1
  funext
  exact polynomial_agree L s h

def valueMap : L.total ⟶ 𝔸(PUnit.{u+1}; X) :=
  Multicoequalizer.desc (data L).toGlueData.diagram _ (valueOnChart L s) <| by
    rintro ⟨i,j⟩
    change (overlap L i j).ι ≫ valueOnChart L s i =
      changeChart L i j ≫ (overlap L j i).ι ≫ valueOnChart L s j
    rw [← Category.assoc]
    exact valueOnChart_agree L s (changeChart_spec L i j)

theorem chart_valueMap (i : L.I) : L.chart i ≫ valueMap L s = valueOnChart L s i :=
  Multicoequalizer.π_desc _ _ _ _ _

end Cone

/-- Evaluation of a section of the m-th power on vectors of the dual bundle. -/
def eval (s : PatchSection L (𝟙 X) m) : Γ(L.total,⊤) :=
  (Cone.valueMap L s).appTop (AffineSpace.coord X PUnit.unit)

theorem chart_eval (s : PatchSection L (𝟙 X) m) (i : L.I) :
    (L.chart i).appTop (L.eval s) = Cone.polynomial L s i := by
  change (L.chart i ≫ Cone.valueMap L s).appTop (AffineSpace.coord X PUnit.unit) = _
  rw [Cone.chart_valueMap]
  exact AffineSpace.homOfVector_appTop_coord _ _ _

end BCHM.BPF.Line
end
