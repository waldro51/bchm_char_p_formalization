module

public import BCHM.Session4.ConeVector
public import BCHM.Session4.ConeExpand

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF.Line
variable {X Y Z : Scheme.{u}} (L : Line X)

theorem atVector_congr {i : L.I} {f g : Y ⟶ X} (e : f = g)
    {hf : ∀ y, f y ∈ L.V i} {hg : ∀ y, g y ∈ L.V i}
    {t u : Γ(Y,⊤)} (he : t = u) : L.atVector i f hf t = L.atVector i g hg u := by
  subst g u
  rfl

namespace Cone

def onPlane (i : L.I) (f : Y ⟶ X) (h : ∀ y, f y ∈ L.V i) : Plane Y ⟶ L.total :=
  L.atVector i (forget Y ≫ f) (fun y => h (forget Y y)) (variableT Y)

theorem liftVector (i : L.I) (f : Y ⟶ X) (h : ∀ y, f y ∈ L.V i)
    (a : Z ⟶ Y) (t : Γ(Z,⊤)) :
    AffineSpace.homOfVector a (fun _ : PUnit.{u+1} => t) ≫ onPlane L i f h =
      L.atVector i (a ≫ f) (fun z => h (a z)) t := by
  unfold onPlane
  erw [atVector_comp]
  apply atVector_congr
  · rw [← Category.assoc]
    exact congrArg (fun g => g ≫ f) (AffineSpace.homOfVector_over _ _)
  exact AffineSpace.homOfVector_appTop_coord _ _ _

variable (s : Γ(L.total,⊤))
def fibrePolynomial [IsAffine Y] (i : L.I) (f : Y ⟶ X) (h : ∀ y, f y ∈ L.V i) :
    Polynomial Γ(Y,⊤) :=
  expand Y ((onPlane L i f h).appTop s)

theorem eval_fibrePolynomial [IsAffine Y] (i : L.I) (f : Y ⟶ X) (h : ∀ y, f y ∈ L.V i)
    (t : Γ(Y,⊤)) :
    (L.atVector i f h t).appTop s = (fibrePolynomial L s i f h).eval t := by
  let a := AffineSpace.homOfVector (𝟙 Y) (fun _ : PUnit.{u+1} => t)
  have ha : a ≫ forget Y = 𝟙 Y := AffineSpace.homOfVector_over _ _
  have ht : a.appTop (variableT Y) = t := AffineSpace.homOfVector_appTop_coord _ _ _
  have hg : a ≫ onPlane L i f h = L.atVector i f h t :=
    (liftVector L i f h (𝟙 Y) t).trans (L.atVector_congr (Category.id_comp f) rfl)
  rw [← hg]
  change a.appTop ((onPlane L i f h).appTop s) = _
  have he := pull_polyEval _ _ ha (fibrePolynomial L s i f h)
  unfold fibrePolynomial at he ⊢
  rw [eval_expand,ht] at he
  exact he

theorem fibrePolynomial_change [IsAffine Y] [IsAffine Z]
    (i j : L.I) (f : Y ⟶ X) (h : ∀ y, f y ∈ L.V j)
    (a : Z ⟶ Y) (hi : ∀ z, (a ≫ f) z ∈ L.V i) (n : ℕ) :
    (fibrePolynomial L s i (a ≫ f) hi).coeff n =
      factor L i j (a ≫ f) hi (fun z => h (a z)) ^ n *
        a.appTop ((fibrePolynomial L s j f h).coeff n) := by
  let r := factor L i j (a ≫ f) hi (fun z => h (a z))
  let t := (forget Z).appTop r * variableT Z
  let b := AffineSpace.homOfVector (forget Z ≫ a) (fun _ : PUnit.{u+1} => t)
  have hb : b ≫ forget Y = forget Z ≫ a := AffineSpace.homOfVector_over _ _
  have hr : b.appTop (variableT Y) = (forget Z).appTop r * variableT Z :=
    AffineSpace.homOfVector_appTop_coord _ _ _
  have he : onPlane L i (a ≫ f) hi = b ≫ onPlane L j f h := by
    refine Eq.trans ?_ (liftVector L j f h (forget Z ≫ a) t).symm
    refine (L.atVector_change i j _ (fun z => hi (forget Z z))
      (fun z => h (a (forget Z z))) _).trans ?_
    apply L.atVector_congr (Category.assoc (forget Z) a f).symm
    unfold t r factor
    erw [evalOn_comp,mul_comm]
  unfold fibrePolynomial
  rw [he]
  exact expansion_change a b hb r hr _ n

theorem fibrePolynomial_natural [IsAffine Y] [IsAffine Z] (i : L.I)
    (f : Y ⟶ X) (h : ∀ y, f y ∈ L.V i) (a : Z ⟶ Y) (n : ℕ) :
    a.appTop ((fibrePolynomial L s i f h).coeff n) =
      (fibrePolynomial L s i (a ≫ f) (fun z => h (a z))).coeff n := by
  have he := fibrePolynomial_change L s i i f h a (fun z => h (a z)) n
  erw [factor_self L i (a ≫ f) (fun z => h (a z)),one_pow,one_mul] at he
  exact he.symm

end Cone
end BCHM.BPF.Line
end
