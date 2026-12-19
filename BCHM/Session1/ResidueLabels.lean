module

public import BCHM.Session1.ResidueDerived
public import BCHM.Session1.ResidueSection
public import BCHM.Session1.ResidueGerm
public import Mathlib.CategoryTheory.Sites.Abelian

/-! Labels at generic points of the strata control the section modulo
multiples and sections coming from the injective term, locally at every
point of the base. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
universe u v w
namespace BCHM.Session1.Lattice

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [HasColimitsOfSize.{v,v} AddCommGrpCat.{w}]
    [PreservesFilteredColimitsOfSize.{v,v} (forget AddCommGrpCat.{w})]
    [HasSheafify J AddCommGrpCat.{w}]
    {B : Type*} [Category* B] [Abelian B] [EnoughInjectives B]
    (Q : B ⥤ Sheaf J AddCommGrpCat.{w}) [Q.Additive] [PreservesFiniteLimits Q]
    {S : ShortComplex B} [Injective S.X₂]
    (ℓ : ℕ) (A : ℕ → B) (j : ∀ n, A n ⟶ S.X₁)
    (w₀ : ∀ n, j n ≫ (ℓ^n • 𝟙 S.X₁) = 0)
    {X : Type*} (P : X → GrothendieckTopology.Point.{v} J)
    [∀ x, (GrothendieckTopology.Point.sheafFiber (A := AddCommGrpCat.{w}) (P x)).Additive]
    [∀ x, PreservesFiniteLimits (GrothendieckTopology.Point.sheafFiber (A := AddCommGrpCat.{w}) (P x))]
    [∀ x, PreservesFiniteColimits (GrothendieckTopology.Point.sheafFiber (A := AddCommGrpCat.{w}) (P x))]

theorem labels (hs : S.ShortExact)
    (h : ∀ n, (ShortComplex.mk (j n) _ (w₀ n)).ShortExact)
    {T : C} (hT : IsTerminal T) {Z : Set X}
    (hz : ∀ x, ∃ y ∈ Z, ∃ e : P y ⟶ P x, ∀ q, q ≤ 2 →
      Function.Bijective (e.sheafFiber.app ((Q.rightDerived q).obj (A 1)))) :
    ∃ c : ∀ n, (Q.obj S.X₃).obj.obj (op T) →
          ∀ y : Z, ((P y.val).sheafFiber.obj ((Q.rightDerived 2).obj (A n)) : AddCommGrpCat.{w}),
      ∀ n, 0 < n → ∀ a b, c n a = c n b → ∀ x,
      ∃ (Y : C) (_ : (P x).fiber.obj Y) (v : (Q.obj S.X₂).obj.obj (op Y))
          (t : (Q.obj S.X₃).obj.obj (op Y)),
        (Q.map S.g).hom.app (op Y) v + ℓ^n • t = (Q.obj S.X₃).obj.map (hT.from Y).op (a-b) := by
  let F := fun x => GrothendieckTopology.Point.sheafFiber (A := AddCommGrpCat.{w}) (P x)
  let u (x : X) := ((P x).uniqueFiberObj T hT).default
  obtain ⟨d,hd⟩ := lift_relation.{w} Q hs
  let s (x : X) := (((P x).toPresheafFiber T (u x) (Q.obj S.X₃).obj) ≫ (F x).map d).hom
  choose δ hδ using relative_boundary.{w} Q S.X₁ ℓ A j w₀ h
  obtain ⟨g⟩ := derived_sequence Q S.X₁ ℓ A j w₀ h
  refine ⟨Sequence.label (A := fun n q => (Q.rightDerived q).obj (A n)) F s δ Z,fun n hn a b he x => ?_⟩
  have hz' : ∀ x, ∃ y ∈ Z, ∃ e : F x ⟶ F y,
      (∀ q, q ≤ 2 → Function.Bijective (e.app ((Q.rightDerived q).obj (A 1)))) ∧
      ∀ i, e.app ((Q.rightDerived 1).obj S.X₁) (s x i) = s y i := by
    intro x
    obtain ⟨y,hy,e,he'⟩ := hz x
    refine ⟨y,hy,e.sheafFiber,he',fun i => ?_⟩
    have hw := germ_compare (P x) hT e (u x) (u y) (E := (Q.obj S.X₃).obj) i
    have ht := congr($(e.sheafFiber.naturality d)
      ((P x).toPresheafFiber T (u x) (Q.obj S.X₃).obj i))
    simp only [ConcreteCategory.comp_apply] at ht
    exact ht.trans (congrArg ((F y).map d) hw)
  obtain ⟨r,hr⟩ := g.divisibility F s δ ℓ (fun n x => hδ n (F x)) hz' n hn a b he x
  obtain ⟨v,t,hv⟩ := hd (F x) _ _ r hr
  exact representative_relation (P x) hT (Q.map S.g).hom _ _ (u x) v t hv

end BCHM.Session1.Lattice
end
