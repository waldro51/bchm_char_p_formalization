module

public import BCHM.Session1.ResidueNeighbourhood
public import BCHM.Session1.ResiduePresentation
public import BCHM.Session1.ResidueRepresentatives
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Sheafification.SmallEtaleAbelian

/-! Simultaneous Kummer tests on the base, allowing either the small
étale site or an equivalent site with a bound on the size of objects. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open Stacks.EtaleCohomology
attribute [local instance high] AlgebraicGeometry.Scheme.hasSheafify_smallEtaleTopology
universe u
namespace BCHM.Session1.Lattice

abbrev AbEt (X : Scheme.{u}) := Sheaf X.smallEtaleTopology AddCommGrpCat.{u+1}

def finalEt (X : Scheme.{u}) : IsTerminal (Scheme.Etale.mk (𝟙 X)) :=
  have : MorphismProperty.ContainsIdentities (@Etale.{u}) := ⟨fun Y => inferInstanceAs (Etale (𝟙 Y))⟩
  MorphismProperty.Over.mkIdTerminal _ _

variable {k : Type u} [Field k] [IsAlgClosed k] {X U : Variety k}
    {π : X.S ⟶ U.S} (hπ : ProjectiveOver π)
    {D : Type (u+1)} [Category.{u} D] (J : GrothendieckTopology D)
    [HasSheafify J AddCommGrpCat.{u+1}] (ρ : D ⥤ U.S.Etale)
    [(ρ ⋙ smallEtaleBaseChange π).IsContinuous J X.S.smallEtaleTopology]
    [EnoughInjectives (AbEt X.S)]
    [HasExt.{u+2} (AbEt X.S)]
    {I : Type*} (P : I → GrothendieckTopology.Point.{u} J)
    (G : AbEt X.S) (ℓ : ℕ) (A : ℕ → AbEt X.S) (j : ∀ n, A n ⟶ G)
    (w₀ : ∀ n, j n ≫ (ℓ^n • 𝟙 G) = 0)

abbrev imageFunctor {X U : Scheme.{u}} (f : X ⟶ U)
    {D : Type (u+1)} [Category.{u} D] (J : GrothendieckTopology D) (ρ : D ⥤ U.Etale)
    [(ρ ⋙ smallEtaleBaseChange f).IsContinuous J X.smallEtaleTopology] :=
  (ρ ⋙ smallEtaleBaseChange f).sheafPushforwardContinuous AddCommGrpCat.{u+1} J X.smallEtaleTopology

abbrev atPoint (P : GrothendieckTopology.Point.{u} J) :=
  P.sheafFiber (A := AddCommGrpCat.{u+1})

variable [(imageFunctor π J ρ).Additive] [PreservesFiniteLimits (imageFunctor π J ρ)]

include hπ in
theorem local_equations {T : D} (hT : IsTerminal T)
    (h : ∀ n, (ShortComplex.mk (j n) _ (w₀ n)).ShortExact)
    (hc : ∀ y : U.S, IsClosed ({y} : Set U.S) →
      ∃ x, ∀ V : D, (P x).fiber.obj V → y ∈ Set.range (ρ.obj V).hom)
    {Z : Set I}
    (hz : ∀ x, ∃ y ∈ Z, ∃ e : P y ⟶ P x, ∀ q, q ≤ 2 →
      Function.Bijective (e.sheafFiber.app (((imageFunctor π J ρ).rightDerived q).obj (A 1)))) :
    ∃ c : ∀ n, Sheaf.H.{u+2} G 1 → ∀ y : Z, (atPoint J (P y.val)).obj
        (((imageFunctor π J ρ).rightDerived 2).obj (A n)),
    ∀ n, 0 < n → ∀ a b, c n a = c n b → ∀ C : Curve X, C.Vertical π →
      ∃ (W : X.S.Etale) (_ : Scheme.Etale.mk (𝟙 C.T.S) ⟶ (smallEtaleBaseChange C.f).obj W)
        (z : (presentation G).X₃.obj.obj (op (Scheme.Etale.mk (𝟙 X.S))))
        (v : (presentation G).X₂.obj.obj (op W)) (t : (presentation G).X₃.obj.obj (op W)),
        connect (finalEt X.S) (presentation_exact G) z = a - b ∧
        (presentation G).g.hom.app (op W) v + ℓ^n • t =
          (presentation G).X₃.obj.map ((finalEt X.S).from W).op z := by
  have : PreservesFilteredColimitsOfSize.{u,u} (forget AddCommGrpCat.{u+1}) :=
    preservesFilteredColimitsOfSize_of_univLE.{u+1,u+1,u,u} _
  have : AB5OfSize.{u,u} AddCommGrpCat.{u+1} := AB5OfSize_of_univLE.{u,u,u+1,u+1} _
  have hlim : ∀ x, PreservesFiniteLimits (atPoint J (P x)) := fun x => by
    unfold atPoint
    infer_instance
  have hcolim : ∀ x, PreservesFiniteColimits (atPoint J (P x)) := fun x => by
    unfold atPoint
    infer_instance
  have hadd : ∀ x, (atPoint J (P x)).Additive :=
    fun x => CategoryTheory.Functor.additive_of_preserves_binary_products _
  obtain ⟨c,ht⟩ := class_labels (ρ ⋙ smallEtaleBaseChange π) hT (finalEt X.S)
    G ℓ A j w₀ P h hz
  refine ⟨c,fun n hn a b he C hv => ?_⟩
  obtain ⟨y,hy,hy'⟩ := vertical_point hπ hv
  obtain ⟨x,hx⟩ := hc y hy
  obtain ⟨V,y',z,v,t,hz',hvt⟩ := ht n hn a b he x
  obtain ⟨r⟩ := lift_neighbourhood hπ hy hy' (V := ρ.obj V) (hx V y')
  exact ⟨_,r,z,v,t,hz',hvt⟩

end BCHM.Session1.Lattice
end