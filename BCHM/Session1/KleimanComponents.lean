module

public import BCHM.Session1.KleimanFinite
public import BCHM.Session1.KleimanNormalization
public import StacksFrontier.AlgebraicGeometry.AmpleDegreeCriterion.ComponentCriterion
import StacksFrontier.AlgebraicGeometry.AmpleFiniteSurjective.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Descent from the normalized components. The finite test can be
applied to an arbitrary projective closed fibre, including one with
several components and embedded points. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open Stacks.Ample
open scoped Classical
universe u
set_option maxHeartbeats 650000
namespace BCHM.Session1.Kleiman
open Foundations.Rational
variable {k : Type u} [Field k] {X : Variety k} {Y : Scheme.{u}}

theorem comp_ample {Z W : Scheme.{u}} (a : Z ⟶ W) (g : W ⟶ Y)
    (L : Y.Modules) [IsInvertibleModule Y L]
    [IsInvertibleModule Z ((Scheme.Modules.pullback (a ≫ g)).obj L)]
    [IsInvertibleModule Z ((Scheme.Modules.pullback a).obj ((Scheme.Modules.pullback g).obj L))] :
    Stacks.Ample.IsAmple Z ((Scheme.Modules.pullback (a ≫ g)).obj L) ↔
      Stacks.Ample.IsAmple Z ((Scheme.Modules.pullback a).obj ((Scheme.Modules.pullback g).obj L)) := by
  let e : (Scheme.Modules.pullback a).obj ((Scheme.Modules.pullback g).obj L) ≅
      (Scheme.Modules.pullback (a ≫ g)).obj L := (Scheme.Modules.pullbackComp a g).app L
  exact ⟨transport (Z := Z) e.symm,transport (Z := Z) e⟩

theorem component_ample (p : Y ⟶ Spec (.of k)) (hp : IsHProjective p)
    (L : Y.Modules) [IsInvertibleModule Y L]
    (h : ∀ (V : Variety k) (a : V.S ⟶ Y) [AlgebraicGeometry.IsFinite a],
      IsNormal V.S → IsHProjective V.toSpec → a ≫ p = V.toSpec →
      @Stacks.Ample.IsAmple V.S ((Scheme.Modules.pullback a).obj L)
        (Stacks.InvertiblePullback.isInvertibleModule_pullback a L)) :
    Stacks.Ample.IsAmple Y L := by
  have := isProper_of_isProjectiveMorphism p hp
  have : AlgebraicGeometry.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.property L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mp inferInstance
  obtain ⟨ι,hι,Z,i,hi,hcov,hZ⟩ := projective_components p hp
  refine Stacks.PowerFamilyBridge.isAmple_of_modulesIsAmple Y L
    (isAmple_of_forall_isAmple_pullback_of_iUnion_range_eq_univ k p i L hcov (fun j => ?_))
  obtain ⟨V,ν,hn,hp',hf,hs,hk⟩ := hZ j
  let M := (Scheme.Modules.pullback (i j)).obj L
  have : IsInvertibleModule (Z j) M :=
    Stacks.InvertiblePullback.isInvertibleModule_pullback (i j) L
  have : IsInvertibleModule V.S ((Scheme.Modules.pullback ν).obj M) :=
    Stacks.InvertiblePullback.isInvertibleModule_pullback ν M
  have : IsInvertibleModule V.S ((Scheme.Modules.pullback (ν ≫ i j)).obj L) :=
    Stacks.InvertiblePullback.isInvertibleModule_pullback (ν ≫ i j) L
  have : AlgebraicGeometry.SheafOfModules.IsInvertible (Z j).presheaf
      (Z j).ringCatSheaf.property M :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mp inferInstance
  refine Stacks.PowerFamilyBridge.modulesIsAmple_of_isAmple _ M
    (Stacks.AmpleFiniteSurjective.isAmple_of_isAmple_modulePullback ν M k (i j ≫ p) ?_)
  have h' := h V (ν ≫ i j) hn hp' (by rw [Category.assoc]; exact hk)
  exact (comp_ample ν (i j) L).mp h'



theorem on_projective (hx : IsNormal X.S) (p : Y ⟶ Spec (.of k)) (hp : IsHProjective p)
    (g : Y ⟶ X.S) [AlgebraicGeometry.IsFinite g] (hk : g ≫ X.toSpec = p)
    (D H : integral X) [IsInvertibleModule X.S (sheaf hx D.val)]
    [IsInvertibleModule X.S (sheaf hx H.val)]
    (hh : @Stacks.Ample.IsAmple Y ((Scheme.Modules.pullback g).obj (sheaf hx H.val))
      (Stacks.InvertiblePullback.isInvertibleModule_pullback g _))
    {d : ℕ} (hd : 0 < d)
    (h : ∀ C : Curve X, AlgebraicGeometry.IsFinite C.f → (∀ x, ∃ y, C.f x = g y) → weight C H.val ≤ d * weight C D.val)
    (ih : ∀ V : Variety k, IsNormal V.S → IsHProjective V.toSpec →
      topologicalKrullDim V.S ≤ topologicalKrullDim Y →
      ∀ F : Divisor V, Cartier F → Uniform F → AmpleCartier (toBase V) F) :
    @Stacks.Ample.IsAmple Y ((Scheme.Modules.pullback g).obj (sheaf hx D.val))
      (Stacks.InvertiblePullback.isInvertibleModule_pullback g _) := by
  let P := Scheme.Modules.pullback g
  have : IsInvertibleModule Y (P.obj (sheaf hx D.val)) :=
    Stacks.InvertiblePullback.isInvertibleModule_pullback g _
  have : IsInvertibleModule Y (P.obj (sheaf hx H.val)) :=
    Stacks.InvertiblePullback.isInvertibleModule_pullback g _
  refine component_ample p hp (P.obj (sheaf hx D.val)) fun V a ha hn hv he => ?_
  have hk' : (a ≫ g) ≫ X.toSpec = V.toSpec := by rw [Category.assoc,hk,he]
  have hi (M : X.S.Modules) [IsInvertibleModule X.S M] :
      IsInvertibleModule V.S ((Scheme.Modules.pullback (a ≫ g)).obj M) :=
    Stacks.InvertiblePullback.isInvertibleModule_pullback (a ≫ g) M
  have hj (M : Y.Modules) [IsInvertibleModule Y M] :
      IsInvertibleModule V.S ((Scheme.Modules.pullback a).obj M) :=
    Stacks.InvertiblePullback.isInvertibleModule_pullback a M
  have h₁ := hi (sheaf hx H.val)
  have h₂ := hi (sheaf hx D.val)
  have h₃ := hj (P.obj (sheaf hx H.val))
  have h₄ := hj (P.obj (sheaf hx D.val))
  have hh' := Stacks.AmpleQuasiAffinePullback.isAmple_modulePullback_of_isAffineHom a
    (P.obj (sheaf hx H.val)) hh
  refine (comp_ample a g (sheaf hx D.val)).mp
    (finite_test hx hn (a ≫ g) hv hk' D H
      ((comp_ample a g (sheaf hx H.val)).mpr hh') hd
      (fun C hf hc => h C hf fun x => ?_) (ih V hn hv (topologicalKrullDim_le_of_isIntegralHom a)))
  obtain ⟨z,hz⟩ := hc x
  exact ⟨a z,hz⟩

end BCHM.Session1.Kleiman
end
