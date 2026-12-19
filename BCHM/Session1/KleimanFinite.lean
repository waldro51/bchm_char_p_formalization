module

public import BCHM.Session1.KleimanAdvance
public import StacksFrontier.AlgebraicGeometry.PowerFamilyBridge.Ample
public import StacksFrontier.AlgebraicGeometry.AmpleQuasiAffinePullback.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Integral.GenericFibrePoint

/-! Testing a numerical inequality on a finite morphism from a
normal projective variety. The same parametrized curve is used
on both sides, so no division by a covering degree is involved. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open Stacks.Ample Stacks.Picard
open scoped Classical
universe u
namespace BCHM.Session1.Kleiman
open Foundations.Rational

variable {k : Type u} [Field k] {X Y : Variety k}
    (hx : IsNormal X.S) (hy : IsNormal Y.S) (g : Y.S ⟶ X.S)

include hx hy in

theorem pull_degree (D : integral X) (E : integral Y)
    (he : schemePullbackClass g (pic hx D) = pic hy E) (C : Curve Y)
    (hk : g ≫ X.toSpec = Y.toSpec) (hn : ∃ x y, g (C.f x) ≠ g (C.f y)) :
    weight C E.val = weight (⟨C.T,C.normal,C.dim,C.proper,C.f ≫ g,
      by rw [Category.assoc,hk,C.overK],hn⟩ : Curve X) D.val := by
  rw [weight_eq hy C E.property,weight_eq hx _ D.property]
  change (deg C (schemePullbackClass C.f (pic hy E)) : ℝ) =
    (deg C (schemePullbackClass (C.f ≫ g) (pic hx D)) : ℝ)
  rw [← schemePullbackClass_comp,he]

theorem mapped_curve [AlgebraicGeometry.IsFinite g] (C : Curve Y) :
    ∃ x y, g (C.f x) ≠ g (C.f y) := by
  by_contra! he
  have h (x : C.T.S) : C.f (genericPoint C.T.S) = C.f x :=
    eq_of_specializes_of_base_eq_of_isIntegralHom g
      ((genericPoint_specializes x).map C.f.continuous) (he _ _)
  obtain ⟨x,y,hxy⟩ := C.nonconstant
  exact hxy ((h x).symm.trans (h y))

include hy in
theorem finite_test [AlgebraicGeometry.IsFinite g] (hp : IsHProjective Y.toSpec)
    (hk : g ≫ X.toSpec = Y.toSpec) (D H : integral X)
    [IsInvertibleModule X.S (sheaf hx D.val)] [IsInvertibleModule X.S (sheaf hx H.val)]
    (hh : @Stacks.Ample.IsAmple Y.S ((Scheme.Modules.pullback g).obj (sheaf hx H.val))
      (Stacks.InvertiblePullback.isInvertibleModule_pullback g _))
    {d : ℕ} (hd : 0 < d)
    (h : ∀ C : Curve X, AlgebraicGeometry.IsFinite C.f → (∀ x, ∃ y, C.f x = g y) → weight C H.val ≤ d * weight C D.val)
    (ih : ∀ F : Divisor Y, Cartier F → Uniform F → AmpleCartier (toBase Y) F) :
    @Stacks.Ample.IsAmple Y.S ((Scheme.Modules.pullback g).obj (sheaf hx D.val))
      (Stacks.InvertiblePullback.isInvertibleModule_pullback g _) := by
  obtain ⟨E,he,⟨e⟩⟩ := pulled hx hy g D
  obtain ⟨K,hk',⟨i⟩⟩ := pulled hx hy g H
  have : IsInvertibleModule Y.S ((Scheme.Modules.pullback g).obj (sheaf hx H.val)) :=
    Stacks.InvertiblePullback.isInvertibleModule_pullback g _
  have : IsInvertibleModule Y.S ((Scheme.Modules.pullback g).obj (sheaf hx D.val)) :=
    Stacks.InvertiblePullback.isInvertibleModule_pullback g _
  have : IsInvertibleModule Y.S (sheaf hy E.val) := invertible hy _ E.property
  have : IsInvertibleModule Y.S (sheaf hy K.val) := invertible hy _ K.property
  refine transport e.symm ((absolute_ample hy hp E.property).mpr (ih E.val E.property
    ⟨K.val,d,(absolute_ample hy hp K.property).mp (transport i hh),hd,fun C hf => ?_⟩))
  have hn := mapped_curve g C
  rw [pull_degree hx hy g H K hk' C hk hn,pull_degree hx hy g D E he C hk hn]
  exact h _ (inferInstanceAs (AlgebraicGeometry.IsFinite (C.f ≫ g))) (fun x => ⟨C.f x,rfl⟩)

end BCHM.Session1.Kleiman
end
