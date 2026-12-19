module

public import BCHM.Session5.ProductSections
import BCHM.Session1.FrameRelations
import BCHM.Session1.BBRestriction
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! Restriction to sections of a product and composition in Cartier frames. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NR.Completion
open Session1
variable {k : Type u} [Field k] {X Y Z : Variety k}

theorem principalRestriction (f : Y.S ⟶ X.S) {D : Divisor Y} {t : Y.F} (hp : Principal D t) :
    RestrictsCartier f 0 D := by
  have h (x : X.S) : LocalEquation (0 : Divisor X) x 1 :=
    ⟨⊤,trivial,one_ne_zero,fun _ _ => by simp [ord]⟩
  exact ⟨(restrict_zero f).1,(fun _ => ⟨⊤,t,trivial,hp.1,fun P _ => hp.2 P⟩),
    1,t,h _,hp.1,fun P => ⟨1,1,h _,⟨1,by simp,map_one (f.stalkMap _).hom⟩,
      one_ne_zero,by rw [mul_one]; exact hp.2 P⟩⟩

theorem constant (f : Y.S ⟶ X.S) {D : Divisor X} (hd : Cartier D)
    (hc : ∀ x y, f x = f y) : RestrictsCartier f D 0 := by
  obtain ⟨t,ht⟩ := frames_of_cartier hd (f (genericPoint Y.S))
  have ht0 : t ≠ 0 := by obtain ⟨_,_,h,_⟩ := ht; exact h
  exact ⟨hd,(restrict_zero f).2.1,t,1,ht,one_ne_zero,fun _ =>
    ⟨t,1,by rw [hc _ (genericPoint Y.S)];exact ht,
      ⟨1,by simp [ht0],map_one (f.stalkMap _).hom⟩,one_ne_zero,by simp [ord]⟩⟩

theorem linear {f : Y.S ⟶ X.S} {D : Divisor X} {A B : Divisor Y}
    (hx : IsNormal X.S) (h : RestrictsCartier f D A) (g : RestrictsCartier f D B) :
    LinEq A B := by
  apply restrict_principal (f := f) hx
  simpa [sub_eq_add_neg] using restrict_add h (restrict_neg g)

theorem transfer {f : Y.S ⟶ X.S} {D : Divisor X} {A B : Divisor Y}
    (h : RestrictsCartier f D A) (g : LinEq B A) : RestrictsCartier f D B := by
  obtain ⟨t,ht⟩ := g
  have h' := restrict_add (principalRestriction f ht) h
  rwa [zero_add,sub_add_cancel] at h'

theorem along {f : Y.S ⟶ X.S} {g : Z.S ⟶ Y.S} {D : Divisor X} {A : Divisor Y}
    {B : Divisor Z} (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hA : RestrictsCartier f D A) (hB : RestrictsCartier g A B) :
    RestrictsCartier (g ≫ f) D B := by
  obtain ⟨G,hG⟩ := restrictCartier_exists hx (g ≫ f) hA.1
  exact transfer hG (linear hy hB (restrictCartierThrough hx hA hG))

open Scheme.IdealSheafData in
theorem overUnique [IsAlgClosed k] (P : Product X Y) {x : X.S} (hx : IsClosed ({x} : Set X.S))
    {p : Z.S ⟶ Y.S} {i j : Z.S ⟶ P.W.S} (hi : i ≫ P.snd = p) (hi' : ∀ y, P.fst (i y) = x)
    (hj : j ≫ P.snd = p) (hj' : ∀ y, P.fst (j y) = x) : i = j := by
  have := isClosed_singleton_iff_isClosedImmersion.mp hx
  let l := P.fst.fiberι x
  have : IsClosedImmersion l :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback P.fst (X.S.fromSpecResidueField x)).flip
      inferInstance
  have hq : IsIso (l ≫ P.snd) := P.fibreSnd x hx
  have hu (u : Z.S ⟶ P.W.S) (h : u ≫ P.snd = p) (h' : ∀ y, P.fst (u y) = x) :
      u = (p ≫ inv (l ≫ P.snd)) ≫ l := by
    have hs : Set.range u ⊆ Set.range l := by
      unfold l
      rw [P.fst.range_fiberι]
      rintro _ ⟨y,rfl⟩
      exact h' y
    have he : l.ker ≤ u.ker := by
      rw [← map_bot u,← Scheme.nilradical_eq_bot,← vanishingIdeal_top,map_vanishingIdeal,
        ← le_support_iff_le_vanishingIdeal,Closeds.closure_le,Closeds.coe_top,Set.image_univ]
      exact hs.trans l.range_subset_ker_support
    have he' : IsClosedImmersion.lift l u he = p ≫ inv (l ≫ P.snd) := by
      rw [← cancel_mono (l ≫ P.snd),← Category.assoc,IsClosedImmersion.lift_fac,h,
        Category.assoc,IsIso.inv_hom_id,Category.comp_id]
    rw [← he',IsClosedImmersion.lift_fac]
  exact (hu i hi hi').trans (hu j hj hj').symm

theorem firstUnique [IsAlgClosed k] (P : Product X Y) {x : X.S} (hx : IsClosed ({x} : Set X.S))
    {i j : Y.S ⟶ P.W.S} (hi : i ≫ P.snd = 𝟙 _) (hi' : ∀ y, P.fst (i y) = x)
    (hj : j ≫ P.snd = 𝟙 _) (hj' : ∀ y, P.fst (j y) = x) : i = j :=
  overUnique P hx hi hi' hj hj'

end BCHM.NR.Completion
end
