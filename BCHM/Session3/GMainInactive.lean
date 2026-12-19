module
public import BCHM.Session3.GMainShrinking
import BCHM.Resolution
import BCHM.Session3.ZeroSlopes
import BCHM.Session3.GStepsUpper
import BCHM.Session4.RealLength
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Neighbourhoods on which a discarded contraction no longer has a
vertical curve. The image is computed on the fixed projective base,
even if the current model is only projective on an open of that base. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Graphs.Discard
variable {k : Type u} [Field k] {W U X Y V : Variety k}
    {f : W.S ⟶ U.S} {z : U.S} {p n : ℕ}

theorem away_base (x : Model f z p n) (hp : ProjectiveOver f)
    (B : Set x.S.B.S) (hb : IsClosed B) (hm : ∀ b ∈ B, f (x.S.j b) ≠ z) :
    ∃ O : U.S.Opens, z ∈ O ∧ ∀ b ∈ B, f (x.S.j b) ∉ O := by
  have := x.S.openImage
  obtain ⟨Z,hZ,he⟩ := x.S.j.isOpenEmbedding.isInducing.isClosed_iff.mp hb
  have : IsProper f := isProper_of_isProjectiveMorphism _ hp.1
  refine ⟨⟨(f '' Z)ᶜ,(f.isClosedMap Z hZ).isOpen_compl⟩,?_,fun b h m => ?_⟩
  · rintro ⟨w,hw,hwz⟩
    obtain ⟨b,rfl⟩ := x.keeps hwz
    exact hm b (he.le hw) hwz
  · exact m ⟨x.S.j b,he.ge h,rfl⟩

theorem away_closed (x : Model f z p n) (hp : ProjectiveOver f)
    (B : Set x.S.stage.X.S) (hb : IsClosed B)
    (hm : ∀ b ∈ B, f (x.S.j (x.S.stage.π b)) ≠ z) :
    ∃ O : U.S.Opens, z ∈ O ∧ ∀ b ∈ B, f (x.S.j (x.S.stage.π b)) ∉ O := by
  have : IsProper x.S.stage.π := isProper_of_isProjectiveMorphism _ x.S.stage.proj.1
  obtain ⟨O,ho,h⟩ := away_base x hp _ (x.S.stage.π.isClosedMap B hb)
    (by rintro _ ⟨b,hb,rfl⟩;exact hm b hb)
  exact ⟨O,ho,fun b hb => h _ ⟨b,hb,rfl⟩⟩

theorem closed_change (g : X.S ⟶ Y.S) : IsClosed {x | ¬IsoAt g (g x)} := by
  have ho : IsOpen {y | IsoAt g y} := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro y ⟨V,hV,hg⟩
    exact ⟨V,fun a h => ⟨V,h,hg⟩,V.isOpen,hV⟩
  exact (ho.preimage g.continuous).isClosed_compl

theorem changes_on_curve (g : X.S ⟶ Y.S) (C : Curve X) (hv : C.Vertical g)
    (x : C.T.S) : ¬IsoAt g (g (C.f x)) := by
  rintro ⟨V,hx,hg⟩
  have hV (a : C.T.S) : C.f a ∈ g ⁻¹ᵁ V := by
    change g (C.f a) ∈ V
    rwa [hv a x]
  let m (a : C.T.S) : (g ⁻¹ᵁ V).toScheme := ⟨C.f a,hV a⟩
  obtain ⟨a,b,hab⟩ := C.nonconstant
  have he : (g ∣_ V) (m a) = (g ∣_ V) (m b) := by
    apply Subtype.ext
    exact (morphismRestrict_base_coe g V (m a)).trans ((hv a b).trans
      (morphismRestrict_base_coe g V (m b)).symm)
  exact hab (congrArg Subtype.val ((g ∣_ V).homeomorph.injective he))

def Active (x : Model f z p n) {Y : Variety k} (g : x.S.stage.X.S ⟶ Y.S) : Prop :=
  ∃ a, f (x.S.j (x.S.stage.π a)) = z ∧ ¬IsoAt g (g a)

/-- Closure under shrinking above a neighbourhood of the point. -/
def CanShrink (P : Model f z p n → Prop) : Prop :=
  ∀ x, P x → ∀ O : U.S.Opens, z ∈ O →
    ∃ y, P y ∧ Inc x y ∧ Set.range y.S.j ⊆ f ⁻¹' (O : Set U.S)

/-- Even when several negative rays have the same scaling parameter,
the wall returned by the completion theorem can be used. If it is
inactive, we bound a generator over its own target. -/
theorem remove_inactive [IsAlgClosed k] (hp : ProjectiveOver f)
    (P : Model f z p n → Prop) (hP : CanShrink P)
    (x : Model f z p n) (hx : P x)
    (g : Modification x.S.stage.X Y) (q : Y.S ⟶ x.S.B.S)
    (hq : ProjectiveOver q) (he : g.f ≫ q = x.S.stage.π)
    (hy : IsNormal Y.S) (hr : RankOne g.f)
    (hneg : Ample g.f (-x.S.stage.D))
    (hf : ∃ D : Prime x.S.stage.X, x.S.stage.B D = 1 ∧ Ample g.f (-D.divisor))
    (hi : ¬Active x g.f) :
    ∃ y, P y ∧ Inc x y ∧ Removed x.S y.S := by
  obtain ⟨O,ho,h⟩ := away_closed x hp _ (closed_change g.f) (fun a ha he => hi ⟨a,he,ha⟩)
  obtain ⟨y,hy',hxy,hO⟩ := hP x hx O ho
  have hx' := x.S.stage.pair.1.2.1.1
  have hc := realCartierOfFactorial x.S.stage.fac
  obtain ⟨C,hC,hn,-⟩ := Session3.Zero.negative_test g hx' x.S.stage.fac hr
  obtain ⟨α,hα,hD⟩ :=
    negative_extremal g.projective hx' (hc x.S.stage.D) C hC (hn _ hneg)
  obtain ⟨D,hd,ha⟩ := hf
  have hpos := Session1.ample_positive _ g.projective hx' ha α hα.1 hα.2.1
  rw [← neg_one_smul ℝ D.divisor,Session4.coneSmul hx' (hc _) _ hα.1,neg_one_mul] at hpos
  refine ⟨y,hy',hxy,Y,g,q,α,hq,he,hy,hα,⟨D,hd,neg_pos.mp hpos⟩,hD,fun C hv h' => ?_⟩
  let a := genericPoint C.T.S
  exact h (C.f a) (changes_on_curve g.f C hv a) (hO (h' a))

end BCHM.Graphs.Discard
end
