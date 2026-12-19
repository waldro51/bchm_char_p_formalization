module
public import BCHM.Session2.PencilLocal
public import BCHM.Session2.PencilExtend
import BCHM.Session1.Restriction
import BCHM.Session2.Lattice
import BCHM.Session2.LocalOrders
import BCHM.Divisors
import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-! Evaluate base functions at the generic point of the exceptional
prime. The degree zero case of the chart estimate extends this map
across the two bundle charts. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.PencilExpansion.Frame
open PencilExtension
variable {k : Type u} [Field k] {X W : Variety k} {D : TwoFloors X W}
  {C : Crossing D} {G : Cut C} {J : PencilWeights C} {B : Pencil J}
  (T : Frame B G)

def point : B.V.S := (T.ν.ι ≫ B.f.f) (genericPoint T.U.S)

theorem point_eq : T.point = B.f.f B.E.val := by
  rw [point,Scheme.Hom.comp_apply,T.ν.generic]

def eval : B.V.S.presheaf.stalk T.point →+* T.R.T.F :=
  T.field.toRingHom.comp ((T.ν.ι ≫ B.f.f).stalkMap (genericPoint T.U.S)).hom

theorem unitOfStalk {Y Z : Variety k} (f : Y.S ⟶ Z.S) (y : Y.S)
    (a : Z.S.presheaf.stalk (f y)) (h : IsUnit (f.stalkMap y a)) : IsUnit a :=
  (isUnit_map_iff (f.stalkMap y).hom a).mp h

instance : IsLocalHom T.eval := by
  refine ⟨fun a ha => unitOfStalk (T.ν.ι ≫ B.f.f) (genericPoint T.U.S) a ?_⟩
  exact (isUnit_map_iff T.field _).mp ha

theorem evaluate (a : B.V.S.presheaf.stalk T.point) :
    RestrictsFunction T.ν.ι (B.f.pull (algebraMap _ B.V.S.functionField a))
      (T.field.symm (T.eval a)) := by
  refine ⟨B.f.f.stalkMap _ a,B.f.pull_stalk _ _,?_⟩
  unfold eval
  rw [Scheme.Hom.stalkMap_comp]
  exact (T.field.symm_apply_apply _).symm

theorem regular (hb : B.Properties) (hw : Bound G J) (σ : Bool)
    (hp : T.point ∈ region B σ) (a : Γ(B.V.S,region B σ)) (y : T.R.T.S)
    (hy : Reg y (signed σ T.coordinate)) :
    Reg y (T.eval (B.V.S.presheaf.germ _ _ hp a)) := by
  let V := region B σ
  have : Nonempty V := ⟨⟨_,hp⟩⟩
  have h := T.evaluate (B.V.S.presheaf.germ _ _ hp a)
  rw [B.V.S.algebraMap_germ_eq_germToFunctionField hp] at h
  apply regOfLocal T.R.normal
  have ht := chartFrame (m := 0) (T := T) (x := y) hb hw σ hy (f := B.f.pull
    (B.V.S.germToFunctionField V a)) (fun P hP => ?_) h
  · simpa only [zero_smul,RingEquiv.apply_symm_apply] using ht
  have hr : Reg P.val (B.f.pull (B.V.S.germToFunctionField V a)) := by
    have hV : B.f.f P.val ∈ V := hP
    rw [← B.V.S.algebraMap_germ_eq_germToFunctionField hV]
    exact ⟨_,B.f.pull_stalk _ _⟩
  have hh : 0 ≤ ord P (B.f.pull (B.V.S.germToFunctionField V a)) :=
    Primitive.nonnegative hr (specializes_refl _)
  simpa using (show (0:ℝ) ≤ ord P (B.f.pull (B.V.S.germToFunctionField V a)) by
    exact_mod_cast hh)

theorem morphism (hb : B.Properties) (hw : Bound G J)
    (ha : ∀ σ, IsAffineOpen (region B σ)) (hp : ∀ σ, T.point ∈ region B σ)
    (h₀ : ∀ x ∈ T.R.U₀, Reg x T.coordinate)
    (hᵢ : ∀ x ∈ T.R.Uᵢ, Reg x T.coordinate⁻¹) :
    ∃ π, extendsPoint T.point T.eval π := by
  let U (σ : Bool) := if σ then T.R.U₀ else T.R.Uᵢ
  have hη (σ : Bool) : genericPoint T.R.T.S ∈ U σ := by
    obtain ⟨x,hx⟩ : (U σ : Set T.R.T.S).Nonempty := by
      have hn (P : Prime T.R.T) : genericPoint T.R.T.S ∉ P.locus := by
        intro h
        have e := (specializes_iff_mem_closure.mpr h).antisymm (genericPoint_specializes P.val)
        have h' := P.property
        rw [e.eq,show Order.coheight (genericPoint T.R.T.S) = 0 from Order.coheight_top _] at h'
        exact zero_ne_one h'
      cases σ with
      | true => exact ⟨_,not_not.mp (T.R.axes.2 ▸ hn T.R.Zᵢ)⟩
      | false => exact ⟨_,not_not.mp (T.R.axes.1 ▸ hn T.R.Z₀)⟩
    exact (genericPoint_specializes x).mem_open (U σ).isOpen hx
  refine PencilExtension.extend T.R.normal T.point T.eval U hη T.R.cover (region B) ha hp ?_
  intro σ s y hy
  apply T.regular hb hw σ (hp σ) s y
  cases σ with
  | true => exact h₀ y hy
  | false => exact hᵢ y hy

end BCHM.Comparison.PencilExpansion.Frame
end
