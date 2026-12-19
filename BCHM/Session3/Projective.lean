module

public import BCHM.Session3.Weil
public import BCHM.Session1.Linear
public import StacksFrontier.AlgebraicGeometry.ProjectiveFromSections.Ratio
import StacksFrontier.AlgebraicGeometry.SectionExtension.Basic
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceModuli.Basic
import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceCharts.AffineOverBase

/-! Construct an effective relatively ample Cartier divisor from projective
coordinate charts. Adapted from Session 1's Restriction, ChartDivisor and
ProjectiveAmple. The originals import Divisors, where the negativity proof
needs this construction. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.ProjectiveFromSections
open scoped Classical

universe u
namespace BCHM.Session3.ChartDivisor
variable {k : Type u} [Field k] {X U : Variety k}

theorem germ_of_order_nonneg (hx : IsNormal X.S) {V : X.S.Opens} {x : X.S} (h : x ∈ V)
    (a : X.F) (ha : ∀ P : Prime X, P.val ∈ V → 0 ≤ ord P a) :
    ∃ u : X.S.presheaf.stalk x, algebraMap (X.S.presheaf.stalk x) X.S.functionField u = a := by
  have : Nonempty V := ⟨⟨x, h⟩⟩
  obtain ⟨u, hu⟩ := exists_regular_section hx V a ha
  exact ⟨X.S.presheaf.germ V x h u, (X.S.algebraMap_germ_eq_germToFunctionField h _).trans hu⟩

theorem germ_unit_of_order_zero (hx : IsNormal X.S) {V : X.S.Opens} {x : X.S} (h : x ∈ V)
    (a : X.F) (hne : a ≠ 0) (ha : ∀ P : Prime X, P.val ∈ V → ord P a = 0) :
    ∃ u : X.S.presheaf.stalk x, IsUnit u ∧
      algebraMap (X.S.presheaf.stalk x) X.S.functionField u = a := by
  obtain ⟨u, hu⟩ := germ_of_order_nonneg hx h a (fun P hP => (ha P hP).ge)
  obtain ⟨v, hv⟩ := germ_of_order_nonneg hx h a⁻¹ (fun P hP => by
    rw [ord, Scheme.ord_inv, show Scheme.ord a P.val = 0 from ha P hP, neg_zero])
  refine ⟨u, isUnit_iff_exists_inv.mpr ⟨v, ?_⟩, hu⟩
  apply FaithfulSMul.algebraMap_injective _ X.S.functionField
  rw [map_mul, hu, hv, mul_inv_cancel₀ hne, map_one]

variable {L : X.S.Modules} [Stacks.Ample.IsInvertibleModule X.S L]
  {ι : Type*} (s : ι → Γ(L, ⊤))

abbrev Live := {i : ι // genericPoint X.S ∈ nvCover s i}

def quot (i j : Live s) : X.F :=
  X.S.presheaf.germ _ _ i.property (ratio s i.val j.val)

theorem quot_germ (i j : Live s) {x : X.S} (h : x ∈ nvCover s i.val) :
    algebraMap (X.S.presheaf.stalk x) X.S.functionField
      (X.S.presheaf.germ _ _ h (ratio s i.val j.val)) = quot s i j := by
  have : Nonempty (nvCover s i.val) := ⟨⟨x,h⟩⟩
  exact X.S.algebraMap_germ_eq_germToFunctionField h _

theorem quot_unit (i j : Live s) {x : X.S} (h : x ∈ nvCover s i.val) :
    x ∈ nvCover s j.val ↔ IsUnit (X.S.presheaf.germ _ _ h (ratio s i.val j.val)) :=
  Stacks.SectionExtension.mem_nonvanishingLocus_iff_isUnit_of_res_eq
    (s i.val) (s j.val) (U := nvCover s i.val) le_rfl (ratio_smul s i.val j.val).symm h

theorem quot_ne (i j : Live s) : quot s i j ≠ 0 :=
  ((quot_unit s i j i.property).mp j.property).ne_zero

theorem quot_mul (i j l : Live s) : quot s i j * quot s j l = quot s i l := by
  let W := nvCover s i.val ⊓ nvCover s j.val
  have h : genericPoint X.S ∈ W := ⟨i.property, j.property⟩
  have eq := congrArg (X.S.presheaf.germ W _ h)
    (ratio_cocycle s (i := i.val) (j := j.val) (W := W) inf_le_left inf_le_right l.val)
  rw [map_mul] at eq
  unfold resO at eq
  simp only [TopCat.Presheaf.germ_res_apply] at eq
  exact eq.symm

theorem quot_ord (i j : Live s) (P : Prime X) (h : P.val ∈ nvCover s i.val) :
    0 ≤ ord P (quot s i j) := by
  have hn := quot_ne s i j
  rw [← quot_germ s i j h] at hn ⊢
  exact Scheme.ord_algebraMap_nonneg (fun he => hn (by rw [he, map_zero]))

theorem quot_ord_zero (i j : Live s) (P : Prime X) (h : P.val ∈ nvCover s i.val)
    (hj : P.val ∈ nvCover s j.val) : ord P (quot s i j) = 0 := by
  rw [← quot_germ s i j h]
  exact Scheme.ord_algebraMap_eq_zero_of_isUnit ((quot_unit s i j h).mp hj)

theorem live_cover (hc : ∀ x : X.S, ∃ i, x ∈ nvCover s i) (x : X.S) :
    ∃ i : Live s, x ∈ nvCover s i.val := by
  obtain ⟨i, hi⟩ := hc x
  exact ⟨⟨i, ((genericPoint_spec X.S).mem_open_set_iff (nvCover s i).isOpen).mpr ⟨x, trivial, hi⟩⟩, hi⟩

theorem exists_divisor [Finite ι] (hc : ∀ x : X.S, ∃ i, x ∈ nvCover s i) (b : Live s) :
    ∃ D : Divisor X, ∀ i : Live s, ∀ P : Prime X, P.val ∈ nvCover s i.val →
      D P = (ord P (quot s i b) : ℝ) := by
  choose a ha using fun P : Prime X => live_cover s hc P.val
  let v : Prime X → ℝ := fun P => ord P (quot s (a P) b)
  have hv : (Function.support v).Finite := by
    refine (Set.finite_iUnion fun i : Live s => finiteOrderSupport (quot s i b)).subset ?_
    intro P hp
    exact Set.mem_iUnion.mpr ⟨a P, fun he => hp (by simp [v, he])⟩
  refine ⟨Finsupp.ofSupportFinite v hv, fun i P hp => ?_⟩
  change (ord P (quot s (a P) b) : ℝ) = _
  rw [← quot_mul s (a P) i b, ord, Scheme.ord_mul (quot_ne s _ _) (quot_ne s _ _),
    show Scheme.ord (quot s (a P) i) P.val = 0 from quot_ord_zero s _ _ P (ha P) hp,
    zero_add]
  rfl

/-- Over the chart of i the section indexed by j is represented by the ratio
sⱼ / sᵢ. Its order there computes the zero divisor in the chosen generic frame. -/
theorem order_identity (b i j : Live s) {D : Divisor X}
    (he : ∀ i : Live s, ∀ P : Prime X, P.val ∈ nvCover s i.val →
      D P = (ord P (quot s i b) : ℝ)) (P : Prime X) (h : P.val ∈ nvCover s i.val) :
    (ord P (quot s b j) : ℝ) + D P = ord P (quot s i j) := by
  rw [he i P h, add_comm, ← Int.cast_add, ord, ord, ← Scheme.ord_mul (quot_ne s i b) (quot_ne s b j),
    quot_mul]
  rfl

theorem generates_iff (hx : IsNormal X.S) (hc : ∀ x : X.S, ∃ i, x ∈ nvCover s i)
    (b j : Live s) {D : Divisor X}
    (he : ∀ i : Live s, ∀ P : Prime X, P.val ∈ nvCover s i.val →
      D P = (ord P (quot s i b) : ℝ)) (x : X.S) :
    GeneratesAt D 1 (quot s b j) x ↔ x ∈ nvCover s j.val := by
  constructor
  · rintro ⟨_, V, hv, hz⟩
    obtain ⟨i, hi⟩ := live_cover s hc x
    obtain ⟨u, hu, e⟩ := germ_unit_of_order_zero hx (V := V ⊓ nvCover s i.val)
      ⟨hv, hi⟩ (quot s i j) (quot_ne s _ _) (fun P hp => by
        have h := hz P hp.1
        rw [Nat.cast_one, one_mul, order_identity s b i j he P hp.2] at h
        exact_mod_cast h)
    apply (quot_unit s i j hi).mpr
    have heq := (FaithfulSMul.algebraMap_injective (X.S.presheaf.stalk x) X.S.functionField)
      ((quot_germ s i j hi).trans e.symm)
    exact heq.symm ▸ hu
  · intro hj
    refine ⟨quot_ne s b j, nvCover s j.val, hj, fun P hp => ?_⟩
    rw [Nat.cast_one, one_mul, order_identity s b j j he P hp, quot_ord_zero s j j P hp hp,
      Int.cast_zero]

theorem ample_exists [Finite ι] (hx : IsNormal X.S) (π : X.S ⟶ U.S)
    (hc : ∀ x : X.S, ∃ i, x ∈ nvCover s i)
    (ha : ∀ i, ∀ V : U.S.affineOpens, IsAffineOpen (nvCover s i ⊓ π ⁻¹ᵁ V.val)) :
    ∃ D : Divisor X, AmpleCartier π D ∧ 0 ≤ D := by
  obtain ⟨b, _⟩ := live_cover s hc (genericPoint X.S)
  obtain ⟨D, he⟩ := exists_divisor s hc b
  refine ⟨D, ⟨?_, ?_⟩, ?_⟩
  · intro x
    obtain ⟨i, hi⟩ := live_cover s hc x
    exact ⟨_, _, hi, quot_ne s i b, he i⟩
  · intro V x hxV
    obtain ⟨j, hj⟩ := live_cover s hc x
    refine ⟨1, quot s b j, (nvCover s j.val ⊓ π ⁻¹ᵁ V.val), one_pos, Or.inr ?_, ⟨hj, hxV⟩, ha j.val V, fun y => ?_⟩
    · intro P _
      obtain ⟨i, hi⟩ := live_cover s hc P.val
      rw [Nat.cast_one, one_mul, he i P hi, Int.floor_intCast, add_comm]
      have h := quot_ord s i j P hi
      rw [← quot_mul s i b j, ord, Scheme.ord_mul (quot_ne s _ _) (quot_ne s _ _)] at h
      exact h
    · rw [generates_iff s hx hc b j he]
      exact and_comm
  · intro P
    obtain ⟨i, hi⟩ := live_cover s hc P.val
    rw [Finsupp.zero_apply, he i P hi]
    exact_mod_cast (quot_ord s i b P hi)

end BCHM.Session3.ChartDivisor

open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.ProjectiveFromSections
open Stacks.AlgebraicGeometry.ProjectiveSpaceCharts
open Stacks.ProjectiveSpaceModuli Stacks.TwistPullbackPinned
open scoped Classical
namespace BCHM.Session3
variable {k : Type u} [Field k] {X U : Variety k}

theorem affine_inter_chart {T S : Scheme.{u}} {f : T ⟶ S} {W : T.Opens}
    (hW : IsAffineHom (W.ι ≫ f)) (V : S.affineOpens) :
    IsAffineOpen (W ⊓ f ⁻¹ᵁ V.val) := by
  have H := (V.property.preimage (W.ι ≫ f)).image_of_isOpenImmersion W.ι
  rwa [Scheme.Hom.comp_preimage, Scheme.Hom.image_preimage_eq_opensRange_inf,
    Scheme.Opens.opensRange_ι] at H

theorem effectiveAmple (hx : IsNormal X.S) {π : X.S ⟶ U.S} (hπ : ProjectiveOver π) :
    ∃ D : Divisor X, AmpleCartier π D ∧ 0 ≤ D := by
  obtain ⟨n, f, hf, h⟩ := hπ.1
  let g := f ≫ projectiveSpaceOver.toIntegralAtUniverse n U.S
  apply ChartDivisor.ample_exists (pullbackCoordSection g) hx π
  · intro x
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp ((iSup_coordChart_eq_top n U.S).ge
      (show f x ∈ (⊤ : (projectiveSpaceOver n U.S).Opens) from trivial))
    refine ⟨i, ?_⟩
    unfold nvCover
    rw [nvOpen_pullbackCoordSection]
    exact hi
  · intro i V
    unfold nvCover
    rw [nvOpen_pullbackCoordSection, ← h]
    exact (affine_inter_chart (isAffineHom_coordChart_structureMorphism n U.S i) V).preimage f
end BCHM.Session3
end
