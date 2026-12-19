module

public import BCHM.Session4.PatchCover
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BPF.Patch
variable {X S : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]

/-- Stalkwise values of a rational section of positive degree. No
openness of the unit locus is required at this stage. -/
def Measured (w : X → X.functionField) (U : Set X) : Prop :=
  ∃ (m : ℕ) (s : X.functionField), 0 < m ∧ s ≠ 0 ∧ ∀ x : X,
    ∃ b : X.presheaf.stalk x, algebraMap _ X.functionField b = s * (w x)^m ∧
      (x ∈ U ↔ IsUnit b)

variable {w : X → X.functionField} {U V : Set X}

/-- The regularity of a ratio at one point holds on a neighbourhood.
The two sections can originally have different degrees. -/
theorem Measured.compare (h : Measured w U) (g : Measured w V)
    {x : X} (hx : x ∈ U) :
    ∃ W : X.Opens, x ∈ W ∧ ∀ y ∈ W, y ∈ V → y ∈ U := by
  obtain ⟨m,s,hm,hs,hu⟩ := h
  obtain ⟨n,t,hn,_,hv⟩ := g
  obtain ⟨a,ha,ha'⟩ := hu x
  obtain ⟨b,hb,_⟩ := hv x
  let u := ((ha'.mp hx).pow n).unit
  let c := b^m * (u⁻¹).val
  have hc : algebraMap (X.presheaf.stalk x) X.functionField c = t^m / s^n := by
    apply mul_right_cancel₀ (Scheme.algebraMap_functionField_ne_zero ((ha'.mp hx).pow n).ne_zero)
    rw [← map_mul,show c * a^n = b^m from by
      unfold c; rw [mul_assoc,← show u.val = a^n from IsUnit.unit_spec _,Units.inv_mul,mul_one],
      map_pow,hb,map_pow,ha,mul_pow,mul_pow,← pow_mul,← pow_mul,mul_comm m n,
      ← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ hs)]
  obtain ⟨W,hxW,r,hr⟩ := X.presheaf.exists_germ_eq c
  have : Nonempty W := ⟨⟨x,hxW⟩⟩
  have hval : X.germToFunctionField W r = t^m / s^n := by
    rw [← X.algebraMap_germ_eq_germToFunctionField hxW,hr,hc]
  refine ⟨W,hxW,fun y hy hy' => ?_⟩
  obtain ⟨a',ha₁,ha₂⟩ := hu y
  obtain ⟨b',hb₁,hb₂⟩ := hv y
  have he : X.presheaf.germ W y hy r * a'^n = b'^m := by
    apply IsFractionRing.injective (X.presheaf.stalk y) X.functionField
    rw [map_mul,X.algebraMap_germ_eq_germToFunctionField hy,hval,map_pow,map_pow,ha₁,hb₁,
      mul_pow,mul_pow,← pow_mul,← pow_mul,mul_comm m n,← mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero _ hs)]
  have hunit := (hb₂.mp hy').pow m
  rw [← he,IsUnit.mul_iff] at hunit
  exact ha₂.mpr ((isUnit_pow_iff hn.ne').mp hunit.2)

/-- A finite family covering the points forces all the measured loci
to be open, even if the chosen stalk frames were unrelated. -/
theorem Measured.isOpen {ι : Type u} [Finite ι] (h : Measured w U)
    (V : ι → Set X) (hv : ∀ i, Measured w (V i)) (hc : ∀ x, ∃ i, x ∈ V i) :
    IsOpen U := by
  refine isOpen_iff_forall_mem_open.mpr fun x hx => ?_
  choose W hw hh using fun i => h.compare (hv i) hx
  refine ⟨⋂ i, (W i : Set X),fun y hy => ?_,isOpen_iInter_of_finite (fun i => (W i).isOpen),
    Set.mem_iInter.mpr hw⟩
  obtain ⟨i,hi⟩ := hc y
  exact hh i y (Set.mem_iInter.mp hy i) hi

/-- A finite collection of sections generating on one stratum suffices
even when their global unit loci are not yet known to be open. -/
theorem finiteMeasurements [NoetherianSpace X] (Z : Set X)
    (h : ∀ x ∈ Z, ∃ (U : Set X) (V : X.Opens), Measured w U ∧
      x ∈ V ∧ ∀ z ∈ V, z ∈ Z → z ∈ U) :
    ∃ (I : Finset Z) (U : Z → Set X), (∀ i, Measured w (U i)) ∧
      ∀ x ∈ Z, ∃ i ∈ I, x ∈ U i := by
  choose U V hu hv hh using fun x : Z => h x x.property
  obtain ⟨I,hI⟩ := (NoetherianSpace.isCompact Z).elim_finite_subcover
    (fun x => (V x : Set X)) (fun x => (V x).isOpen)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x,hx⟩,hv ⟨x,hx⟩⟩)
  refine ⟨I,U,hu,fun x hx => ?_⟩
  obtain ⟨i,hi,hxi⟩ := Set.mem_iUnion₂.mp (hI hx)
  exact ⟨i,hi,hh i x hxi hx⟩

/-- Test projectivity on the complement and the fibre separately.
Only the values of the lifted sections on the fibre have to reproduce
the local system there. -/
theorem projectiveOfMeasurements [IsAffine S] [NoetherianSpace X] [Nonempty X]
    (π : X ⟶ S) [IsProper π] (w : X → X.functionField) (F : Set X)
    (ho : ∀ x ∉ F, ∃ V : X.Opens, x ∈ V ∧ Measured w V ∧ IsAffineOpen V ∧ ∀ z ∈ V, z ∉ F)
    (hi : ∀ x ∈ F, ∃ (U : Set X) (W : X.Opens), Measured w U ∧ IsAffineOpen W ∧
      x ∈ W ∧ ∀ z ∈ F, z ∈ U ↔ z ∈ W) :
    IsHProjective π := by
  obtain ⟨A,U,hu,hA⟩ := finiteMeasurements (w := w) Fᶜ (by
    intro x hx
    obtain ⟨V,hx,hv,_⟩ := ho x hx
    exact ⟨V,V,hv,hx,fun _ h _ => h⟩)
  obtain ⟨B,V,hv,hB⟩ := finiteMeasurements (w := w) F (by
    intro x hx
    obtain ⟨U,W,h,_,hx,hh⟩ := hi x hx
    exact ⟨U,W,h,hx,fun y hy hF => (hh y hF).mpr hy⟩)
  let test : A ⊕ B → Set X := Sum.elim (fun i : A => U i.val) (fun j : B => V j.val)
  have ht : ∀ i, Measured w (test i) := Sum.rec (fun i => hu i.val) (fun j => hv j.val)
  have hall (x : X) : ∃ i, x ∈ test i := by
    by_cases hx : x ∈ F
    · obtain ⟨j,hj,hx⟩ := hB x hx
      exact ⟨.inr ⟨j,hj⟩,hx⟩
    obtain ⟨i,hi,hx⟩ := hA x hx
    exact ⟨.inl ⟨i,hi⟩,hx⟩
  apply projectiveOfFibreCharts w π F
  · intro x hx
    obtain ⟨W,hx,hw,ha,hF⟩ := ho x hx
    exact ⟨W,hx,hw,ha,hF⟩
  intro x hx
  obtain ⟨U,W,h,ha,hxW,hh⟩ := hi x hx
  exact ⟨⟨U,h.isOpen test ht hall⟩,(hh x hx).mpr hxW,h,W,ha,fun y hy hF => (hh y hF).mp hy⟩

end BCHM.BPF.Patch
end
