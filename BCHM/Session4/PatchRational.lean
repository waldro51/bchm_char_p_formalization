module

public import BCHM.Session4.PatchFinite
public import BCHM.Session4.JetPower
import StacksFrontier.AlgebraicGeometry.NormalExtension.Basic
import StacksFrontier.AlgebraicGeometry.AmpleBridge.Basic
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open Stacks.ProjectiveSpaceSections Stacks.HProjective Stacks.SheafOfModules
open scoped Classical
universe u
namespace BCHM.BPF.Patch
attribute [local instance] Stacks.SheafOfModules.UnitTransitionCocycle.sectionsProductModule
variable {X S : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- The generator test can be read in any one coordinate of a glued line. -/
theorem unitCoordinate (P : Line X) (n : ℕ) (s : (P.moduleCocycle n).sectionsSubmodule ⊤)
    (i : P.I) (x : X) (hx : x ∈ P.V i) :
    x ∈ Stacks.Ample.nonvanishingLocus (P.tensorModule n) s ↔
      IsUnit (X.presheaf.germ (⊤ ⊓ P.V i) x ⟨trivial,hx⟩ (s.val i)) := by
  let D := P.moduleCocycle n
  have hi := P.tensorModuleInvertible n
  let a := Jets.coord (M := P.tensorModule n) s (Jets.frame P n i)
  have he : a • D.chartSection i = D.sectionsMap (show P.V i ≤ ⊤ from le_top) s :=
    Jets.coord_eq (M := P.tensorModule n) s (Jets.frame P n i)
  have h := congrArg (fun t : D.sectionsSubmodule (P.V i) => t.val i) he
  change (a • D.chartSection i).val i = (D.sectionsMap le_top s).val i at h
  rw [D.sectionsMap_val] at h
  change X.presheaf.map (homOfLE (inf_le_left : P.V i ⊓ P.V i ≤ P.V i)).op a *
    (D.transition i i (P.V i ⊓ P.V i) inf_le_left inf_le_right).val = _ at h
  rw [D.transition_self,Units.val_one,mul_one] at h
  have hg := congrArg (X.presheaf.germ (P.V i ⊓ P.V i) x ⟨hx,hx⟩) h
  rw [TopCat.Presheaf.germ_res_apply,TopCat.Presheaf.germ_res_apply] at hg
  exact (Jets.nonvanishing (M := P.tensorModule n) s (Jets.frame P n i) x hx).trans (iff_of_eq (congrArg IsUnit hg))

variable [AlgebraicGeometry.IsIntegral X]

/-- A rational coefficient measured against a chosen frame at every point.
The frames may be selected on different models. Only the ratios of
generating sections are needed to recover the line on the glued scheme. -/
def Coeff (w : X → X.functionField) (s : X.functionField) (V : X.Opens) : Prop :=
  s ≠ 0 ∧ ∀ x : X, ∃ b : X.presheaf.stalk x,
    algebraMap _ X.functionField b = s * w x ∧ (x ∈ V ↔ IsUnit b)

variable {w : X → X.functionField} {s t : X.functionField} {V W : X.Opens}

theorem Coeff.divide (hs : Coeff w s V) (ht : Coeff w t W) (x : X) (hx : x ∈ W) :
    ∃ b : X.presheaf.stalk x, algebraMap _ X.functionField b = s/t ∧ (x ∈ V ↔ IsUnit b) := by
  obtain ⟨b,hb,hb'⟩ := hs.2 x
  obtain ⟨c,hc,hc'⟩ := ht.2 x
  let u := (hc'.mp hx).unit
  have h : (u : X.presheaf.stalk x) = c := IsUnit.unit_spec _
  refine ⟨b * (u⁻¹).val,?_,?_⟩
  · apply mul_right_cancel₀ (Scheme.algebraMap_functionField_ne_zero (hc'.mp hx).ne_zero)
    rw [← map_mul,mul_assoc,← h,Units.inv_mul,mul_one,hb,h,hc,← mul_assoc,
      div_mul_cancel₀ _ ht.1]
  · rw [IsUnit.mul_iff]
    exact hb'.trans (and_iff_left (u⁻¹).isUnit).symm

theorem Coeff.unit (hs : Coeff w s V) (ht : Coeff w t W) :
    ∃ u : Γ(X,V ⊓ W)ˣ, ∀ [Nonempty (V ⊓ W : X.Opens)],
      X.germToFunctionField _ u.val = t/s := by
  by_cases hv : Nonempty (V ⊓ W : X.Opens)
  · obtain ⟨a,ha⟩ := exists_germToFunctionField_eq_of_forall_mem_range X
      (V ⊓ W) (t/s) fun y => (ht.divide hs y y.property.1).imp fun _ h => h.1
    obtain ⟨b,hb⟩ := exists_germToFunctionField_eq_of_forall_mem_range X
      (V ⊓ W) (s/t) fun y => (hs.divide ht y y.property.2).imp fun _ h => h.1
    have h : a * b = 1 := by
      apply X.germToFunctionField_injective (V ⊓ W)
      rw [map_mul,ha,hb,div_mul_div_cancel₀ hs.1,div_self ht.1,map_one]
    exact ⟨⟨a,b,h,(mul_comm _ _).trans h⟩,fun [_] => ha⟩
  exact ⟨1,by intro he; exact (hv he).elim⟩

variable {ι : Type u} (V : ι → X.Opens) (s : ι → X.functionField)

set_option backward.isDefEq.respectTransparency false in
theorem makeLine (hs : ∀ i, Coeff w (s i) (V i)) (hc : iSup V = ⊤) :
    ∃ u : ∀ i j, Γ(X,V i ⊓ V j)ˣ,
      (∀ i j, ∀ [Nonempty (V i ⊓ V j : X.Opens)], X.germToFunctionField _ (u i j).val = s j/s i) ∧
      ∀ i j x, ∀ h : x ∈ V i ⊓ V j, ∀ l, ∀ hl : x ∈ V l,
        X.presheaf.germ _ x h (u i j).val *
          X.presheaf.germ (V j ⊓ V l) x ⟨h.2,hl⟩ (u j l).val =
          X.presheaf.germ (V i ⊓ V l) x ⟨h.1,hl⟩ (u i l).val := by
  choose u hu using fun i j => (hs i).unit (hs j)
  refine ⟨u,hu,?_⟩
  intro i j x h l hl
  have : Nonempty (V i ⊓ V j : X.Opens) := ⟨⟨x,h⟩⟩
  have : Nonempty (V j ⊓ V l : X.Opens) := ⟨⟨x,h.2,hl⟩⟩
  have : Nonempty (V i ⊓ V l : X.Opens) := ⟨⟨x,h.1,hl⟩⟩
  apply IsFractionRing.injective (X.presheaf.stalk x) X.functionField
  rw [map_mul,X.algebraMap_germ_eq_germToFunctionField h,
    X.algebraMap_germ_eq_germToFunctionField (x := x) (U := V j ⊓ V l) ⟨h.2,hl⟩,
    X.algebraMap_germ_eq_germToFunctionField (x := x) (U := V i ⊓ V l) ⟨h.1,hl⟩,
    hu i j,hu j l,hu i l,mul_comm,div_mul_div_cancel₀ (hs j).1]

set_option backward.isDefEq.respectTransparency false in
theorem makeCoordinate (P : Line X) (t : P.I → X.functionField)
    (hne : ∀ i, Nonempty (P.V i)) (hs : ∀ i, Coeff w (t i) (P.V i))
    (hu : ∀ i j, ∀ [Nonempty (P.V i ⊓ P.V j : X.Opens)],
      X.germToFunctionField _ (P.u i j).val = t j/t i)
    (k : P.I) :
    ∃ a : Γ(P.tensorModule 1,⊤), Stacks.Ample.nonvanishingLocus (P.tensorModule 1) a =
      (P.V k : Set X) := by
  have ne (i : P.I) : Nonempty (⊤ ⊓ P.V i : X.Opens) := by rw [top_inf_eq]; exact hne i
  choose r hr using fun i => exists_germToFunctionField_eq_of_forall_mem_range X
    (⊤ ⊓ P.V i) (t k/t i) fun y => ((hs k).divide (hs i) y y.property.2).imp fun _ h => h.1
  have hc : r ∈ (P.moduleCocycle 1).sectionsSubmodule ⊤ := by
    apply (P.memTensorSections 1 ⊤ r).mpr
    intro i j x hx hi hj
    have : Nonempty (P.V i ⊓ P.V j : X.Opens) := ⟨⟨x,hi,hj⟩⟩
    apply IsFractionRing.injective (X.presheaf.stalk x) X.functionField
    rw [pow_one,map_mul,
      X.algebraMap_germ_eq_germToFunctionField (x := x) (U := ⊤ ⊓ P.V i) ⟨hx,hi⟩,
      X.algebraMap_germ_eq_germToFunctionField (x := x) (U := P.V i ⊓ P.V j) ⟨hi,hj⟩,
      X.algebraMap_germ_eq_germToFunctionField (x := x) (U := ⊤ ⊓ P.V j) ⟨hx,hj⟩,
      hr i,hu i j,hr j,mul_comm,div_mul_div_cancel₀ (hs j).1]
  let a : (P.moduleCocycle 1).sectionsSubmodule ⊤ := ⟨r,hc⟩
  refine ⟨a,Set.ext fun x => ?_⟩
  obtain ⟨i,hx⟩ := Opens.mem_iSup.mp (show x ∈ iSup P.V by rw [P.cover]; trivial)
  obtain ⟨b,hb,hu'⟩ := (hs k).divide (hs i) x hx
  have hb' : X.presheaf.germ (⊤ ⊓ P.V i) x ⟨trivial,hx⟩ (a.val i) = b := by
    apply IsFractionRing.injective (X.presheaf.stalk x) X.functionField
    exact (X.algebraMap_germ_eq_germToFunctionField
      (x := x) (U := ⊤ ⊓ P.V i) ⟨trivial,hx⟩ (r i)).trans ((hr i).trans hb.symm)
  exact (unitCoordinate P 1 a i x hx).trans (hb'.symm ▸ hu'.symm)

theorem projectiveOfRationalCharts [IsAffine S] (π : X ⟶ S) [IsProper π]
    (hne : ∀ i, Nonempty (V i)) (hs : ∀ i, Coeff w (s i) (V i))
    (hc : iSup V = ⊤) {n : ℕ} (e : Fin (n+1) ≃ ι)
    (h : ∀ x : X, ∃ U : X.Opens, IsAffineOpen U ∧ ∀ z : X,
      (∀ i, x ∈ V i ↔ z ∈ V i) → z ∈ U) :
    IsHProjective π := by
  obtain ⟨u,hu,hcoc⟩ := makeLine V s hs hc
  let P : Line X := ⟨ι,V,hc,u,hcoc⟩
  have hi := P.tensorModuleInvertible 1
  choose a ha using makeCoordinate P s hne hs hu
  let b (i : Fin (n+1)) := sectionsOfTop (X := X.toRingedSpace) (P.tensorModule 1) (a (e i))
  have hb (i : Fin (n+1)) : nonvanishingChart (P.tensorModule 1) (b i) = V (e i) :=
    Opens.ext ((Stacks.AmpleBridge.nonvanishingLocus_sectionsOfTop (P.tensorModule 1)
      (a (e i))).trans (ha (e i)))
  refine projectiveOfCharts π (P.tensorModule 1) b ?_ ?_
  · simp only [hb]
    exact (e.surjective.iSup_comp V).trans hc
  intro x
  obtain ⟨U,hU,hu⟩ := h x
  refine ⟨U,hU,fun z hz => hu z fun i => ?_⟩
  obtain ⟨j,rfl⟩ := e.surjective i
  simpa only [hb] using hz j

end BCHM.BPF.Patch
end
