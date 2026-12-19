module

public import BCHM.Session4.PatchRational
import Mathlib.Topology.NoetherianSpace

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.ProjectiveSpaceSections Stacks.HProjective
open Stacks.SheafOfModules.TensorStalkRingedSpace
open scoped Classical
universe u
namespace BCHM.BPF.Patch
variable {X S : Scheme.{u}}

/-- A finite set of chart tests can detect whether a point lies on
the marked fibre and then distinguish points on that fibre using
only intersections with the second family of charts. -/
theorem chooseTests [NoetherianSpace X] (F : Set X) (V : X → X.Opens)
    (hv : ∀ x, x ∈ V x)
    (ho : ∀ x ∉ F, IsAffineOpen (V x) ∧ ∀ z ∈ V x, z ∉ F)
    (hi : ∀ x ∈ F, ∃ W : X.Opens, IsAffineOpen W ∧ ∀ z ∈ V x, z ∈ F → z ∈ W) :
    ∃ I : Finset X, (∀ x, ∃ i ∈ I, x ∈ V i) ∧
      ∀ x : X, ∃ W : X.Opens, IsAffineOpen W ∧ ∀ z : X,
        (∀ i ∈ I, x ∈ V i ↔ z ∈ V i) → z ∈ W := by
  have covers (Z : Set X) : ∃ I : Finset X,
      (∀ i ∈ I, i ∈ Z) ∧ ∀ x ∈ Z, ∃ i ∈ I, x ∈ V i := by
    obtain ⟨J,hJ⟩ := (NoetherianSpace.isCompact Z).elim_finite_subcover
      (fun x : Z => (V x : Set X)) (fun x => (V x).isOpen)
      (fun x hx => Set.mem_iUnion.mpr ⟨⟨x,hx⟩,hv x⟩)
    refine ⟨J.image Subtype.val,?_,fun x hx => ?_⟩
    · intro i h
      obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp h
      exact z.property
    obtain ⟨i,hi,he⟩ := Set.mem_iUnion₂.mp (hJ hx)
    exact ⟨i,Finset.mem_image_of_mem _ hi,he⟩
  obtain ⟨A,ha,hA⟩ := covers Fᶜ
  obtain ⟨B,hb,hB⟩ := covers F
  refine ⟨A ∪ B,fun x => ?_,fun x => ?_⟩
  · by_cases hx : x ∈ F
    · obtain ⟨i,hix,hv'⟩ := hB x hx
      exact ⟨i,Finset.mem_union_right _ hix,hv'⟩
    · obtain ⟨i,hix,hv'⟩ := hA x hx
      exact ⟨i,Finset.mem_union_left _ hix,hv'⟩
  by_cases hx : x ∈ F
  · obtain ⟨i,hix,hxi⟩ := hB x hx
    obtain ⟨W,hW,hw⟩ := hi i (hb i hix)
    refine ⟨W,hW,fun z hz => hw z ((hz i (Finset.mem_union_right _ hix)).mp hxi) ?_⟩
    by_contra hn
    obtain ⟨j,hj,hzj⟩ := hA z hn
    exact (ho j (ha j hj)).2 x ((hz j (Finset.mem_union_left _ hj)).mpr hzj) hx
  obtain ⟨i,hix,hxi⟩ := hA x hx
  exact ⟨V i,(ho i (ha i hix)).1,fun z hz => (hz i (Finset.mem_union_left _ hix)).mp hxi⟩

variable [AlgebraicGeometry.IsIntegral X] (w : X → X.functionField)

/-- The open cut out by a rational section of some positive power. -/
def Cut (V : X.Opens) : Prop :=
  ∃ (d : ℕ) (s : X.functionField), 0 < d ∧ Coeff (fun x => (w x)^d) s V

theorem Coeff.power {w : X → X.functionField} {s : X.functionField} {V : X.Opens}
    (hs : Coeff w s V) {a : ℕ} (ha : 0 < a) : Coeff (fun x => (w x)^a) (s^a) V := by
  refine ⟨pow_ne_zero _ hs.1,fun x => ?_⟩
  obtain ⟨b,hb,hx⟩ := hs.2 x
  exact ⟨b^a,by rw [map_pow,hb,mul_pow],hx.trans (isUnit_pow_iff ha.ne').symm⟩

/-- Projectivity from two systems of nonvanishing opens. No regularity
assumption on the fibre, or on the charts cutting out the fibre, is needed. -/
theorem projectiveOfFibreCharts [IsAffine S] [NoetherianSpace X] [Nonempty X]
    (π : X ⟶ S) [IsProper π] (F : Set X)
    (ho : ∀ x ∉ F, ∃ V : X.Opens, x ∈ V ∧ Cut w V ∧ IsAffineOpen V ∧ ∀ z ∈ V, z ∉ F)
    (hi : ∀ x ∈ F, ∃ V : X.Opens, x ∈ V ∧ Cut w V ∧
      ∃ W : X.Opens, IsAffineOpen W ∧ ∀ z ∈ V, z ∈ F → z ∈ W) :
    IsHProjective π := by
  have charts (x : X) : ∃ V : X.Opens, x ∈ V ∧ Cut w V ∧
      (x ∉ F → IsAffineOpen V ∧ ∀ z ∈ V, z ∉ F) ∧
      (x ∈ F → ∃ W : X.Opens, IsAffineOpen W ∧ ∀ z ∈ V, z ∈ F → z ∈ W) := by
    by_cases h : x ∈ F
    · obtain ⟨V,hx,hc,hw⟩ := hi x h
      exact ⟨V,hx,hc,fun hn => (hn h).elim,fun _ => hw⟩
    obtain ⟨V,hx,hc,ha⟩ := ho x h
    exact ⟨V,hx,hc,fun _ => ha,fun h' => (h h').elim⟩
  choose V hv hc ha hw using charts
  obtain ⟨I,hI,hsep⟩ := chooseTests F V hv ha hw
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨i,hi',_⟩ := hI x
  have : Nonempty I := ⟨⟨i,hi'⟩⟩
  obtain ⟨n,he⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := I)).ne'
  let e : Fin (n+1) ≃ I := (Fintype.equivFinOfCardEq he).symm
  unfold Cut at hc
  choose d a hd hpow using hc
  let N := ∏ j ∈ I, d j
  have hN : 0 < N := Finset.prod_pos fun j _ => hd j
  have sec (j : I) : ∃ s : X.functionField, Coeff (fun x => (w x)^N) s (V j.val) := by
    obtain ⟨r,heq⟩ := Finset.dvd_prod_of_mem d j.property
    have hr : 0 < r := Nat.pos_of_ne_zero fun h => hN.ne'
      (by rw [show N = d j.val * r from heq,h,mul_zero])
    rw [show N = d j.val * r from heq]
    simp only [pow_mul]
    exact ⟨_,(hpow j.val).power hr⟩
  choose s hs using sec
  refine projectiveOfRationalCharts (fun i : I => V i.val) s π
    (fun i => ⟨⟨_,hv i.val⟩⟩) hs ?_ e ?_
  · refine top_unique fun y _ => Opens.mem_iSup.mpr ?_
    obtain ⟨i,hi,hv⟩ := hI y
    exact ⟨⟨i,hi⟩,hv⟩
  intro y
  obtain ⟨W,hW,hsep⟩ := hsep y
  exact ⟨W,hW,fun z hz => hsep z fun i hi => hz ⟨i,hi⟩⟩

end BCHM.BPF.Patch
end
