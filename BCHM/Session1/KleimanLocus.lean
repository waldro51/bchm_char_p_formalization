module

public import BCHM.Session1.KleimanChart
public import BCHM.Session1.KleimanSheaf
public import StacksFrontier.AlgebraicGeometry.NonvanishingSpelling.Basic
import StacksFrontier.AlgebraicGeometry.NonvanishingAffineIntersection.Basic
import BCHM.Session3.RankAmple

/-! From the section surviving the removal argument to an affine
nonvanishing locus for the corresponding line bundle. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.Ample Stacks.NonvanishingOpen Stacks.NonvanishingSpelling
open Stacks.NonvanishingLocusRestrict
open scoped Classical
universe u
namespace BCHM.Session1.Kleiman
open Foundations.Rational
variable {k : Type u} [Field k] {X : Variety k} (hx : IsNormal X.S)
  {H G : Divisor X}

lemma rational_locus (hc : Cartier G) {z : X.F} (hz : IsSection G ⊤ 1 z)
    (x : X.S) :
    x ∈ nonvanishingLocus (X := X.S) (sheaf hx G) (Session3.Rank.localSection hx G hz) ↔
      GeneratesAt G 1 z x := by
  exact (show x ∈ nonvanishingLocus (X := X.S) (sheaf hx G) (Session3.Rank.localSection hx G hz) ↔
    x ∈ nonvanishingLocusOn (X := X.S) (sheaf hx G) ⊤ (Session3.Rank.localSection hx G hz)
      from ⟨fun h => ⟨trivial,h⟩,fun h => h.2⟩).trans
    ((Session3.Rank.local_nonvanishing hx G hc hz x).trans (and_iff_right trivial))

include hx in
theorem affine_chart (hh : BB.AffineSystem H) (hg : Cartier G)
    {z : X.F} (hz : z ≠ 0) (hs : IsSection (G-H) ⊤ 1 z) :
    ∃ (t : X.F) (V : X.S.Opens), genericPoint X.S ∈ V ∧ BB.Chart G t V := by
  have he := cartier_add hg (cartier_neg hh.1)
  have : IsInvertibleModule X.S (sheaf hx (G-H)) := invertible hx _ he
  let M : X.S.Modules := sheaf hx (G-H)
  let s : Γ(M,⊤) := Session3.Rank.localSection hx _ hs
  let V := nonvanishingOpen X.S M s
  have hv : ∀ y, y ∈ V ↔ GeneratesAt (G-H) 1 z y := rational_locus hx he hs
  have h := affine_product hh hz hs V hv
    (fun _ hu => Stacks.NonvanishingAffineIntersection.isAffineOpen_inf_nonvanishingOpen M s hu)
  rwa [add_comm H,sub_add_cancel] at h

theorem chart_to_section (hg : Cartier G)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.S.presheaf
      (structureSheafRing X.S.toRingedSpace).property (sheaf hx G)]
    {z : X.F} {V : X.S.Opens} (hv : genericPoint X.S ∈ V) (h : BB.Chart G z V) :
    ∃ s : (sheaf hx G).sections,
      IsAffineOpen (Stacks.SheafOfModules.nonvanishingOpen (X := X.S.toRingedSpace) (sheaf hx G) s) ∧
      (↑(Stacks.SheafOfModules.nonvanishingOpen (X := X.S.toRingedSpace)
        (sheaf hx G) s) : Set X.S).Nonempty := by
  let M : X.S.Modules := sheaf hx G
  let t : Γ(M,⊤) := Session3.Rank.localSection hx G h.2.1
  let s := (sectionsEquiv X.S M).symm t
  have e : Stacks.SheafOfModules.nonvanishingOpen (X := X.S.toRingedSpace) M s = V := by
    apply SetLike.coe_injective
    exact (stalkNonvanishingLocus_symm_eq X.S M t).trans (Set.ext fun x =>
      (rational_locus hx hg h.2.1 x).trans (h.2.2.2 x).symm)
  refine ⟨s,?_,?_⟩
  · rw [e]; exact h.2.2.1
  · rw [e]; exact ⟨_,hv⟩

end BCHM.Session1.Kleiman
end
