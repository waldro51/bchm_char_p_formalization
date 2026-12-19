module

public import BCHM.Session4.ConeMove
public import StacksFrontier.AlgebraicGeometry.Scheme.Glueing.RelativeOverBase

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF.Line
variable {X Y : Scheme.{u}} (L : Line X)
namespace Cone

abbrev overlap (i j : L.I) : (Piece L i).Opens := proj L i ⁻¹ᵁ L.V j
abbrev triple (i j k : L.I) : (Piece L i).Opens := overlap L i j ⊓ overlap L i k

theorem inOverlap {i j : L.I} {a : Y ⟶ Piece L i} {b : Y ⟶ Piece L j}
    (h : Move a b) (y : Y) : b y ∈ overlap L j i := by
  change (b ≫ proj L j) y ∈ L.V i
  rw [← h.base_eq]
  exact inside L a y

theorem inTriple {i j k : L.I} {a : Y ⟶ Piece L i} {b : Y ⟶ Piece L j}
    (h : Move a b) (ha : ∀ y, a y ∈ overlap L i k) (y : Y) :
    b y ∈ triple L j k i := by
  refine ⟨?_,inOverlap L h y⟩
  change (b ≫ proj L j) y ∈ L.V k
  rw [← h.base_eq]
  exact ha y

def changeChart (i j : L.I) : (overlap L i j).toScheme ⟶ (overlap L j i).toScheme :=
  let f := (overlap L i j).ι
  let h : ∀ y, (f ≫ proj L i) y ∈ L.V j := fun y => y.property
  IsOpenImmersion.lift (overlap L j i).ι (move f j h) (by
    rw [(overlap L j i).range_ι]
    rintro _ ⟨y,rfl⟩
    exact inOverlap L (move_spec _ _ _) y)

theorem changeChart_spec (i j : L.I) :
    Move (overlap L i j).ι (changeChart L i j ≫ (overlap L j i).ι) := by
  unfold changeChart
  dsimp only
  rw [IsOpenImmersion.lift_fac]
  exact move_spec _ _ _

def changeTriple (i j k : L.I) : (triple L i j k).toScheme ⟶ (triple L j k i).toScheme :=
  let f := (triple L i j k).ι
  let h : ∀ y, (f ≫ proj L i) y ∈ L.V j := fun y => y.property.1
  IsOpenImmersion.lift (triple L j k i).ι (move f j h) (by
    rw [(triple L j k i).range_ι]
    rintro _ ⟨y,rfl⟩
    exact inTriple L (k:=k) (move_spec f j h) (fun z => z.property.2) y)

theorem changeTriple_spec (i j k : L.I) :
    Move (triple L i j k).ι (changeTriple L i j k ≫ (triple L j k i).ι) := by
  unfold changeTriple
  dsimp only
  rw [IsOpenImmersion.lift_fac]
  exact move_spec _ _ _

theorem chartCompatibility (i j k : L.I) :
    changeTriple L i j k ≫ (Piece L j).homOfLE inf_le_right =
      (Piece L i).homOfLE inf_le_left ≫ changeChart L i j := by
  apply (cancel_mono (overlap L j i).ι).mp
  rw [Category.assoc,Scheme.homOfLE_ι,Category.assoc]
  apply (changeTriple_spec L i j k).unique
  have h := (changeChart_spec L i j).precomp
    ((Piece L i).homOfLE (inf_le_left : triple L i j k ≤ overlap L i j))
  rw [Scheme.homOfLE_ι] at h
  exact h

theorem chartCocycle (i j k : L.I) :
    changeTriple L i j k ≫ changeTriple L j k i ≫ changeTriple L k i j = 𝟙 _ := by
  apply (cancel_mono (triple L i j k).ι).mp
  simp only [Category.assoc,Category.id_comp]
  have h := (changeTriple_spec L i j k).trans
    ((changeTriple_spec L j k i).trans
      ((changeTriple_spec L k i j).precomp (changeTriple L j k i)) |>.precomp (changeTriple L i j k))
  exact h.eq.symm

/-- Gluing the local affine lines by the dual transition law. -/
def data : Scheme.RelativeGlueData X where
  J := L.I
  base := L.V
  iSup_base := L.cover
  obj := Piece L
  proj := proj L
  proj_preimage_eq_top i := top_unique (fun y _ => inside L (𝟙 (Piece L i)) y)
  t := changeChart L
  t_over i j := by rw [← Category.assoc]; exact (changeChart_spec L i j).base_eq.symm
  t_self i := by
    apply (cancel_mono (overlap L i i).ι).mp
    rw [Category.id_comp]
    exact (changeChart_spec L i i).eq.symm
  t' := changeTriple L
  t'_fac := chartCompatibility L
  cocycle := chartCocycle L

end Cone

/-- Total space of the dual of the invertible sheaf described by L. -/
abbrev total : Scheme := (Cone.data L).glued
abbrev proj : L.total ⟶ X := (Cone.data L).toBase
abbrev chart (i : L.I) : Cone.Piece L i ⟶ L.total := (Cone.data L).ι i

@[reassoc (attr := simp)]
theorem chart_proj (i : L.I) : L.chart i ≫ L.proj = Cone.proj L i :=
  (Cone.data L).ι_toBase i

theorem chartPullback (i : L.I) : IsPullback (Cone.base L i) (L.chart i) (L.V i).ι L.proj := by
  have he : (Cone.data L).projRestrict i = Cone.base L i := by
    apply (cancel_mono (L.V i).ι).mp
    exact (Cone.data L).projRestrict_ι i
  rw [← he]
  exact (Cone.data L).isPullback_projRestrict_ι i

end BCHM.BPF.Line
end
