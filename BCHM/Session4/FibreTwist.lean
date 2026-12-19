module

public import BCHM.Session4.FibreOverlap
import Mathlib.AlgebraicGeometry.Gluing

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4.Fibre
variable {k : Type u} [Field k] {S B T : Scheme.{u}} {π : S ⟶ B} {p : T ⟶ S}
  {U : B.Opens} {A : S.Opens} {F : Type u} [Field F]

theorem controlChart (b : B ⟶ Spec (.of k)) [LocallyOfFiniteType b]
    (π : S ⟶ B) [LocallyOfFiniteType π] (hU : IsAffineOpen U)
    (hA : IsAffineOpen A) (le : A ≤ π ⁻¹ᵁ U)
    (D : Set Γ(S,A)) (hD : D.Countable) :
    ∃ Z : Set Γ(B,U), Z.Countable ∧
    ∀ {F : Type u} [Field F] (a g : Γ(B,U) ⟶ CommRingCat.of F),
      (∀ z ∈ Z, g z = a z) →
      ∀ {T : Scheme.{u}} (p : T ⟶ S) (q : T ⟶ Spec (.of F)),
      p ≫ π = q ≫ Spec.map a ≫ hU.fromSpec →
      ∃ s : Γ(S,A) ⟶ Γ(T,p ⁻¹ᵁ A), π.appLE U A le ≫ s = send q g (p ⁻¹ᵁ A) ∧
        ∀ r ∈ D, s r = p.app A r := by
  obtain ⟨Z,hZ,h⟩ := control b π hU hA le D hD
  refine ⟨Z,hZ,?_⟩
  intro F _ a g he T p q hp
  refine h (send q a _) (send q g _) (fun z hz => ?_) (p.app A) (section_comp q a hU hp le)
  rw [send,send,CommRingCat.comp_apply,CommRingCat.comp_apply,he z hz]

set_option maxHeartbeats 1600000 in
/-- On an affine cover, prescribe generators on the charts, their
restrictions and one additional function on each intersection. The induced
maps glue, and the extra functions retain their original images. -/
theorem controlDiagram (b : B ⟶ Spec (.of k)) [LocallyOfFiniteType b]
    (π : S ⟶ B) [LocallyOfFiniteType π] [IsSeparated π] (hU : IsAffineOpen U)
    {ι : Type u} [Finite ι] (A : ι → S.Opens) (ha : ∀ i, IsAffineOpen (A i))
    (le : ∀ i, A i ≤ π ⁻¹ᵁ U) (hc : π ⁻¹ᵁ U ≤ iSup A)
    (r : ∀ i j, Γ(S,A i ⊓ A j)) :
    ∃ Z : Set Γ(B,U), Z.Countable ∧
    ∀ {F : Type u} [Field F] (a g : Γ(B,U) ⟶ CommRingCat.of F),
      (∀ z ∈ Z, g z = a z) →
      ∀ {T : Scheme.{u}} (p : T ⟶ S) (q : T ⟶ Spec (.of F)),
      p ≫ π = q ≫ Spec.map a ≫ hU.fromSpec →
      ∃ f : T ⟶ S, f ≫ π = q ≫ Spec.map g ≫ hU.fromSpec ∧
        ∀ i j, ∃ h : p ⁻¹ᵁ (A i ⊓ A j) ≤ f ⁻¹ᵁ (A i ⊓ A j),
          f.appLE _ _ h (r i j) = p.app _ (r i j) := by
  choose G hG hg using fun i => chartTest b (ha i) (le i)
  choose C hC hchart using fun i => controlChart b π hU (ha i) (le i) (G i) (hG i)
  let W (i j) := A i ⊓ A j
  have hw (i j) : IsAffineOpen (W i j) :=
    (isAffineHom_diagonal_iff (f:=π)).mp inferInstance _ hU _ (le i) _ (le j) (ha i) (ha j)
  have hl (i j) : W i j ≤ π ⁻¹ᵁ U := inf_le_left.trans (le i)
  let l (i j) := S.presheaf.map (homOfLE (show W i j ≤ A i from inf_le_left)).op
  let d (i j) := S.presheaf.map (homOfLE (show W i j ≤ A j from inf_le_right)).op
  let D (i j) : Set Γ(S,W i j) := insert (r i j) ((l i j '' G i) ∪ (d i j '' G j))
  have hD (i j) : (D i j).Countable :=
    (((hG i).image (l i j)).union ((hG j).image (d i j))).insert _
  choose E hE hedge using fun i j => controlChart b π hU (hw i j) (hl i j) (D i j) (hD i j)
  refine ⟨(⋃ i, C i) ∪ (⋃ i, ⋃ j, E i j),(Set.countable_iUnion hC).union
    (Set.countable_iUnion fun i => Set.countable_iUnion (hE i)),?_⟩
  intro F _ a g h T p q he
  choose s hs hs' using fun i => hchart i a g (fun z hz => h z (.inl (Set.mem_iUnion.mpr ⟨i,hz⟩)))
    p q he
  choose t ht ht' using fun i j => hedge i j a g
    (fun z hz => h z (.inr (Set.mem_iUnion₂.mpr ⟨i,j,hz⟩))) p q he
  let V (i) := p ⁻¹ᵁ A i
  have hv : iSup V = ⊤ := by
    refine top_unique fun x _ => ?_
    have hx : π (p x) ∈ U := by
      change (p ≫ π) x ∈ U
      rw [he]
      exact hU.range_fromSpec.le ⟨_,rfl⟩
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (hc (show p x ∈ π ⁻¹ᵁ U from hx))
    exact Opens.mem_iSup.mpr ⟨i,hi⟩
  have hi (i j) :
      T.homOfLE (show V i ⊓ V j ≤ V i from inf_le_left) ≫ chartMap p (ha i) (s i) =
        chartMap p (hw i j) (t i j) :=
    chartMap_overlap q g (hw i j) (ha i) (le i) (hl i j) inf_le_left (G i) (hg i)
      (hs i) (ht i j) (hs' i) (fun z hz => ht' i j _ (Set.mem_insert_of_mem _ (.inl ⟨z,hz,rfl⟩)))
  have hj (i j) :
      T.homOfLE (show V i ⊓ V j ≤ V j from inf_le_right) ≫ chartMap p (ha j) (s j) =
        chartMap p (hw i j) (t i j) :=
    chartMap_overlap q g (hw i j) (ha j) (le j) (hl i j) inf_le_right (G j) (hg j)
      (hs j) (ht i j) (hs' j) (fun z hz => ht' i j _ (Set.mem_insert_of_mem _ (.inr ⟨z,hz,rfl⟩)))
  obtain ⟨f,hf,hf'⟩ := glueMaps (π:=π) V hv (q ≫ Spec.map g ≫ hU.fromSpec)
    (fun i => chartMap p (ha i) (s i)) (fun i => chartMap_base q g hU (ha i) (le i) _ (hs i))
    (fun i j => (hi i j).trans (hj i j).symm)
  refine ⟨f,hf,fun i j => ?_⟩
  have ho : (p ⁻¹ᵁ W i j).ι ≫ f = chartMap p (hw i j) (t i j) := by
    rw [← hi,← hf',← Category.assoc,Scheme.homOfLE_ι]
    rfl
  obtain ⟨hle,heq⟩ := chartMap_app (hw i j) ho
  exact ⟨hle,(DFunLike.congr_fun (congrArg CommRingCat.Hom.hom heq) _).trans
    (ht' i j _ (Set.mem_insert _ _))⟩

end BCHM.Session4.Fibre
end
