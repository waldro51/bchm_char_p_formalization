module

public import BCHM.Session4.FibreTwist
public import BCHM.Session4.ClearLine
public import BCHM.Session4.Nilpotent
import Mathlib.AlgebraicGeometry.Fiber
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Move generating sections from a closed fibre to a field extension
of the requested fibre, retaining the scheme structures. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.Session4.Fibre
open BPF
variable {k : Type u} [Field k] {S B T : Scheme.{u}} {π : S ⟶ B} {p f : T ⟶ S}
    {U : B.Opens} {L : Line S} {n : ℕ}

theorem chartCover (L : Line S) (O : S.Opens) (ho : IsCompact (O : Set S)) :
    ∃ (ι : Type u) (_ : Fintype ι) (A : ι → S.Opens) (a : ι → L.I),
      (∀ i, IsAffineOpen (A i)) ∧ (∀ i, A i ≤ O) ∧ (∀ i, A i ≤ L.V (a i)) ∧ O ≤ iSup A := by
  have h (x : O) : ∃ (A : S.Opens) (i : L.I), IsAffineOpen A ∧ A ≤ O ∧ A ≤ L.V i ∧ x.val ∈ A := by
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (show x.val ∈ iSup L.V from L.cover.symm ▸ Opens.mem_top _)
    obtain ⟨A,ha,hx,hle⟩ := exists_isAffineOpen_mem_and_subset
      (show x.val ∈ O ⊓ L.V i from ⟨x.property,hi⟩)
    exact ⟨A,i,ha,hle.trans inf_le_left,hle.trans inf_le_right,hx⟩
  choose A a ha hO hL hx using h
  obtain ⟨I,hI⟩ := ho.elim_finite_subcover (fun x => (A x : Set S)) (fun x => (A x).isOpen)
    (fun y hy => Set.mem_iUnion.mpr ⟨⟨y,hy⟩,hx _⟩)
  refine ⟨I,inferInstance,fun i => A i.val,fun i => a i.val,fun i => ha _,fun i => hO _,
    fun i => hL _,fun y hy => ?_⟩
  obtain ⟨i,hi,hy'⟩ := Set.mem_iUnion₂.mp (hI hy)
  exact Opens.mem_iSup.mpr ⟨⟨i,hi⟩,hy'⟩

theorem transfer {ι : Type u} (A : ι → T.Opens) (a : ι → L.I)
    (hc : ∀ y, ∃ i, y ∈ A i)
    (hp : ∀ i, A i ≤ p ⁻¹ᵁ L.V (a i)) (hf : ∀ i, A i ≤ f ⁻¹ᵁ L.V (a i))
    (he : ∀ i j y, ∀ hi : y ∈ A i, ∀ hj : y ∈ A j,
      L.ratio f (a i) (a j) y (hf i hi) (hf j hj) = L.ratio p (a i) (a j) y (hp i hi) (hp j hj))
    (h : Generates L f n ⊤) : Generates L p n ⊤ := by
  intro x _
  obtain ⟨s,hs,j,hj,hu⟩ := h x trivial
  obtain ⟨i₀,h₀⟩ := hc x
  let le (i) : A i ≤ L.frame f ⊤ (a i) := le_inf le_top (hf i)
  let t (i) := T.presheaf.map (homOfLE (le i)).op (s (a i))
  have ht (i) (y : T) (hy : y ∈ A i) :
      T.presheaf.germ (A i) y hy (t i) = T.presheaf.germ (L.frame f ⊤ (a i)) y (le i hy) (s (a i)) :=
    T.presheaf.germ_res_apply _ _ _ _
  refine Line.generator_refinement (L:=L) (g:=p) (O:=⊤) (n:=n) a A
    (fun i => le_inf le_top (hp i)) (fun y _ => hc y) t ?_ i₀ h₀ ?_
  · intro i j y hi hj
    rw [ht,ht,← he i j y hi hj]
    exact hs (a i) (a j) y trivial (hf i hi) (hf j hj)
  · erw [ht i₀ x h₀,hs (a i₀) j x trivial (hf i₀ h₀) hj.2]
    exact ((L.ratio_unit f (a i₀) j x (hf i₀ h₀) hj.2).pow n).mul hu

theorem transition {A : S.Opens} {i j : L.I} (hA : A ≤ L.V i ⊓ L.V j)
    (h : p ⁻¹ᵁ A ≤ f ⁻¹ᵁ A)
    (he : f.appLE A _ h (S.presheaf.map (homOfLE hA).op (L.u i j).val) =
      p.app A (S.presheaf.map (homOfLE hA).op (L.u i j).val))
    (x : T) (hx : p x ∈ A) :
    L.ratio f i j x (hA (h hx)).1 (hA (h hx)).2 = L.ratio p i j x (hA hx).1 (hA hx).2 := by
  have hh := congrArg (T.presheaf.germ (p ⁻¹ᵁ A) x hx) he
  unfold Scheme.Hom.appLE at hh
  erw [CommRingCat.comp_apply,TopCat.Presheaf.germ_res_apply,
    ← Scheme.Hom.germ_stalkMap_apply,← Scheme.Hom.germ_stalkMap_apply,
    TopCat.Presheaf.germ_res_apply,TopCat.Presheaf.germ_res_apply] at hh
  exact hh

theorem closedGenerates {F : Type u} [Field F] (t : Spec (.of F) ⟶ B)
    (ht : IsClosed ({t (closedPoint F)} : Set B))
    (q : T ⟶ Spec (.of F)) (hf : f ≫ π = q ≫ t)
    (h : ∀ y : B, IsClosed ({y} : Set B) → Fibrewise π L y) :
    ∃ n : ℕ, 0 < n ∧ Generates L f n ⊤ := by
  let y := t (closedPoint F)
  let i := Spec.map (Scheme.descResidueField (Scheme.stalkClosedPointTo t))
  have hi : i ≫ B.fromSpecResidueField y = t :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField F B t
  let u : T ⟶ π.fiber y := pullback.lift f (q ≫ i) (by rw [Category.assoc,hi,hf])
  obtain ⟨n,hn,hg⟩ := h y ht
  have hh := hg.pullTop u
  rw [show u ≫ π.fiberι y = f from pullback.lift_fst ..] at hh
  exact ⟨n,hn,hh⟩

set_option maxHeartbeats 1500000 in
theorem overExtension [IsAlgClosed k] [Uncountable k] (b : B ⟶ Spec (.of k)) [LocallyOfFiniteType b]
    (π : S ⟶ B) [IsProper π] (L : Line S)
    (h : ∀ y : B, IsClosed ({y} : Set B) → Fibrewise π L y) (y : B) :
    ∃ (F : Type u) (_ : Field F) (e : B.residueField y ⟶ CommRingCat.of F)
      (n : ℕ), 0 < n ∧ Generates L (pullback.fst (π.fiberToSpecResidueField y)
        (Spec.map e) ≫ π.fiberι y) n ⊤ := by
  obtain ⟨U,hU,hy,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top y)
  obtain ⟨ι,_,A,a,ha,le,hL,hc⟩ := chartCover L (π ⁻¹ᵁ U) (π.isCompact_preimage hU.isCompact)
  let hl (i j) : A i ⊓ A j ≤ L.V (a i) ⊓ L.V (a j) := inf_le_inf (hL i) (hL j)
  let r (i j) := S.presheaf.map (homOfLE (hl i j)).op (L.u (a i) (a j)).val
  obtain ⟨Z,hZ,hd⟩ := controlDiagram b π hU A ha le hc r
  obtain ⟨F,_,e,c,g,he,hg,hcg⟩ := comparePoint b hU y hy Z hZ
  let v := π.fiberToSpecResidueField y
  let T := pullback v (Spec.map e)
  let p : T ⟶ S := pullback.fst _ _ ≫ π.fiberι y
  let q : T ⟶ Spec (.of F) := pullback.snd _ _
  have hp : p ≫ π = q ≫ Spec.map c ≫ hU.fromSpec := by
    unfold p q
    rw [Category.assoc,Scheme.Hom.fiber_fac,he,← Category.assoc,← Category.assoc,pullback.condition]
  obtain ⟨f,hf,ht⟩ := hd c g hcg p q hp
  obtain ⟨n,hn,hgen⟩ := closedGenerates (Spec.map g ≫ hU.fromSpec) hg q hf h
  choose hw hr using ht
  refine ⟨F,inferInstance,e,n,hn,transfer (p:=p) (f:=f) (fun i => p ⁻¹ᵁ A i) a ?_
    (fun i _ hx => hL i hx) ?_ ?_ hgen⟩
  · intro x
    have hx : π (p x) ∈ U := by
      change (p ≫ π) x ∈ U
      rw [hp]
      exact hU.range_fromSpec.le ⟨_,rfl⟩
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (hc (show p x ∈ π ⁻¹ᵁ U from hx))
    exact ⟨i,hi⟩
  · exact fun i _ hx => hL i (hw i i (show _ ∈ p ⁻¹ᵁ (A i ⊓ A i) from ⟨hx,hx⟩)).1
  · exact fun i j x hx hx' => transition (L:=L) (hl i j) (hw i j) (hr i j) x ⟨hx,hx'⟩

end BCHM.Session4.Fibre
end
