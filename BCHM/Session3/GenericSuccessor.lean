module
public import BCHM.Session3.GenericGenerators
import BCHM.GraphsSteps
import BCHM.Session3.CharacterCharts

/-! A horizontal successor tests the algebra over the function field of
the base. Only the last floor order needs to be trivial on the nonzero
elements of the base ring. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.Generic
open Session3.Descent
variable {k : Type u} [Field k] {X W U T : Variety k}

/-- Prescriptions are in the original complement. The ordinary coordinate
ring on the successor contains the old base and its last floor is horizontal. -/
def Successors (A : Subring T.F) (C : Set T.F) : Prop :=
  ∀ F : Finset T.F, (F : Set T.F) ⊆ C →
    ∃ Y : Chart T, (F : Set T.F) ⊆ Y.A ∧ (A : Set T.F) ⊆ Y.A ∧ TrivialOn A Y.v ∧
      ∃ s ∈ C, s ≠ 0 ∧ s⁻¹ ∈ Y.A ∧ Y.C = Invert C s

theorem Successors.test {A C : Subring T.F}
    (restore : ∀ Y : Chart T, Y.A = {f ∈ Y.C | 0 ≤ Y.v f} ∧ ∃ f ∈ Y.C, Y.v f = -1)
    (h : Successors A C) : PoleTest A C := by
  intro F hF
  obtain ⟨Y,h₁,h₂,ht,s,hs,hz,hi,he⟩ := h F hF
  obtain ⟨G,hG⟩ := (chartBase Y).1
  let R := Subring.closure (Set.range (scalar T) ∪ (G : Set T.F))
  have ha : Y.A = (R : Set T.F) := hG
  obtain ⟨hr,f,hf,hv⟩ := restore Y
  rw [ha] at h₁ h₂ hi
  refine ⟨s,R,hs,hz,hi,h₂,h₁,f,he ▸ hf,?_⟩
  rintro ⟨d,hd,hd0,hm⟩
  have hf0 : f ≠ 0 := by rintro rfl; simp [Chart.v,ord,Scheme.ord_zero] at hv
  have hm' : d*f ∈ Y.A := ha.symm ▸ hm
  rw [hr] at hm'
  have hsum : Y.v (d*f) = Y.v d + Y.v f := by
    simp only [Chart.v,map_mul,ord,
      Scheme.ord_mul ((map_ne_zero_iff Y.ι Y.ι.injective).mpr hd0)
        ((map_ne_zero_iff Y.ι Y.ι.injective).mpr hf0),Int.cast_add]
  have hn := hm'.2
  rw [hsum,ht d hd,hv] at hn
  norm_num at hn

theorem not_finite_of_successors
    (a : Modification X W) (hw : IsNormal W.S) (ha : IsAffine W.S)
    (D : Prime W) (A : Subring X.F)
    (restore : ∀ Y : Chart X, Y.A = {f ∈ Y.C | 0 ≤ Y.v f} ∧ ∃ f ∈ Y.C, Y.v f = -1)
    (h : Successors A (Complement a D)) :
    ¬ OverGeneric A (Localized (Complement a D) A) := by
  let j : k →+* X.F := ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ X.toSpec.appTop ≫
    X.S.germToFunctionField ⊤).hom
  obtain ⟨C,hC,_⟩ := complement_charts hw a.pull j (fun t => a.pull_constants t) D
  change (C : Set X.F) = Complement a D at hC
  rw [← hC] at h ⊢
  exact not_finite (h.test restore)

/-- Assemble the generic chart while keeping the original map to the
smooth scheme. All base sections enter through a genuine ring homomorphism. -/
theorem bare_over (a : Modification X W) (ha : IsAffine W.S)
    (g : W.S ⟶ U.S) (hu : IsAffine U.S) (hs : Regular U)
    (hg : g ≫ U.toSpec = W.toSpec)
    (K : Divisor X) (S : Prime X) (h : NegativeFloor a K S 0)
    (hq : ∃ q : ℚ, Slope K S 0 q)
    (D : Prime W) (he : a.f S.val = D.val)
    (hf : (GenericFailures a K S.divisor g).Nonempty)
    (restore : ∀ Y : Chart X, Y.A = {f ∈ Y.C | 0 ≤ Y.v f} ∧ ∃ f ∈ Y.C, Y.v f = -1)
    (step : ∀ A : Subring X.F, BaseCoordinates a g A → Successors A (Complement a D)) :
    ∃ Z : GenericChart k, Z.X = X ∧ Z.U = U := by
  let A := ((coord a.pull).comp g.appTop.hom).range
  have hA : BaseCoordinates a g A := rfl
  have hw := h.2.2.2.2.2.2.1.2.1
  have hn := not_finite_of_successors a hw ha D A restore (step A hA)
  have hd : DenseRange g := by
    obtain ⟨w,hw',_⟩ := hf
    intro y
    exact closure_mono (show {genericPoint U.S} ⊆ Set.range g from
      Set.singleton_subset_iff.mpr ⟨w,hw'⟩)
      (specializes_iff_mem_closure.mp (genericPoint_specializes y))
  exact ⟨⟨X,W,U,ha,hu,hs,a,g,hg,hd,K,S,h,hq,D,he,A,hA,hn,hf⟩,rfl,rfl⟩

end BCHM.Graphs.Generic
end
