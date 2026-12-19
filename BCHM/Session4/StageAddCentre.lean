module

public import BCHM.Session4.InductionBound
public import BCHM.Session4.StageThresholdModel
public import BCHM.Session4.FaceSupport
public import BCHM.Session4.FaceSmall
public import BCHM.Session4.FaceInputs
import BCHM.Session4.DirGeneric
import BCHM.Session5.DesNef
import BCHM.Session5.Vertices
import BCHM.Session4.StageSmall
import BCHM.Session4.StageDescend
import BCHM.Session4.StageRestrict

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
open Session1 Session4 Session5
variable {k : Type u} [Field k] [IsAlgClosed k] {X U : Variety k} {π : X.S ⟶ U.S}
    {K Δ L J : Divisor X} {p d : ℕ} [InductionBound.{u} p] [CharP k p]

set_option maxHeartbeats 1800000 in
theorem addCentreOfFloor (hp : p.Prime)
    (glue : ∀ {Y : Variety k} {q : Y.S ⟶ U.S} {K B C M : Divisor Y},
      InScope p Y → topologicalKrullDim Y.S ≤ d → ProjectiveOver q →
      QFactorial Y → Dlt K B → RationalDiv B → HasAmplePart q B →
      QCartier M → Nef q M → 0 ≤ C → QCartier C →
      ∀ b : ℚ, 0 < b → QRel q (K+B) ((b:ℝ) • M - C) →
      ∀ V : Prime Y, B V = 1 → (∀ Q, Q ≠ V → (B Q = 1 ↔ C Q ≠ 0)) →
      C V = 0 → SemiOn q M (support C) → SemiOn q M (FloorLocus B))
    (hd : InScope p X) (hle : topologicalKrullDim X.S ≤ d)
    (m : ℚ) (h : RestrictionData π K Δ L J m)
    (T : Thresholds K Δ L J π) (E : Prime T.W) (he : E ∈ T.E) (hv : 0 < T.v E)
    (hs : SemiOn π L (T.before (T.level E))) :
    SemiOn π L (T.before (T.level E) ∪ T.w.f '' E.locus) := by
  obtain ⟨_,hc,_,hk,_,hL,hn,_⟩ := h.1
  have hx := hk.1.1
  let Z := T.before (T.level E)
  have hz : IsClosed Z := by
    obtain ⟨_,_,_,i,_,_,_,_,hi,_⟩ := hs
    change IsClosed (T.before (T.level E))
    rw [← hi]
    exact i.isClosedMap.isClosed_range
  have : IsProper T.w.f := isProper_of_isProjectiveMorphism _ T.w.projective.1
  have hE : T.w.f '' E.locus = closure {T.w.f E.val} :=
    Directed.image_closure _ T.w.f.isClosedMap _
  by_cases hnew : T.w.f E.val ∈ Z
  · rwa [Set.union_eq_self_of_subset_right (show T.w.f '' E.locus ⊆ Z by
      rw [hE]; exact closure_minimal (Set.singleton_subset_iff.mpr hnew) hz)]
  obtain ⟨Y,g,V,K',B,C,M,hY,hB,hBr,_,hBa,hM,hV,hC,hCq,_,hrel,hSat,hFl,
    _,hpre,hBV,hunit,b,hb,hbe⟩ := thresholdModelData hp hd m h T E he hv hnew
  have hy := hB.1.2.1.1
  have : IsProper g.f := isProper_of_isProjectiveMorphism _ g.projective.1
  have hg := NV.contractionOfModification g hx
  have hproj : ProjectiveOver (g.f ≫ π) :=
    ⟨IsProjectiveMorphism.comp g.projective.1 hc.1.1,
      by rw [Category.assoc,hc.1.2,g.projective.2]⟩
  have hmq := qCartierOfPull g hx hy hL hM
  have hmn : Nef (g.f ≫ π) M :=
    NV.nefAlong g hx hy _ hproj π hc.1 (𝟙 _) (Category.comp_id _) hn hM
  have hvc : C V = 0 := by
    by_contra hv'
    have hmem : V.val ∈ support C := Set.mem_iUnion₂.mpr
      ⟨V,Finsupp.mem_support_iff.mpr hv',subset_closure rfl⟩
    rw [hSat,Set.mem_preimage,hV] at hmem
    exact hnew hmem
  have hsC := Face.semiOnPull g hx hy hM (isClosedDivisorSupport C) hSat.le hs
  have hdim := dimensionOfModification g
  rw [hbe] at hrel
  have hsF := glue ⟨hd.1,by rw [hdim]; exact hd.2⟩ (by rwa [hdim]) hproj hY hB hBr hBa
    hmq hmn hC hCq b hb hrel V hBV hunit hvc hsC
  have heq : g.f '' FloorLocus B = Z ∪ T.w.f '' E.locus := by
    rw [hFl,hSat,Set.image_union,Set.image_preimage_eq _ hg.2.2.1,
      Set.union_comm,hE,Prime.locus,Directed.image_closure _ g.f.isClosedMap,hV]
  have hq : QPull g.f M L := by
    obtain ⟨a,ha,hL'⟩ := hL
    refine ⟨a,a • M,ha,restrictsCartierOfPull g hx hy hL' ?_,1,one_ne_zero,?_⟩
    · simpa only [Nat.cast_smul_eq_nsmul ℝ] using pullsSmul g hM (a:ℝ)
    · simp [ord,Scheme.ord_one]
  rw [← show g.f '' FloorLocus B = T.before (T.level E) ∪ T.w.f '' E.locus from heq]
  have hclosed : IsClosed (g.f '' FloorLocus B) := by
    obtain ⟨_,_,_,i,_,_,_,_,hi,_⟩ := hsF
    exact g.f.isClosedMap _ (by rw [← hi]; exact i.isClosedMap.isClosed_range)
  exact semiOnDescends hp hy hc.1 _ hg rfl hq _ _ hclosed hpre.le hsF

end BCHM.BPF
end
