module

public import BCHM.Session2.WallAffine
public import BCHM.Session2.WallMatch
import BCHM.Session5.IncidenceOpen
import BCHM.Session4.FibreDimensions
import BCHM.Session4.ExDimension
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport

/-! Prime correspondence on the affine chart, expressed back on the initial
modification. Exactly the two adjacent labels survive the restriction. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart
open WallStart
variable {k : Type u} [Field k] {X W Y : Variety k} {D : TwoFloors X W} {C : Crossing D}
  {m : ℕ} {F : Fan m} {i : Fin m} {R T : FanModel F W}

def Kept (R : FanModel F W) (i : Fin m) (P : Prime R.Y) : Prop :=
  ∀ j, R.E j = P → j = i.castSucc ∨ j = i.succ

theorem Datum.kept_iff [IsAlgClosed k] (A : Datum T i) (hy : IsNormal T.Y.S) (P : Prime T.Y) :
    Kept T i P ↔ A.g.f P.val ∈ A.chart := by
  change Kept T i P ↔ P.val ∉ A.g.f ⁻¹' support A.M
  rw [← A.supportPull hy,support_iff]
  have hi : i.castSucc.val = i.val := rfl
  have hi' : i.succ.val = i.val + 1 := rfl
  constructor
  · rintro hk ⟨j,hj,h⟩
    have hle := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr h)
    have hlt := lt_of_le_not_ge hle (fun hge => by
      have := hk j (Subtype.ext ((Scheme.le_iff_specializes.mp hle).antisymm
        (Scheme.le_iff_specializes.mp hge)).eq)
      omega)
    have := Order.coheight_add_one_le hlt
    rw [P.property,(T.E j).property] at this
    norm_num at this
  intro hn j he
  by_contra h
  exact hn ⟨j,by omega,by rw [he]; exact subset_closure rfl⟩

theorem kept_iff [IsAlgClosed k] (A : WallMap T i) (hy : IsNormal T.Y.S) (P : Prime T.Y) :
    Kept T i P ↔ A.g.f P.val ∈ chart A :=
  (datum A).kept_iff hy P

theorem kept_match {P : Prime R.Y} {Q : Prime T.Y} (h : Match R T P Q) :
    Kept R i P ↔ Kept T i Q := by simp only [Kept,h.labels]

structure View (R : FanModel F W) (i : Fin m) (Y : Variety k) where
  affine : IsAffine Y.S
  normal : IsNormal Y.S
  dimension : topologicalKrullDim W.S = topologicalKrullDim Y.S
  π : Y.S ⟶ W.S
  overBase : π ≫ W.toSpec = Y.toSpec
  field : W.F ≃+* Y.F
  acts : ∀ a : Γ(W.S,⊤), field (W.S.germToFunctionField ⊤ a) =
    Y.S.germToFunctionField ⊤ (π.app ⊤ a)
  E : Prime Y
  N : Prime Y
  neq : E ≠ N
  forth : ∀ P : Prime R.Y, Kept R i P → ∃ Q : Prime Y,
    (R.E i.castSucc = P ↔ E = Q) ∧ (R.E i.succ = P ↔ N = Q) ∧
      R.f.f P.val = π Q.val ∧ ∀ f : W.F, ord P (R.f.pull f) = ord Q (field f)
  back : ∀ Q : Prime Y, ∃ P : Prime R.Y, Kept R i P ∧
    (R.E i.castSucc = P ↔ E = Q) ∧ (R.E i.succ = P ↔ N = Q) ∧
      R.f.f P.val = π Q.val ∧ ∀ f : W.F, ord P (R.f.pull f) = ord Q (field f)

theorem Datum.view [IsAlgClosed k] [IsAffine W.S] (A : Datum T i) (hy : IsNormal T.Y.S)
    (h : Tracks R T) : ∃ (Y : Variety k) (j : Y.S ⟶ A.V.S) (B : View R i Y),
      IsOpenImmersion j ∧ j ≫ A.V.toSpec = Y.toSpec ∧
      Set.range j = (A.chart : Set A.V.S) ∧ j B.E.val = A.g.f (T.E i.castSucc).val ∧
      j B.N.val = A.g.f (T.E i.succ).val := by
  have he := A.contains hy i.castSucc (.inl rfl)
  have hn := A.contains hy i.succ (.inr rfl)
  let Y := NR.openPart A.V (A.chart) ⟨_,he⟩
  have : AlgebraicGeometry.IsIntegral Y.S := Y.integral
  have : IsLocallyNoetherian Y.S := Y.noetherian
  let j : Y.S ⟶ A.V.S := (A.chart).ι
  have hj : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (A.chart).ι)
  have : Nonempty Y.S := ⟨⟨_,he⟩⟩
  have : IsDominant j := ⟨j.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty j)⟩
  have hv := A.proper.2.1.2.1
  let E : Prime Y := ⟨⟨_,he⟩,(coheight_eq_of_isOpenImmersion (f := j)).symm.trans (A.proper.1 (T.E i.castSucc))⟩
  let N : Prime Y := ⟨⟨_,hn⟩,(coheight_eq_of_isOpenImmersion (f := j)).symm.trans (A.proper.1 (T.E i.succ))⟩
  let φ := A.v.pull.trans (functionFieldEquiv_openImmersion j)
  let π := j ≫ A.v.f
  have he' : j E.val = A.g.f (T.E i.castSucc).val := rfl
  have hn' : j N.val = A.g.f (T.E i.succ).val := rfl
  have hnq : E ≠ N := by
    intro e
    have hq : T.E i.castSucc = T.E i.succ :=
      (A.g.primeOver hv ⟨_,A.proper.1 (T.E i.succ)⟩).unique (by rw [← he',e,hn']) rfl
    exact (show i.castSucc < i.succ from Nat.lt_succ_self _).ne (T.distinct hq)
  have hc (P : Prime R.Y) (Q : Prime T.Y) (U : Prime Y) (hm : Match R T P Q)
      (hq : A.g.f Q.val = j U.val) :
      (R.E i.castSucc = P ↔ E = U) ∧ (R.E i.succ = P ↔ N = U) ∧
        R.f.f P.val = π U.val ∧ ∀ f : W.F, ord P (R.f.pull f) = ord U (φ f) := by
    have hh (l) (Z : Prime Y) (he : j Z.val = A.g.f (T.E l).val) :
        R.E l = P ↔ Z = U := by
      rw [hm.labels]
      exact ⟨fun e => Subtype.ext (j.isOpenEmbedding.injective
        (by rw [he,e,hq])),fun e => (A.g.primeOver hv ⟨_,A.proper.1 Q⟩).unique
          (by rw [← he,e,← hq]) rfl⟩
    refine ⟨hh _ E he',hh _ N hn',?_,fun f => ?_⟩
    · rw [hm.center,← A.comm,Scheme.Hom.comp_apply,hq]; rfl
    rw [hm.valuation,← Resolution.pull_comp _ _ _ A.comm,ord,
      Resolution.ord_pull A.g hv Q.val (A.proper.1 Q),hq]
    exact (ord_dominantFunctionFieldMap_of_isOpenImmersion j _ _).symm
  refine ⟨Y,j,⟨A.affine hy,NR.normalOpenPart _ hv _,?_,π,?_,φ,?_,E,N,hnq,?_,?_⟩,hj,rfl,?_,he',hn'⟩
  · have := Session4.finiteTypeStructure A.V
    rw [← Session4.dimensionOfModification A.v]
    exact (topologicalKrullDim_eq_of_isOpen k A.V.S A.V.toSpec _ j.isOpenEmbedding.isOpen_range
      (Set.range_nonempty j)).trans
      j.isOpenEmbedding.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq.symm
  · dsimp [π]; rw [Category.assoc,A.v.projective.2]
  · intro a
    have hv' : A.v.pull (W.S.germToFunctionField ⊤ a) =
        A.V.S.germToFunctionField ⊤ (A.v.f.appTop a) := by
      obtain ⟨z⟩ := (show Nonempty A.V.S from inferInstance)
      rw [← W.S.algebraMap_germ_eq_germToFunctionField (x := A.v.f z) (U := ⊤) trivial,
        ← A.V.S.algebraMap_germ_eq_germToFunctionField (x := z) (U := ⊤) trivial,
        Resolution.stalk_comm]
      exact congrArg (algebraMap _ A.V.S.functionField) (A.v.f.germ_stalkMap_apply ⊤ z trivial a)
    dsimp only [φ,RingEquiv.trans_apply]
    rw [hv']
    have : Nonempty (j ⁻¹ᵁ (⊤ : A.V.S.Opens)) := ⟨⟨E.val, trivial⟩⟩
    have h' := RingHom.congr_fun
      (Stacks.Chow.appLE_germToFunctionField_commutes j ⊤ (j ⁻¹ᵁ ⊤) le_rfl) (A.v.f.app ⊤ a)
    simp only [Scheme.Hom.appLE,homOfLE_refl,op_id,CategoryTheory.Functor.map_id,
      Category.comp_id,RingHom.comp_apply] at h'
    exact h'.symm
  · intro P hp
    obtain ⟨Q,hQ⟩ := h.forth P
    have hh := (A.kept_iff hy Q).mp ((kept_match hQ).mp hp)
    let U : Prime Y := ⟨⟨_,hh⟩,(coheight_eq_of_isOpenImmersion (f := j)).symm.trans (A.proper.1 Q)⟩
    exact ⟨U,hc _ _ _ hQ rfl⟩
  · intro U
    obtain ⟨Q,hQ⟩ := (A.g.primeOver hv
      ⟨j U.val,(coheight_eq_of_isOpenImmersion (f := j)).trans U.property⟩).exists
    change A.g.f Q.val = j U.val at hQ
    obtain ⟨P,hP⟩ := h.back Q
    exact ⟨P,(kept_match hP).mpr ((A.kept_iff hy Q).mpr (by rw [hQ]; exact U.val.property)),
      hc _ _ _ hP hQ⟩
  · exact Subtype.range_val

theorem view [IsAlgClosed k] [IsAffine W.S] (A : WallMap T i) (hy : IsNormal T.Y.S)
    (h : Tracks R T) : ∃ (Y : Variety k) (j : Y.S ⟶ A.V.S) (B : View R i Y),
      IsOpenImmersion j ∧ j ≫ A.V.toSpec = Y.toSpec ∧
      Set.range j = (chart A : Set A.V.S) ∧ j B.E.val = A.g.f (T.E i.castSucc).val ∧
      j B.N.val = A.g.f (T.E i.succ).val :=
  (datum A).view hy h

end BCHM.Comparison.WallChart
end
