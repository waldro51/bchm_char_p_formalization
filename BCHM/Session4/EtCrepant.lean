module

public import BCHM.Session4.EtSNC
public import BCHM.Session4.FibreDimensions
public import BCHM.Session3.ValEtale
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import BCHM.Session2.ResolutionGraph
import BCHM.Session2.ResolutionLocus
import StacksFrontier.AlgebraicGeometry.Descent.LocalProperties.RegularGerm
import StacksFrontier.AlgebraicGeometry.Descent.Germs.EtaleStalkDimension
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
universe u

namespace BCHM.Session4.EtaleChange

open BCHM.Graphs BCHM.NV.ScalarExtension
variable {k : Type u} [Field k] {X W Y Z : Variety k}

private lemma pullback_iso {M : Scheme.{u}} {a : W.S ⟶ X.S}
    {b : M ⟶ Y.S} {φ : Y.S ⟶ X.S} {ψ : M ⟶ W.S}
    (h : IsPullback b ψ φ a) (V : X.S.Opens) (hi : IsIso (a ∣_ V)) :
    IsIso (b ∣_ (φ ⁻¹ᵁ V)) := by
  have hs : IsPullback (b ∣_ (φ ⁻¹ᵁ V))
      ((M.isoOfEq (U := b ⁻¹ᵁ (φ ⁻¹ᵁ V)) (V := ψ ⁻¹ᵁ (a ⁻¹ᵁ V)) (by
        congrm $(h.toCommSq.w) ⁻¹ᵁ V)).hom ≫ ψ ∣_ (a ⁻¹ᵁ V))
      (φ ∣_ V) (a ∣_ V) := by
    rw [← (isPullback_morphismRestrict a V).paste_vert_iff]
    · simp only [Category.assoc,morphismRestrict_ι,Scheme.isoOfEq_hom_ι_assoc]
      exact (isPullback_morphismRestrict b (φ ⁻¹ᵁ V)).paste_vert h
    · rw [← cancel_mono V.ι]
      simp [morphismRestrict_ι_assoc,h.toCommSq.w]
  exact MorphismProperty.of_isPullback (P := MorphismProperty.isomorphisms Scheme) hs.flip hi

/-- The regular modification obtained by étale base change.
This is the construction in `Graphs.etale_model`, retaining its pullback square. -/
theorem baseChangeModification [PerfectField k] (a : Modification W X) (hw : Regular W)
    (φ : Y.S ⟶ X.S) [Etale φ] (hφ : φ ≫ X.toSpec = Y.toSpec) :
    ∃ (Z : Variety k) (b : Modification Z Y) (ψ : Z.S ⟶ W.S) (_ : Etale ψ),
      Regular Z ∧ ψ ≫ W.toSpec = Z.toSpec ∧ IsPullback b.f ψ φ a.f := by
  let M := pullback a.f φ
  let ψ : M ⟶ W.S := pullback.fst a.f φ
  let b : M ⟶ Y.S := pullback.snd a.f φ
  have hs : IsPullback b ψ φ a.f := (IsPullback.of_hasPullback a.f φ).flip
  have he : ψ ≫ a.f = b ≫ φ := hs.w.symm
  have hp : IsProjectiveMorphism b := IsProjectiveMorphism.baseChange a.projective.1 φ
  have := isProper_of_isProjectiveMorphism _ hp
  have := LocallyOfFiniteType.isLocallyNoetherian b
  have hcomp : ψ ≫ W.toSpec = b ≫ Y.toSpec := by
    rw [← a.projective.2,← Category.assoc,he,Category.assoc,hφ]
  have hreg (x : M) := (isRegularLocalRing_stalk_iff_of_etale ψ x).mpr (hw (ψ x))
  have : AlgebraicGeometry.IsReduced M := by
    have : ∀ x : M, _root_.IsReduced (M.presheaf.stalk x) := fun x => by
      have := hreg x
      have := IsRegularLocalRing.isDomain (M.presheaf.stalk x)
      exact inferInstanceAs (_root_.IsReduced (M.presheaf.stalk x))
    exact isReduced_of_isReduced_stalk _
  obtain ⟨V,hV,hiso⟩ := Resolution.iso_generic a
  let U := φ ⁻¹ᵁ V
  have hi : IsIso (b ∣_ U) := pullback_iso hs V hiso
  have hv : genericPoint Y.S ∈ U := by
    obtain ⟨f,hf⟩ := LocalChart.induced_etale (Y := Y) (X := X) φ
    change φ (genericPoint Y.S) ∈ V
    rwa [hf.generic]
  have : Nonempty U := ⟨⟨_,hv⟩⟩
  have hd : Dense (↑(b ⁻¹ᵁ U) : Set M) := by
    have hd' : Dense (↑(a.f ⁻¹ᵁ V) : Set W.S) := by
      apply IsOpen.dense (a.f ⁻¹ᵁ V).isOpen
      exact ⟨genericPoint W.S,by
        change a.f (genericPoint W.S) ∈ V
        rw [show a.f (genericPoint W.S) = genericPoint X.S from
          (show InducedField a.f a.pull.toRingHom from a.generic).generic]
        exact hV⟩
    have h' := hd'.preimage ψ.isOpenMap
    change Dense ((ψ ≫ a.f) ⁻¹' (V : Set X.S)) at h'
    rw [he] at h'
    exact h'
  have : IrreducibleSpace M := by
    have hirr : IrreducibleSpace (b ⁻¹ᵁ U).toScheme := (b ∣_ U).homeomorph.irreducibleSpace_iff.mpr inferInstance
    apply (irreducibleSpace_def _).mpr
    change IsIrreducible (Set.univ : Set M)
    rw [← hd.closure_eq,isIrreducible_iff_closure]
    exact isIrreducible_iff_irreducibleSpace.mpr hirr
  have := isIntegral_of_irreducibleSpace_of_isReduced M
  let Z : Variety k := ⟨M,b ≫ Y.toSpec,Resolution.quasiProjective_comp (X := Y) b hp⟩
  have hb : IsBirational b := by
    apply isBirational_of_isIso_morphismRestrict b U hi
    · intro x hx
      rw [genericPoints_eq_singleton, Set.mem_singleton_iff] at hx
      subst x
      obtain ⟨z,hz⟩ := hd.nonempty
      exact (genericPoint_specializes z).mem_open (b ⁻¹ᵁ U).isOpen hz
    · intro x hx
      rw [genericPoints_eq_singleton, Set.mem_singleton_iff] at hx
      exact hx.symm ▸ hv
  obtain ⟨c,hc⟩ := Resolution.modification_of_birational (T := Z) (X := Y) b ⟨hp,rfl⟩ hb
  refine ⟨Z,c,ψ,inferInstance,hreg,hcomp,?_⟩
  rw [hc]
  exact hs

/-- The equality of stalk dimensions implies equality of the dimensions
of the varieties by choosing a closed point and its closed image. -/
theorem dimension [IsAlgClosed k] (f : Y.S ⟶ X.S) [Etale f]
    (hf : f ≫ X.toSpec = Y.toSpec) : topologicalKrullDim Y.S = topologicalKrullDim X.S := by
  have := X.locallyFiniteType
  have := Y.locallyFiniteType
  have := LocallyOfFiniteType.jacobsonSpace Y.toSpec
  obtain ⟨y,_,hycl⟩ := nonempty_inter_closedPoints (Z := (Set.univ : Set Y.S))
    ⟨genericPoint Y.S,Set.mem_univ _⟩ isClosed_univ.isLocallyClosed
  let a := pointOfClosedPoint Y.toSpec y hycl
  have ha : (a ≫ f) ≫ X.toSpec = 𝟙 _ := by
    rw [Category.assoc,hf]
    exact pointOfClosedPoint_comp Y.toSpec y hycl
  have hxcl := (pointEquivClosedPoint X.toSpec ⟨a ≫ f,ha⟩).property
  have hx : IsClosed ({f y} : Set X.S) := by
    let ξ : Spec (CommRingCat.of k) := IsLocalRing.closedPoint k
    change IsClosed ({(a ≫ f) ξ} : Set X.S) at hxcl
    have haY : a ξ = y := pointOfClosedPoint_apply Y.toSpec y hycl ξ
    have he : (a ≫ f) ξ = f y :=
      (Scheme.Hom.comp_apply a f ξ).trans (congrArg f haY)
    rw [he] at hxcl
    exact hxcl
  have hdimX : topologicalKrullDim (closure ({f y} : Set X.S)) = 0 := by
    rw [hx.closure_eq]
    exact topologicalKrullDim_eq_zero_of_subsingleton
  have hdimY : topologicalKrullDim (closure ({y} : Set Y.S)) = 0 := by
    rw [hycl.closure_eq]
    exact topologicalKrullDim_eq_zero_of_subsingleton
  rw [Session4.dimensionAt X (f y),Session4.dimensionAt Y y,hdimX,hdimY,coheight f y]

variable {f : Y.S ⟶ X.S} [Etale f] {g : Z.S ⟶ W.S} [Etale g]
  {a : Modification W X} {b : Modification Z Y}
  {T : Divisor X →ₗ[ℝ] Divisor Y} {U : Divisor W →ₗ[ℝ] Divisor Z}
  {τ : X.F →+* Y.F} {σ : W.F →+* Z.F}

theorem push (h : g ≫ a.f = b.f ≫ f)
    (hT : ExtendsDivisor f T) (hU : ExtendsDivisor g U)
    {D : Divisor X} {G : Divisor W} (hG : PushesTo a G D) :
    PushesTo b (U G) (T D) := by
  intro P E hE
  let Q : Prime X := ⟨f P.val,(coheight f P.val).symm.trans P.property⟩
  let F : Prime W := ⟨g E.val,(coheight g E.val).symm.trans E.property⟩
  have hs : a.f F.val = Q.val := by
    change (g ≫ a.f) E.val = _
    rw [h,Scheme.Hom.comp_apply,hE] <;> rfl
  rw [hT.prime D P Q rfl,hU.prime G E F rfl,hG Q F hs]

theorem localFormula (hT : ExtendsDivisor f T) (hτ : InducedField f τ)
    (hx : IsNormal X.S) (hy : IsNormal Y.S)
    {D : Divisor X} {V : X.S.Opens} {r : ℕ} (c : Fin r → ℝ)
    (s : Fin r → X.F) (hs : ∀ i, s i ≠ 0)
    (hd : ∀ P : Prime X, P.val ∈ V → D P = ∑ i, c i * (ord P (s i) : ℝ))
    (Q : Prime Y) (hq : f Q.val ∈ V) :
    T D Q = ∑ i, c i * (ord Q (τ (s i)) : ℝ) := by
  let P : Prime X := ⟨f Q.val,(coheight f Q.val).symm.trans Q.property⟩
  rw [hT.prime D Q P rfl,hd P hq]
  exact Finset.sum_congr rfl fun i _ => by
    rw [primeOrder hx hy hτ (unramifiedPrime f hx hy) Q P.property _ (hs i)] <;> rfl

theorem pullback (h : g ≫ a.f = b.f ≫ f)
    (hT : ExtendsDivisor f T) (hU : ExtendsDivisor g U)
    (hτ : InducedField f τ) (hσ : InducedField g σ)
    (hx : IsNormal X.S) (hy : IsNormal Y.S) (hw : IsNormal W.S) (hz : IsNormal Z.S)
    {D : Divisor X} {G : Divisor W} (hd : RCartier D) (hg : PullsTo a D G) :
    PullsTo b (T D) (U G) := by
  intro E
  obtain ⟨V,r,c,s,hv,hs,he⟩ := hd.localData (a.f (g E.val))
  have hp : f (b.f E.val) ∈ V := by
    change (b.f ≫ f) E.val ∈ V
    rw [← h]
    exact hv
  have he' (P : Prime W) (hP : P.val ∈ a.f ⁻¹ᵁ V) :
      G P = ∑ i, c i * (ord P (a.pull (s i)) : ℝ) :=
    (hg P).unique ⟨V,r,c,s,hP,hs,he,rfl⟩ hx
  refine ⟨f ⁻¹ᵁ V,r,c,fun i => τ (s i),hp,fun i => (map_ne_zero _).mpr (hs i),
    localFormula hT hτ hx hy c s hs he,?_⟩
  rw [localFormula hU hσ hw hz c (fun i => a.pull (s i))
    (fun i => (map_ne_zero _).mpr (hs i)) he' E hv]
  exact Finset.sum_congr rfl fun i _ => by rw [InducedField.square hτ hσ a b h]

end BCHM.Session4.EtaleChange
end
