module

public import BCHM.BasePointFreeStages
public import BCHM.Session4.StageFlatInitial
public import BCHM.Session4.StageFlatAssemble
public import BCHM.Session4.StagePoint
import BCHM.Session4.Stein
import BCHM.Session2.ResolutionLocus
import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.DenseFlatLocus

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BPF
open Session4
variable {k : Type u} [Field k] [IsAlgClosed k] [Uncountable k]
variable {X U : Variety k} {π : X.S ⟶ U.S}
variable {K Δ L : Divisor X}

private theorem irreducibleOfProperInjectiveImage {S T : Scheme.{u}}
    (f : S ⟶ T) [IsProper f] {A : Set S} (hA : IsClosed A)
    (hi : Set.InjOn f A) (h : IsIrreducible (f '' A)) : IsIrreducible A := by
  obtain ⟨x,hx⟩ := QuasiSober.sober h (f.isClosedMap _ hA)
  obtain ⟨z,hz,rfl⟩ := hx.def.le (subset_closure (Set.mem_singleton x))
  have hz' : closure ({z} : Set S) = A := by
    apply le_antisymm (closure_minimal (Set.singleton_subset_iff.mpr hz) hA)
    intro w hw
    have hfw : f w ∈ closure ({f z} : Set T) := hx.def.symm ▸ ⟨w,hw,rfl⟩
    rw [← Set.image_singleton,f.isClosedMap.closure_image_eq_of_continuous f.continuous] at hfw
    obtain ⟨v,hv,he⟩ := hfw
    have hvc : v ∈ A := closure_minimal (Set.singleton_subset_iff.mpr hz) hA hv
    exact (hi hvc hw he) ▸ hv
  rw [← hz']
  exact isIrreducible_singleton.closure

private theorem equalSteinFibreOfIrreducible {W B S : Variety k}
    (f : W.S ⟶ B.S) (h : W.S ⟶ S.S) (t : S.S ⟶ B.S)
    [AlgebraicGeometry.IsFinite t] (hs : Function.Surjective h)
    (he : h ≫ t = f) (s : S.S)
    (hirr : IsIrreducible (f ⁻¹' {t s})) : h ⁻¹' {s} = f ⁻¹' {t s} := by
  have eq (w : W.S) : t (h w) = f w := congrArg (fun l : W.S ⟶ B.S => l w) he
  apply Set.Subset.antisymm
  · intro w hw
    change h w = s at hw
    change f w = t s
    rw [← eq w,hw]
  · intro w hw
    obtain ⟨z,hz⟩ := hs s
    have hfz : z ∈ f ⁻¹' {t s} := (eq z).symm.trans (congrArg t hz)
    have hsub : h '' (f ⁻¹' {t s}) ⊆ t ⁻¹' {t s} := by
      rintro _ ⟨v,hv,rfl⟩
      exact (eq v).trans hv
    have hdiscr := (t.isDiscrete_preimage_singleton (t s)).mono hsub
    have him := (hirr.image h h.continuous.continuousOn).isPreirreducible
    exact (hdiscr.subsingleton_of_isPreirreducible him ⟨w,hw,rfl⟩ ⟨z,hfz,rfl⟩).trans hz

private theorem fibreBoundOfFactor {W B S : Variety k} (f : W.S ⟶ B.S)
    (h : W.S ⟶ S.S) (t : S.S ⟶ B.S) (he : h ≫ t = f) (n : ℕ)
    (hn : ∀ y, topologicalKrullDim (f.fiber y) ≤ n) :
    ∀ s, topologicalKrullDim (h.fiber s) ≤ n := by
  intro s
  have hsub : (h ⁻¹' {s} : Set W.S) ⊆ f ⁻¹' {t s} := by
    intro w hw
    change f w = t s
    rw [← he,Scheme.Hom.comp_apply,show h w = s from hw]
  rw [(h.fiberHomeo s).isHomeomorph.topologicalKrullDim_eq]
  exact (topologicalKrullDim_le_of_subset hsub).trans (by
    rw [← (f.fiberHomeo (t s)).isHomeomorph.topologicalKrullDim_eq]
    exact hn _)

private theorem flatAtSubopen {W Y : Variety k} {f : W.S ⟶ Y.S} {U V : Y.S.Opens}
    (h : Flat (f ∣_ V)) (hle : U ≤ V) : Flat (f ∣_ U) := by
  have hs : IsPullback (f ∣_ U) (W.S.homOfLE (f.preimage_mono hle))
      (Y.S.homOfLE hle) (f ∣_ V) := by
    refine .of_bot ?_ ?_ (isPullback_morphismRestrict f V)
    · rw [Scheme.homOfLE_ι,Scheme.homOfLE_ι]
      exact isPullback_morphismRestrict _ _
    · apply (cancel_mono V.ι).mp
      rw [Category.assoc,Category.assoc,Scheme.homOfLE_ι,morphismRestrict_ι,
        morphismRestrict_ι,← Category.assoc,Scheme.homOfLE_ι]
  exact MorphismProperty.of_isPullback hs.flip h

private theorem genericAffineFlat {W Y : Variety k} (g : W.S ⟶ Y.S)
    (h : ProjectiveOver g) (U : Y.S.Opens) (hη : genericPoint Y.S ∈ U) :
    ∃ A : Y.S.affineOpens, A.1 ≤ U ∧ genericPoint Y.S ∈ A.1 ∧ Flat (g ∣_ A.1) := by
  have := isProper_of_isProjectiveMorphism _ h.1
  obtain ⟨V,hV,hflat,_⟩ := exists_dense_open_flat_finitePresentation_structureSheaf g
  have hVη : genericPoint Y.S ∈ V := by
    have hne : (V : Set Y.S).Nonempty := hV.nonempty
    obtain ⟨x,hx⟩ := hne
    exact (genericPoint_specializes x).mem_open V.isOpen hx
  obtain ⟨A,hA,hηA,hle⟩ := exists_isAffineOpen_mem_and_subset
    (show genericPoint Y.S ∈ U ⊓ V from ⟨hη,hVη⟩)
  have hVflat : Flat (g ∣_ V) := by simpa only [Scheme.Hom.resLE_eq_morphismRestrict] using hflat
  exact ⟨⟨A,hA⟩,hle.trans inf_le_left,hηA,flatAtSubopen hVflat (hle.trans inf_le_right)⟩

set_option maxHeartbeats 2800000 in
theorem flattenReductionProof {p : ℕ} [CharP k p] (hp : p.Prime)
    (h : ReducedSetting π K Δ L) (hu : PointBase U)
    (hn : ¬ NumEq π L 0) (G : NR.Graph X) (hg : G.Reduction L)
    (hmain : ∀ V : G.Y.S.Opens, genericPoint G.Y.S ∈ V → Flat (G.q ∣_ V) → MainGraphFlattening G V) :
    Nonempty (FlatReduction π L) := by
  have hπ := h.2.1.1
  have hx := h.2.2.2.1.1.1
  have hL := h.2.2.2.2.2.2.1
  have hpos := graphTargetPositive G hg hL hn
  obtain ⟨O,V,hO,hV,hd⟩ := hg
  obtain ⟨B,W,b,a,q,n,hB,hW,hb,ha,he,hq,hqs,hdim,hbound⟩ :=
    mainTransformReduction G hx O V hO hV hmain
  obtain ⟨S,pS,t,hS,ht,hfin,hpS⟩ := Session4.stein q hq hW
  let : AlgebraicGeometry.IsFinite t := hfin
  have hpts : Function.Surjective (pS ≫ t) := by rwa [hpS]
  have hts : Function.Surjective t := Function.Surjective.of_comp hpts
  have : Surjective t := ⟨hts⟩
  have : IsDominant t := ⟨hts.denseRange⟩
  have hdimS : topologicalKrullDim S.S = topologicalKrullDim B.S :=
    topologicalKrullDim_eq_of_isIntegralHom_of_surjective t
  have hSdim := fibreBoundOfFactor q pS t hpS n hbound
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨Y,r,_,hYr,_,_⟩ := initialResolution
    (RingHom.Finite.of_surjective _ (surjective_frobenius k p)) hS.2.1
  have hYn := NV.normalOfRegular hYr
  have : IsProper r.f := isProper_of_isProjectiveMorphism _ r.projective.1
  obtain ⟨S₀,⟨s,hs⟩,hiso⟩ := NV.isoOpenOfBirational r.f r.birational
  let S₁ := S₀ ⊓ t ⁻¹ᵁ (b.f ⁻¹ᵁ V)
  have hVη : genericPoint G.Y.S ∈ V := by
    obtain ⟨y,hy⟩ := hV.1
    exact (genericPoint_specializes y).mem_open V.isOpen hy
  have hS₁η : genericPoint S.S ∈ S₁ := by
    refine ⟨(genericPoint_specializes s).mem_open S₀.isOpen hs,?_⟩
    change b.f (t (genericPoint S.S)) ∈ V
    rw [genericPointOfSurjection t hts,genericPointOfSurjection b.f (Resolution.surjective b)]
    exact hVη
  have hiso' : IsIso (r.f ∣_ S₁) :=
    Resolution.iso_of_local r.f S₁ (fun _ hz => ⟨S₀,hz.1,hiso⟩)
  have hpη : pS (genericPoint W.S) ∈ S₁ := by
    obtain ⟨w,hw⟩ := hS.2.2.1 (genericPoint S.S)
    have hw' : pS w ∈ S₁ := by rwa [hw]
    exact (genericPoint_specializes w).mem_open (pS ⁻¹ᵁ S₁).isOpen hw'
  obtain ⟨T,N,c,ν,g,⟨hcg,hgi⟩,hN,hν,hg,ho⟩ :=
    refineFlatContraction pS hS hW r hYn S₁ hpη hiso'
  let : AlgebraicGeometry.IsFinite ν.f := hν
  let : IsClosedImmersion (Limits.pullback.lift c.f g hcg) := hgi
  let f := ν.f ≫ g
  let a₁ := NV.chainMod ν c
  let a₀ := NV.chainMod a G.p
  let μ := NV.chainMod a₁ a₀
  let j := r.f ≫ t ≫ b.f
  have hcom : a₁.f ≫ pS = f ≫ r.f := by
    change (ν.f ≫ c.f) ≫ pS = (ν.f ≫ g) ≫ r.f
    rw [Category.assoc,hcg,Category.assoc]
  have hfdim : ∀ y, topologicalKrullDim (f.fiber y) ≤ n := by
    apply fibreDimensionOfClosed f hg.1 n
    intro y hy
    exact (resolvedFibreBound pS r c g ν hcg y hy).trans (hSdim _)
  have hpre : a₀.f ⁻¹ᵁ O = pS ⁻¹ᵁ (t ⁻¹ᵁ (b.f ⁻¹ᵁ V)) := by
    calc
      a₀.f ⁻¹ᵁ O = a.f ⁻¹ᵁ (G.p.f ⁻¹ᵁ O) := rfl
      _ = (a.f ≫ G.q) ⁻¹ᵁ V := by rw [hO.2.2]; rfl
      _ = pS ⁻¹ᵁ (t ⁻¹ᵁ (b.f ⁻¹ᵁ V)) := by rw [he,← hpS,Category.assoc]; rfl
  obtain ⟨O₁,hO₁,hO₁i,hO₁eq⟩ := openImageOfSubopen a₀ O (pS ⁻¹ᵁ S₁) ha (by
    rw [hpre]
    exact pS.preimage_mono inf_le_right)
  have hμi : IsIso (μ.f ∣_ O₁) := by
    change IsIso ((a₁.f ≫ a₀.f) ∣_ O₁)
    have hio : IsIso (a₁.f ∣_ a₀.f ⁻¹ᵁ O₁) := hO₁eq.symm ▸ ho
    rw [morphismRestrict_comp]
    exact IsIso.comp_isIso' hio hO₁i
  have hrη : r.f (genericPoint Y.S) ∈ S₁ := by
    rw [genericPointOfSurjection r.f (Resolution.surjective r)]
    exact hS₁η
  obtain ⟨A,hA,hAη,hfa⟩ := genericAffineFlat f hg.1 (r.f ⁻¹ᵁ S₁) hrη
  have hOpen : f ⁻¹ᵁ A.1 ≤ μ.f ⁻¹ᵁ O₁ := by
    change f ⁻¹ᵁ A.1 ≤ a₁.f ⁻¹ᵁ (a₀.f ⁻¹ᵁ O₁)
    rw [hO₁eq,← Scheme.Hom.comp_preimage,hcom,Scheme.Hom.comp_preimage]
    exact f.preimage_mono hA
  obtain ⟨O₂,hO₂,hi₂,hop⟩ := openImageOfSubopen μ O₁ (f ⁻¹ᵁ A.1) hμi hOpen
  have hj (y : Y.S) (hy : y ∈ A.1) : j y ∈ V := (hA hy).2
  have hsubF (y : Y.S) (hy : y ∈ A.1) : μ.f '' (f ⁻¹' {y}) ⊆ G.fibre (j y) := by
    rintro _ ⟨z,hz,rfl⟩
    refine ⟨a.f (a₁.f z),?_,rfl⟩
    change f z = y at hz
    have e : a₁.f ≫ a.f ≫ G.q = f ≫ j := by
      calc
        a₁.f ≫ a.f ≫ G.q = a₁.f ≫ q ≫ b.f := by rw [he]
        _ = (a₁.f ≫ pS) ≫ t ≫ b.f := by rw [← hpS]; simp only [Category.assoc]
        _ = f ≫ j := by rw [hcom]; simp only [Category.assoc,j]
    change (a₁.f ≫ a.f ≫ G.q) z = j y
    apply Eq.trans (congrArg (fun m : N.S ⟶ G.Y.S => m z) e)
    exact congrArg j hz
  have heF (y : Y.S) (hy : y ∈ A.1) (hycl : IsClosed ({j y} : Set G.Y.S)) :
      μ.f '' (f ⁻¹' {y}) = G.fibre (j y) := by
    let s := r.f y
    have hsV : t s ∈ b.f ⁻¹ᵁ V := (hA hy).2
    have hbc : IsClosed ({t s} : Set B.S) := by
      have heq : b.f ⁻¹' {j y} = {t s} := by
        ext z
        simp only [Set.mem_preimage,Set.mem_singleton_iff]
        constructor
        · intro hz
          have hzV : b.f z ∈ V := by
            rw [hz]
            exact hj y hy
          exact modificationInjectiveOnOpen b V hb hzV hsV hz
        · rintro rfl
          rfl
      exact heq ▸ hycl.preimage b.f.continuous
    have hqF := fibreImageOverIso a G.q q b he V hb (t s) hsV
    have hraw : IsIrreducible (q ⁻¹' {t s}) := by
      have : IsProper a.f := isProper_of_isProjectiveMorphism _ a.projective.1
      apply irreducibleOfProperInjectiveImage a.f (hbc.preimage q.continuous)
      · intro z hz w hw heq
        have hzz : a₀.f z ∈ O := by
          change a.f z ∈ G.p.f ⁻¹ᵁ O
          rw [hO.2.2]
          change G.q (a.f z) ∈ V
          have hcomp : G.q (a.f z) = b.f (q z) :=
            congrArg (fun l : W.S ⟶ G.Y.S => l z) he
          change q z = t s at hz
          rw [hcomp,hz]
          exact hj y hy
        have hzw : a₀.f w = a₀.f z := congrArg G.p.f heq.symm
        have hwO : a₀.f w ∈ O := by rwa [hzw]
        exact modificationInjectiveOnOpen a₀ O ha hzz hwO hzw.symm
      · rw [hqF]
        exact (hV.2.2 _ (hj y hy) hycl).1
    have hSfib := equalSteinFibreOfIrreducible q pS t hS.2.2.1 hpS s hraw
    have hYfib := fibreImageOverIso a₁ pS f r hcom S₁ hiso' y (hA hy)
    change (G.p.f ∘ a.f ∘ a₁.f) '' (f ⁻¹' {y}) = G.fibre (j y)
    rw [Set.image_comp,Set.image_comp,hYfib]
    change G.p.f '' (a.f '' (pS ⁻¹' {s})) = G.fibre (j y)
    rw [hSfib,hqF]
    rfl
  have hO₂ne : (O₂ : Set X.S).Nonempty := by
    obtain ⟨z,hz⟩ := hg.2.2.1 (genericPoint Y.S)
    have hzo : z ∈ μ.f ⁻¹ᵁ O₂ := by
      rw [hop]
      change f z ∈ A.1
      rwa [hz]
    exact ⟨μ.f z,hzo⟩
  obtain ⟨hnull,hdetect⟩ := graphPredicatesAfterRefinement G O V hO hV hd μ f j
    O₂ A.1 (hO₂.trans hO₁) hO₂ne hop hj hsubF heF
  have hBproj : IsProjectiveMorphism B.toSpec := by
    rw [← b.projective.2]
    exact IsProjectiveMorphism.comp b.projective.1 G.projective
  have hSproj : IsProjectiveMorphism S.toSpec := by
    rw [← ht.2]
    exact IsProjectiveMorphism.comp ht.1 hBproj
  have hYproj : IsProjectiveMorphism Y.toSpec := by
    rw [← r.projective.2]
    exact IsProjectiveMorphism.comp r.projective.1 hSproj
  have : IsIso U.toSpec := pointStructureIso hu
  let v := Y.toSpec ≫ inv U.toSpec
  have hv : ProjectiveOver v := by
    have he : v ≫ U.toSpec = Y.toSpec := by dsimp [v]; simp
    exact ⟨IsProjectiveMorphism.of_iso (Iso.refl _) (asIso U.toSpec).symm
      (by simp [v]) hYproj,he⟩
  have hμ : μ.f ≫ π = f ≫ v := by
    apply (cancel_mono U.toSpec).mp
    simpa only [Category.assoc,hπ.2,μ.projective.2,hv.2,f] using hg.1.2.symm
  have hYdim : topologicalKrullDim Y.S = topologicalKrullDim G.Y.S := by
    rw [dimensionOfModification r,hdimS,dimensionOfModification b]
  have hWdim : topologicalKrullDim N.S = topologicalKrullDim Y.S + n := by
    rw [dimensionOfModification a₁,dimensionOfModification r,hdimS]
    exact hdim
  exact ⟨⟨Y,v,hv,hYr,hYdim.symm ▸ hpos,N,hN,μ,f,hg,hμ,⟨n,hWdim,hfdim⟩,
    A.1,O₂,A.2,⟨_,hAη⟩,hfa,⟨hi₂,hop⟩,hnull,hdetect⟩⟩

end BCHM.BPF
end
