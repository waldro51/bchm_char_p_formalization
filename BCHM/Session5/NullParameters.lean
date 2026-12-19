module

public import BCHM.Session5.Universal
public import BCHM.Session5.MovPoint
public import BCHM.Session5.DimCurve
import StacksFrontier.AlgebraicGeometry.Morphisms.Closure.ImmersionImage
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Finite lists of equations on X, parametrized by a projective variety.
Only the fibres above the affine coefficient chart are prescribed. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NR.Null
open NV
variable {k : Type u} [Field k] {X B Y : Variety k}

theorem parameters {m : ℕ} (D : Fin m → Row X) :
    ∃ (B : Variety k) (t : ∀ i, Fin (D i).n → Γ(B.S,⊤)),
      ∀ c : ∀ i, Fin (D i).n → k, ∃ b : Spec (.of k) ⟶ B.S,
        b ≫ B.toSpec = 𝟙 _ ∧ ∀ i j, (Scheme.ΓSpecIso (.of k)).hom
          (b.appTop (t i j)) = c i j := by
  let J := ULift.{u} (Σ i, Fin (D i).n)
  let R := MvPolynomial J k
  let B := coefficientSpace k R
  let t (i) (j : Fin (D i).n) := (Scheme.ΓSpecIso (.of R)).inv (MvPolynomial.X (⟨⟨i,j⟩⟩ : J))
  refine ⟨B,t,fun c => ?_⟩
  let ρ : R →ₐ[k] k := MvPolynomial.aeval (fun x : J => c x.down.1 x.down.2)
  let r := CommRingCat.ofHom ρ.toRingHom
  refine ⟨Spec.map r,?_,fun i j => ?_⟩
  · change _ ≫ Spec.map (CommRingCat.ofHom (algebraMap k R)) = _
    rw [← Spec.map_comp,← Spec.map_id]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext ρ.commutes))
  · let x := MvPolynomial.X (⟨⟨i,j⟩⟩ : J) (R := k)
    have he : r x = c i j := MvPolynomial.aeval_X _ _
    have hj : (Scheme.ΓSpecIso (.of k)).inv (c i j) = (Spec.map r).appTop (t i j) := by
      rw [← he]
      exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
        (Scheme.ΓSpecIso_inv_naturality r)) x
    change (Scheme.ΓSpecIso (.of k)).hom ((Spec.map r).appTop (t i j)) = _
    rw [← hj,← CommRingCat.comp_apply,Iso.inv_hom_id]
    rfl

/-- The scheme-theoretic image construction as in Session2.FoundationsCompact. -/
theorem compactify (V : Variety k) :
    ∃ (X : Variety k) (i : V.S ⟶ X.S), IsHProjective X.toSpec ∧ IsOpenImmersion i ∧
      i ≫ X.toSpec = V.toSpec := by
  obtain ⟨n, j, hj, hq, he⟩ := V.quasiProjective
  let g := j.imageι ≫ (projectiveSpaceOver n (Spec (.of k)) ↘ Spec (.of k))
  have hp : IsProjectiveMorphism g := ⟨n, j.imageι, inferInstance, rfl⟩
  have := isProper_of_isProjectiveMorphism g hp
  have : IsLocallyNoetherian j.image := LocallyOfFiniteType.isLocallyNoetherian g
  have : IrreducibleSpace j.image := by
    apply (irreducibleSpace_def _).mpr
    change IsIrreducible (Set.univ : Set j.image)
    rw [← j.toImage.denseRange.closure_range]
    simpa only [Set.image_univ] using
      ((IrreducibleSpace.isIrreducible_univ V.S).image j.toImage j.toImage.continuous.continuousOn).closure
  have : AlgebraicGeometry.IsIntegral j.image := isIntegral_of_irreducibleSpace_of_isReduced _
  let X : Variety k := ⟨j.image, g, hp.isHQuasiProjective⟩
  refine ⟨X, j.toImage, hp, isOpenImmersion_toImage j (Or.inl hq), ?_⟩
  change j.toImage ≫ j.imageι ≫ _ = _
  rw [← Category.assoc, Scheme.Hom.toImage_imageι]
  exact he

theorem compactLocus (X : Variety k) (i : B.S ⟶ Y.S) [IsOpenImmersion i]
    (hk : i ≫ Y.toSpec = B.toSpec)
    (Z : Set (pullback X.toSpec B.toSpec : Scheme.{u})) (hz : IsClosed Z) :
    ∃ W : Set (pullback X.toSpec Y.toSpec : Scheme.{u}), IsClosed W ∧
      ∀ b : B.S, pullback.fst X.toSpec B.toSpec '' (Z ∩ pullback.snd X.toSpec B.toSpec ⁻¹' {b}) =
        pullback.fst X.toSpec Y.toSpec '' (W ∩ pullback.snd X.toSpec Y.toSpec ⁻¹' {i b}) := by
  let f := pullback.fst X.toSpec B.toSpec
  let g := pullback.snd X.toSpec B.toSpec
  let p := pullback.fst X.toSpec Y.toSpec
  let q := pullback.snd X.toSpec Y.toSpec
  have he : f ≫ X.toSpec = (g ≫ i) ≫ Y.toSpec := by
    rw [Category.assoc,hk]; exact pullback.condition
  let j := pullback.lift f (g ≫ i) he
  have hf : j ≫ p = f := pullback.lift_fst _ _ _
  have hg : j ≫ q = g ≫ i := pullback.lift_snd _ _ _
  have hs : IsPullback j g q i := by
    refine .of_right ?_ hg (.of_hasPullback X.toSpec Y.toSpec)
    rw [hf,hk]
    exact .of_hasPullback _ _
  have : IsOpenImmersion j := MorphismProperty.of_isPullback hs.flip inferInstance
  obtain ⟨W,hW,hw⟩ := j.isOpenEmbedding.isInducing.isClosed_iff.mp hz
  have ha (x) : p (j x) = f x := congrArg (fun l : pullback X.toSpec B.toSpec ⟶ X.S => l x) hf
  refine ⟨W,hW,fun b => Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x,⟨hx,hx'⟩,rfl⟩
    refine ⟨j x,⟨hw.ge hx,?_⟩,ha x⟩
    exact (congrArg (fun l : pullback X.toSpec B.toSpec ⟶ Y.S => l x) hg).trans
      (congrArg i (show g x = b from hx'))
  · rintro _ ⟨x,⟨hx,hx'⟩,rfl⟩
    obtain ⟨u,rfl,hu⟩ := Scheme.exists_preimage_of_isPullback hs x b hx'
    exact ⟨u,⟨hw.le hx,hu⟩,(ha u).symm⟩

set_option maxHeartbeats 1400000 in
theorem locus (hp : IsHProjective X.toSpec) {m : ℕ} (D : Fin m → Row X) :
    ∃ (Y : Variety k) (Z : Set (pullback X.toSpec Y.toSpec : Scheme.{u})),
      IsHProjective Y.toSpec ∧ IsClosed Z ∧ ∀ c : ∀ i, Fin (D i).n → k, ∃ y : Y.S,
        IsClosed ({y} : Set Y.S) ∧ Row.closedSet D c =
          pullback.fst X.toSpec Y.toSpec '' (Z ∩ pullback.snd X.toSpec Y.toSpec ⁻¹' {y}) := by
  obtain ⟨B,t,h⟩ := parameters D
  let U := Dimension.CurveTheory.point k
  have hπ : ProjectiveOver (U := U) X.toSpec := ⟨hp,Category.comp_id _⟩
  obtain ⟨Z,hZ,hz⟩ := universalFamily hπ B.toSpec (Category.comp_id _) D t
  obtain ⟨Y,i,hY,hi,hk⟩ := compactify B
  obtain ⟨W,hW,hw⟩ := compactLocus X i hk Z hZ
  refine ⟨Y,W,hY,hW,fun c => ?_⟩
  obtain ⟨b,hb,he⟩ := h c
  let x := b (genericPoint _)
  have hbi : (b ≫ i) ≫ Y.toSpec = 𝟙 _ := by rw [Category.assoc,hk,hb]
  have := isClosedImmersion_of_comp_eq_id Y.toSpec _ hbi
  have hc : IsClosed ({i x} : Set Y.S) := by
    have hus : ({genericPoint (Spec (.of k))} : Set (Spec (.of k))) = Set.univ :=
      Set.eq_univ_of_forall fun _ => Subsingleton.elim (α := PrimeSpectrum k) _ _
    have hc := (b ≫ i).isClosedEmbedding.isClosedMap {genericPoint _}
      (by rw [hus]; exact isClosed_univ)
    rw [Set.image_singleton] at hc
    exact hc
  refine ⟨i x,hc,?_⟩
  rw [← hw]
  have hh (z : (pullback X.toSpec B.toSpec : Scheme.{u})) (e : pullback.snd X.toSpec B.toSpec z = x) :
      z ∈ Z ↔ pullback.fst X.toSpec B.toSpec z ∈ Row.closedSet D c := by
    have hh := hz b hb z e
    simp only [he] at hh
    exact hh
  refine Set.Subset.antisymm (fun a ha => ?_) ?_
  · obtain ⟨z,h₁,h₂⟩ := Scheme.Pullback.exists_preimage_pullback (f := X.toSpec)
      (g := B.toSpec) a x (Subsingleton.elim (α := PrimeSpectrum k) _ _)
    exact ⟨z,⟨(hh _ h₂).mpr (h₁.symm ▸ ha),h₂⟩,h₁⟩
  · rintro _ ⟨z,⟨h₁,h₂⟩,rfl⟩
    exact (hh z h₂).mp h₁

end BCHM.NR.Null
end
