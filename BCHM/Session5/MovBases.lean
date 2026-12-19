module

public import BCHM.Session5.BigBase
public import BCHM.Session5.DesProper
public import BCHM.Session5.MovCompare
public import BCHM.Session5.MovCovers
public import BCHM.Session5.MovStrict
public import BCHM.Session5.MovVolume
public import BCHM.Session5.Rational
import BCHM.Session1.CurveBounds
import BCHM.Session3.Rational
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import StacksFrontier.AlgebraicGeometry.Limits.ReducedInducedSubscheme
import StacksFrontier.AlgebraicGeometry.Variety.Curve.ModificationCurve

/-! Detection of vertical curves on the common total graph. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV
open Session1
variable {k : Type u} [Field k] {W Y X Z U : Variety k}
variable {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S}

theorem properToRestricts {f : W.S ⟶ X.S} (hs : Function.Surjective f) (hx : IsNormal X.S)
    {D : Divisor X} {G : Divisor W} (h : ProperRestriction f D G) : Restricts f D G := by
  have hd : RCartier D := by
    obtain ⟨r,c,A,hA,e,-⟩ := h
    exact ⟨r,c,A,hA,e⟩
  obtain ⟨r,c,A,hA,rfl⟩ := hd
  choose B hb hB using fun i => properCartierExists hs hx (hA i)
  exact ⟨r,c,A,B,fun i => properRestricts hs hx (hB i) (hA i),rfl,
    properUnique hs hx h (properSum hB c Finset.univ)⟩

variable [IsAlgClosed k]

theorem mapDegVertical (hw : IsNormal W.S) (C : Curve W)
    {f : C.T.S ⟶ X.S} (h : ∀ x y, f x = f y) {D : Divisor X} (hd : RCartier D) :
    mapDeg C f D = 0 := by
  unfold mapDeg
  rw [mapDegConst hw C h hd,csInf_singleton]

theorem mapDegLinear (hw : IsNormal W.S) (hx : IsNormal X.S) (C : Curve W)
    {f : C.T.S ⟶ X.S} (hf : f ≫ X.toSpec = C.T.toSpec)
    {D E : Divisor X} (hd : RCartier D) (he : RCartier E) (t : ℝ) :
    mapDeg C f (D + t • E) = mapDeg C f D + t * mapDeg C f E := by
  by_cases h : ∃ x y, f x ≠ f y
  · let B : Curve X := { C with f := f, overK := hf, nonconstant := h }
    exact linearDegree hx B D E t hd he
  push Not at h
  rw [mapDegVertical hw C h (realAdd hd (realSmul he t)),mapDegVertical hw C h hd,
    mapDegVertical hw C h he,mul_zero,add_zero]

theorem mapDegAmple (hw : IsNormal W.S) (hx : IsNormal X.S) (C : Curve W)
    {f : C.T.S ⟶ X.S} (hf : f ≫ X.toSpec = C.T.toSpec)
    {D : Divisor X} (hd : Ample π D) (hv : ∀ x y, π (f x) = π (f y)) :
    0 ≤ mapDeg C f D ∧ (mapDeg C f D ≤ 0 → ∀ x y, f x = f y) := by
  by_cases h : ∃ x y, f x ≠ f y
  · let B : Curve X := { C with f := f, overK := hf, nonconstant := h }
    have hpos : 0 < degree B D := by
      obtain ⟨n,c,A,hA,rfl⟩ := hd
      rw [degree_sum hx B _ _ (fun i => realSmul (realCartier (hA i).2.1) _)]
      apply Finset.sum_pos _ Finset.univ_nonempty
      intro i _
      rw [degree_smul hx B (realCartier (hA i).2.1)]
      exact mul_pos (hA i).1 (ample_degree hx (hA i).2 (C := B) hv)
    exact ⟨hpos.le,fun h => (hpos.not_ge h).elim⟩
  push Not at h
  exact ⟨(mapDegVertical hw C h (ampleReal hd)).ge,fun _ => h⟩

variable (P : LimitProblem π ζ) {t : ℝ} (T : PositivePart P t)

theorem sameVertical (A : Divisor Z) (ha : Ample ζ A)
    (G : Divisor T.φ.W) (hg : RCartier G) (he : 0 ≤ G)
    (hr : Restricts (T.φ.a.f ≫ P.f) ((P.M + t • P.A) - A) G) :
    ∃ O : T.φ.W.S.Opens, (O : Set T.φ.W.S).Nonempty ∧ ∀ C : Curve T.φ.W,
      C.f (genericPoint C.T.S) ∈ O →
      (C.Vertical (T.φ.a.f ≫ P.f) ↔ C.Vertical (T.φ.b.f ≫ T.g)) := by
  let a := T.φ.a
  let b := T.φ.b
  let d := a.f ≫ P.f
  let e := b.f ≫ T.g
  have hw := T.φ.normalW
  have hz := P.contraction.2.1
  have hy := T.stein.2.1
  have hD := realCartierOfFactorial P.qfact P.D
  have hH := realCartierOfFactorial P.qfact P.H
  obtain ⟨D,hD',hD₁,-⟩ := pullbackExists P.normal hw a P.D hD
  obtain ⟨H,hH',hH₁,-⟩ := pullbackExists P.normal hw a P.H hH
  obtain ⟨L,hL,hL₁,-⟩ := pullbackExists T.φ.normal hw b _ T.neg.1.1
  let F := D + t • H
  let M := P.M + t • P.A
  have hF : RCartier F := realAdd hD₁ (realSmul hH₁ t)
  have hF' := pullbackLinear a P.D P.H D H hD' hH' t
  have hA := realCartier P.ample.1
  have hM : RCartier M := realAdd P.pseudo.1 (realSmul hA t)
  have hd : d ≫ Z.toSpec = T.φ.W.toSpec := by
    unfold d
    rw [Category.assoc,P.contraction.1.2,a.projective.2]
  have he' : e ≫ T.C.toSpec = T.φ.W.toSpec := by
    unfold e
    rw [Category.assoc,T.stein.1.2,b.projective.2]
  have hover : d ≫ ζ = e ≫ T.b := by
    unfold d e a b
    rw [Category.assoc,P.comp,T.φ.overBase,Category.assoc,T.comp]
  have hright : L ≤ F := by
    intro E
    obtain ⟨u,v,hu,hv,h,-⟩ := T.neg.1.2 E
    rw [(pullbackCoeffUnique T.φ.normal hw b E _ T.neg.1.1).unique (hL E) hv,
      (pullbackCoeffUnique P.normal hw a E _ (realCartierOfFactorial P.qfact _)).unique
        (hF' E) hu]
    exact h
  have hpush : PushesTo b F (T.D + t • T.H) := by
    intro Q E hE
    let R : Prime X := ⟨a.f E.val,T.φ.noExtraction E (by rw [hE,Q.property])⟩
    change F E = (T.D + t • T.H) Q
    unfold F
    rw [Finsupp.add_apply,Finsupp.smul_apply,Finsupp.add_apply,Finsupp.smul_apply,T.td E R Q rfl hE,T.th E R Q rfl hE,
      ← pullPush a P.normal hD' R E rfl,← pullPush a P.normal hH' R E rfl]
  have hdeg₁ (C : Curve T.φ.W) : degree C F = mapDeg C (C.f ≫ d) M := by
    have hcf : (C.f ≫ a.f) ≫ X.toSpec = C.T.toSpec := by
      rw [Category.assoc,a.projective.2,C.overK]
    have he₁ : degree C D = mapDeg C (C.f ≫ d) P.M := by
      exact (mapDegPull hw hw P.normal C C.overK hD hD').trans
        ((mapDegRestriction hw P.normal hz C hcf P.contraction.1.2 P.pull).trans
          (by rw [Category.assoc]))
    have he₂ : degree C H = mapDeg C (C.f ≫ d) P.A := by
      exact (mapDegPull hw hw P.normal C C.overK hH hH').trans
        ((mapDegRestriction hw P.normal hz C hcf P.contraction.1.2 P.pullH).trans
          (by rw [Category.assoc]))
    have hcd : (C.f ≫ d) ≫ Z.toSpec = C.T.toSpec := by rw [Category.assoc,hd,C.overK]
    unfold M F
    rw [linearDegree hw C _ _ _ hD₁ hH₁,he₁,he₂,mapDegLinear hw hz C hcd P.pseudo.1 hA]
  have hdeg₂ (C : Curve T.φ.W) : degree C L = mapDeg C (C.f ≫ e) T.L := by
    have hcf : (C.f ≫ b.f) ≫ T.φ.Y.toSpec = C.T.toSpec := by
      rw [Category.assoc,b.projective.2,C.overK]
    exact (mapDegPull hw hw T.φ.normal C C.overK T.neg.1.1 hL).trans
      ((mapDegRestriction hw T.φ.normal hy C hcf T.stein.1.2 T.pull).trans
        (by rw [Category.assoc]))
  have hdeg₃ (C : Curve T.φ.W) : degree C (F-G) = mapDeg C (C.f ≫ d) A := by
    have hcd : (C.f ≫ d) ≫ Z.toSpec = C.T.toSpec := by rw [Category.assoc,hd,C.overK]
    have hG : degree C G = mapDeg C (C.f ≫ d) (M-A) :=
      mapDegRestriction hw hw hz C C.overK hd hr
    have hv : mapDeg C (C.f ≫ d) (M-A) = mapDeg C (C.f ≫ d) M - mapDeg C (C.f ≫ d) A := by
      simpa [sub_eq_add_neg] using mapDegLinear hw hz C hcd hM (ampleReal ha) (-1)
    have h' : degree C (F-G) = degree C F - degree C G := by
      simpa [sub_eq_add_neg] using linearDegree hw C F G (-1) hF hg
    rw [h',hdeg₁,hG,hv,sub_sub_cancel]
  have hleft : F-G ≤ L := by
    apply boundByPullback b T.φ.normal hw T.neg.1.1 hL _ (sub_le_self F he) hpush
    refine (nefCurveCriterion b.f b.projective hw _ (realSub hF hg)).mpr fun C hv => ?_
    rw [hdeg₃]
    apply (mapDegAmple hw hz C (by rw [Category.assoc,hd,C.overK]) ha ?_).1
    intro x y
    change (d ≫ ζ) (C.f x) = (d ≫ ζ) (C.f y)
    rw [hover]
    exact congrArg (T.g ≫ T.b) (hv x y)
  obtain ⟨O,⟨x,hx⟩,h₁⟩ := degreeComparisonOpen hw (realSub hF hg) hL₁ hleft
  obtain ⟨V,⟨y,hy'⟩,h₂⟩ := degreeComparisonOpen hw hL₁ hF hright
  refine ⟨O ⊓ V,⟨genericPoint _,(genericPoint_specializes x).mem_open O.isOpen hx,
    (genericPoint_specializes y).mem_open V.isOpen hy'⟩,fun C hc => ?_⟩
  constructor
  · intro hv
    have h := h₂ C hc.2
    rw [hdeg₁,hdeg₂,mapDegVertical hw C (f := C.f ≫ d) hv hM] at h
    apply (mapDegAmple hw hy C (by rw [Category.assoc,he',C.overK]) T.ample ?_).2 h
    intro x y
    change (e ≫ T.b) (C.f x) = (e ≫ T.b) (C.f y)
    rw [← hover]
    exact congrArg ζ (hv x y)
  · intro hv
    have h := h₁ C hc.1
    rw [hdeg₂,hdeg₃,mapDegVertical hw C (f := C.f ≫ e) hv (ampleReal T.ample)] at h
    apply (mapDegAmple hw hz C (by rw [Category.assoc,hd,C.overK]) ha ?_).2 h
    intro x y
    change (d ≫ ζ) (C.f x) = (d ≫ ζ) (C.f y)
    rw [hover]
    exact congrArg T.b (hv x y)

end BCHM.NV
end

/-! A common Stein graph for contractions with the same vertical curves over
a dense open of the total space. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {W Y Z U R : Variety k}

theorem overAffineChart {ζ : Z.S ⟶ U.S} {b : Y.S ⟶ U.S}
    (c : R.S ⟶ pullback ζ b) [IsAffineHom c] (V : Y.S.affineOpens) :
    IsAffineHom (((c ≫ pullback.snd ζ b) ⁻¹ᵁ V.1).ι ≫ c ≫ pullback.fst ζ b) := by
  have : IsAffine V.1.toScheme := V.2
  have := U.quasiProjective.isSeparated
  have hb : IsAffineHom (V.1.ι ≫ b) := IsAffineHom.of_comp _ U.toSpec
  let E := pullback.snd ζ b ⁻¹ᵁ V.1
  have he : IsAffineHom (E.ι ≫ pullback.fst ζ b) :=
    MorphismProperty.of_isPullback
      ((isPullback_morphismRestrict (pullback.snd ζ b) V.1).paste_vert
        (IsPullback.of_hasPullback ζ b).flip) hb
  have : IsAffineHom (c ∣_ E) := MorphismProperty.of_isPullback
    (isPullback_morphismRestrict c E).flip inferInstance
  change IsAffineHom ((c ⁻¹ᵁ E).ι ≫ c ≫ pullback.fst ζ b)
  rw [← Category.assoc,← morphismRestrict_ι,Category.assoc]
  infer_instance

theorem modifiedAboveAffine (p : R.S ⟶ Z.S) (hp : ProjectiveOver p)
    (hsec : ∀ O : Z.S.Opens, IsIso (p.app O)) (V : R.S.Opens)
    [IsAffineHom (V.ι ≫ p)] {z : Z.S} (hz : p ⁻¹' {z} ⊆ V) :
    ∃ a : Modification R Z, a.f = p := by
  have := isProper_of_isProjectiveMorphism p hp.1
  let B := p '' (V : Set R.S)ᶜ
  have hb : IsClosed B := p.isClosedMap _ V.isOpen.isClosed_compl
  have hz' : z ∈ (⟨Bᶜ,hb.isOpen_compl⟩ : Z.S.Opens) := by
    rintro ⟨x,hx,h⟩
    exact hx (hz h)
  obtain ⟨O,ho,hzo,hle⟩ := exists_isAffineOpen_mem_and_subset hz'
  have hv : p ⁻¹ᵁ O ≤ V := by
    intro x hx
    by_contra hn
    exact hle (show p x ∈ O from hx) ⟨x,hn,rfl⟩
  have ha : IsAffineOpen (V.ι ⁻¹ᵁ p ⁻¹ᵁ O) := ho.preimage (V.ι ≫ p)
  rw [← V.ι.isAffineOpen_iff_of_isOpenImmersion,V.ι.image_preimage_eq_opensRange_inf,
    Scheme.Opens.opensRange_ι,inf_eq_right.mpr hv] at ha
  have : IsAffine (p ⁻¹ᵁ O).toScheme := ha
  have : IsAffine O.toScheme := ho
  have : IsIso (p ∣_ O).appTop := by
    rw [morphismRestrict_appTop]
    exact IsIso.comp_isIso' (hsec _) (R.S.presheaf.map_isIso _)
  have hi : IsIso (p ∣_ O) := by
    have : IsIso ((p ∣_ O) ≫ O.toScheme.toSpecΓ) := by
      rw [Scheme.toSpecΓ_naturality]
      infer_instance
    exact IsIso.of_isIso_comp_right _ O.toScheme.toSpecΓ
  have hir : IsBirational p := by
    apply isBirational_of_isIso_morphismRestrict p O hi
    · rw [genericPoints_eq_singleton]
      rintro _ (rfl : _ = genericPoint _)
      obtain ⟨u,_⟩ := (p ∣_ O).homeomorph.surjective ⟨z,hzo⟩
      exact (genericPoint_specializes u.val).mem_open (p ⁻¹ᵁ O).isOpen u.property
    · rw [genericPoints_eq_singleton]
      rintro _ (rfl : _ = genericPoint _)
      exact (genericPoint_specializes z).mem_open O.isOpen hzo
  exact Resolution.modification_of_birational p hp hir

theorem projectionModification [IsAlgClosed k] (d : W.S ⟶ Z.S) (e : W.S ⟶ Y.S)
    (hd : Contraction d) (he : Contraction e) (hw : IsNormal W.S)
    (O : W.S.Opens) (ho : (O : Set W.S).Nonempty)
    (hv : ∀ C : Curve W, C.f (genericPoint C.T.S) ∈ O → C.Vertical d → C.Vertical e)
    (h : W.S ⟶ R.S) (hh : Contraction h)
    (p : R.S ⟶ Z.S) (q : R.S ⟶ Y.S) (hp : ProjectiveOver p)
    (hp' : h ≫ p = d) (hq' : h ≫ q = e)
    (ha : ∀ V : Y.S.affineOpens, IsAffineHom ((q ⁻¹ᵁ V.val).ι ≫ p)) :
    ∃ a : Modification R Z, a.f = p := by
  obtain ⟨B,hB,_,hi⟩ := Applications.spreadIrreducible d hd hw
  have := NR.varietyFiniteType W
  have := LocallyOfFiniteType.jacobsonSpace W.toSpec
  have hne : ((O ⊓ d ⁻¹ᵁ B : W.S.Opens) : Set W.S).Nonempty := by
    obtain ⟨y,hy⟩ := hd.2.2.1 (genericPoint Z.S)
    have hz : d y ∈ B := hy.symm ▸ hB
    obtain ⟨w,hw⟩ := ho
    exact ⟨genericPoint _,(genericPoint_specializes w).mem_open O.isOpen hw,
      (genericPoint_specializes y).mem_open (d ⁻¹ᵁ B).isOpen hz⟩
  obtain ⟨x,⟨hx,hx'⟩,hcl⟩ := nonempty_inter_closedPoints hne
    (O ⊓ d ⁻¹ᵁ B : W.S.Opens).isOpen.isLocallyClosed
  obtain ⟨A,hA,hxA,_⟩ := exists_isAffineOpen_mem_and_subset (show e x ∈ (⊤ : Y.S.Opens) from trivial)
  have hi' := irreducibleOverOpen d B hi (d x) hx'
  have h₁ := NR.closedImage d hd.1.2 x hcl
  have h₂ := NR.closedImage e he.1.2 x hcl
  have hsub : d ⁻¹' {d x} ⊆ e ⁻¹' {e x} := by
    by_contra hs
    obtain ⟨y,hy,hy'⟩ := Set.not_subset.mp hs
    obtain ⟨u,⟨hu,hu'⟩,hc'⟩ := nonempty_inter_closedPoints
      (Z := (d ⁻¹' {d x}) ∩ e ⁻¹' ({e x} : Set Y.S)ᶜ) ⟨y,hy,hy'⟩
      ((h₁.preimage d.continuous).isLocallyClosed.inter
        (h₂.isOpen_compl.preimage e.continuous).isLocallyClosed)
    have hne : x ≠ u := fun h => hu' (congrArg e h.symm)
    obtain ⟨C,⟨v,hv'⟩,⟨t,ht⟩,ha⟩ := verticalPair d hd.1 hcl hc' hne hu hi'
    have hη : C.f (genericPoint C.T.S) ∈ O :=
      ((genericPoint_specializes v).map C.f.continuous).mem_open O.isOpen (hv'.symm ▸ hx)
    have h := hv C hη ha t v
    rw [ht,hv'] at h
    exact hu' h
  have hsec : ∀ V : Z.S.Opens, IsIso (p.app V) := by
    intro V
    have := hh.2.2.2 (p ⁻¹ᵁ V)
    have : IsIso (p.app V ≫ h.app (p ⁻¹ᵁ V)) := by
      have hc : Contraction (h ≫ p) := hp'.symm ▸ hd
      rw [← Scheme.Hom.comp_app]
      exact hc.2.2.2 V
    exact IsIso.of_isIso_comp_right _ (h.app (p ⁻¹ᵁ V))
  have := ha ⟨A,hA⟩
  apply modifiedAboveAffine p hp hsec (q ⁻¹ᵁ A) (z := d x)
  intro y hy
  obtain ⟨w,rfl⟩ := hh.2.2.1 y
  have hd' : d w = d x := (congrArg (fun u : W.S ⟶ Z.S => u w) hp').symm.trans hy
  have he' : e w = e x := hsub hd'
  change (h ≫ q) w ∈ A
  rw [hq',he']
  exact hxA

end BCHM.NV
end

/-! The Stein factor of the map to the product of both bases. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {W Y Z U : Variety k}

open Scheme.IdealSheafData in
theorem commonContractions [IsAlgClosed k] {ζ : Z.S ⟶ U.S} {b : Y.S ⟶ U.S}
    (hζ : ProjectiveOver ζ) (hb : ProjectiveOver b)
    (d : W.S ⟶ Z.S) (e : W.S ⟶ Y.S)
    (hd : Contraction d) (he : Contraction e) (hw : IsNormal W.S)
    (hover : d ≫ ζ = e ≫ b)
    (O : W.S.Opens) (ho : (O : Set W.S).Nonempty)
    (hv : ∀ C : Curve W, C.f (genericPoint C.T.S) ∈ O → (C.Vertical d ↔ C.Vertical e)) :
    ∃ (R : Variety k) (p : Modification R Z) (q : Modification R Y) (h : W.S ⟶ R.S),
      Contraction h ∧ h ≫ p.f = d ∧ h ≫ q.f = e ∧ p.f ≫ ζ = q.f ≫ b := by
  let u := pullback.lift d e hover
  let I := vanishingIdeal (Closeds.closure (Set.range u))
  let j := I.subschemeι
  have hj : Set.range j = closure (Set.range u) := range_subschemeι_vanishingIdeal _
  have hi : IsIrreducible (Set.range j) := by
    rw [hj,← Set.image_univ]
    exact ((IrreducibleSpace.isIrreducible_univ _).image _ u.continuous.continuousOn).closure
  have : IrreducibleSpace I.subscheme := irreducibleSpace_subscheme _ _ hi
  have : AlgebraicGeometry.IsIntegral I.subscheme := isIntegral_of_irreducibleSpace_of_isReduced _
  let a := j ≫ pullback.fst ζ b
  let c := j ≫ pullback.snd ζ b
  have hfst : IsProjectiveMorphism (pullback.fst ζ b) :=
    IsProjectiveMorphism.of_iso (pullbackSymmetry b ζ) (Iso.refl Z.S) (by simp)
      (IsProjectiveMorphism.baseChange hb.1 ζ)
  have ha : IsProjectiveMorphism a := IsHProjective.comp_isClosedImmersion j hfst
  have hc : IsProjectiveMorphism c := IsHProjective.comp_isClosedImmersion j
    (IsProjectiveMorphism.baseChange hζ.1 b)
  have := isProper_of_isProjectiveMorphism _ ha
  have : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian a
  let S : Variety k := ⟨I.subscheme, a ≫ Z.toSpec,Resolution.quasiProjective_comp (X := Z) a ha⟩
  have hker : j.ker ≤ u.ker := by
    rw [← map_bot u,← Scheme.nilradical_eq_bot,← vanishingIdeal_top,map_vanishingIdeal,
        ← le_support_iff_le_vanishingIdeal,Closeds.closure_le,Closeds.coe_top,Set.image_univ]
    exact subset_closure.trans (hj.ge.trans j.range_subset_ker_support)
  let m : W.S ⟶ S.S := IsClosedImmersion.lift j u hker
  have hm : m ≫ j = u := IsClosedImmersion.lift_fac j u hker
  have hm₁ : m ≫ a = d := by rw [← Category.assoc m j,hm,pullback.lift_fst]
  have hm₂ : m ≫ c = e := by rw [← Category.assoc m j,hm,pullback.lift_snd]
  have hm' : ProjectiveOver m := ⟨IsProjectiveMorphism.of_comp m a
    (by rw [hm₁];exact hd.1.1),by
      change m ≫ a ≫ Z.toSpec = _
      rw [← Category.assoc,hm₁,hd.1.2]⟩
  obtain ⟨R,h,r,hh,hr,hfin,heq⟩ := Applications.projectiveStein m hm' hw
  let p := r ≫ a
  let q := r ≫ c
  have hp : ProjectiveOver p := ⟨IsProjectiveMorphism.comp hr.1 ha,by
    rw [Category.assoc]; exact hr.2⟩
  have hcomm : p ≫ ζ = q ≫ b := by
    unfold p q a c
    simp only [Category.assoc,pullback.condition]
  have hq : ProjectiveOver q := ⟨IsProjectiveMorphism.comp hr.1 hc,by
    rw [← hb.2,← Category.assoc,← hcomm,Category.assoc,hζ.2,hp.2]⟩
  have hp' : h ≫ p = d := by rw [← Category.assoc h r,heq,hm₁]
  have hq' : h ≫ q = e := by rw [← Category.assoc h r,heq,hm₂]
  have hA (V : Y.S.affineOpens) : IsAffineHom ((q ⁻¹ᵁ V.val).ι ≫ p) := by
    unfold p q a c
    rw [← Category.assoc r,← Category.assoc r]
    exact overAffineChart (r ≫ j) V
  have hB (V : Z.S.affineOpens) : IsAffineHom ((p ⁻¹ᵁ V.val).ι ≫ q) := by
    have ha := overAffineChart (r ≫ j ≫ (pullbackSymmetry ζ b).hom) V
    have he : (r ≫ j ≫ (pullbackSymmetry ζ b).hom) ≫ pullback.snd b ζ = p := by
      simp only [Category.assoc,pullbackSymmetry_hom_comp_snd]; rfl
    rw [he] at ha
    simp only [Category.assoc,pullbackSymmetry_hom_comp_fst] at ha
    exact ha
  obtain ⟨P,hP⟩ := projectionModification d e hd he hw O ho (fun C h => (hv C h).mp)
    h hh p q hp hp' hq' hA
  obtain ⟨Q,hQ⟩ := projectionModification e d he hd hw O ho (fun C h => (hv C h).mpr)
    h hh q p hq hq' hp' hB
  exact ⟨R,P,Q,h,hh,by rw [hP,hp'],by rw [hQ,hq'],by rw [hP,hQ,hcomm]⟩

end BCHM.NV
end

/-! Reflection of effectivity for honest real pullbacks. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {W X : Variety k}

theorem properReflects {f : W.S ⟶ X.S} (hs : Function.Surjective f)
    (hx : IsNormal X.S) (hw : IsNormal W.S)
    {D : Divisor X} {G : Divisor W} (h : ProperRestriction f D G) (hg : 0 ≤ G) : 0 ≤ D := by
  rintro ⟨z,hz⟩
  obtain ⟨x,rfl⟩ := hs z
  let Q : Prime X := ⟨f x,hz⟩
  change 0 ≤ D Q
  by_contra! hneg
  obtain ⟨e,he,he'⟩ := surjectiveFieldMap hs
  have hd : RCartier D := by
    obtain ⟨r,c,A,hA,e,-⟩ := h
    exact ⟨r,c,A,hA,e⟩
  obtain ⟨r,c,A,hA,rfl⟩ := hd
  choose B _ hB using fun i => properCartierExists hs hx (hA i)
  have hG := properUnique hs hx h (properSum hB c Finset.univ)
  choose t ht using fun i => Session1.frames_of_cartier (hA i) (f x)
  have ht' (i) : t i ≠ 0 := by obtain ⟨_,_,h,_⟩ := ht i; exact h
  choose V hv hV using fun i => properFrame hs hx (hB i) e he (ht i)
  let U : W.S.Opens := ⟨⋂ i, (V i : Set W.S),isOpen_iInter_of_finite fun i => (V i).isOpen⟩
  have hu : x ∈ U := Set.mem_iInter.mpr hv
  let d := (∑ i, c i • A i) Q
  obtain ⟨φ,n,hpos,hn⟩ := integerFunctional c (insert (-d) (G.support.image G)) (by
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl|hs
    · exact neg_pos.mpr hneg
    obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp hs
    exact lt_of_le_of_ne (hg P) (Finsupp.mem_support_iff.mp hP).symm)
  let a := ∏ i, t i ^ n i
  have ha : a ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (ht' i)
  have hq : ord Q a < 0 := by
    have hd' : d = ∑ i, c i * (ord Q (t i) : ℝ) := by
      unfold d
      rw [Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      obtain ⟨_,hi,_,he⟩ := ht i
      rw [Finsupp.smul_apply,smul_eq_mul,he Q hi]
    have hneg' := hpos _ (Finset.mem_insert_self _ _)
    rw [map_neg,neg_pos,hd',integerOrder c φ n hn t ht' Q] at hneg'
    exact_mod_cast hneg'
  have hp (P : Prime W) (hp : P.val ∈ U) : 0 ≤ ord P (e a) := by
    have hg' : G P = ∑ i, c i * (ord P (e (t i)) : ℝ) := by
      rw [hG,Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finsupp.smul_apply,smul_eq_mul,(hV i).2 P (Set.mem_iInter.mp hp i)]
    have hpos' : 0 ≤ φ (G P) := by
      by_cases hz : G P = 0
      · rw [hz,map_zero]
      exact (hpos _ (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.mpr hz)))).le
    rw [hg',integerOrder c φ n hn (fun i => e (t i)) (fun i => (hV i).1) P] at hpos'
    unfold a
    rw [map_prod]
    simp only [map_zpow₀]
    exact_mod_cast hpos'
  have : IsDiscreteValuationRing (X.S.presheaf.stalk (f x)) := primeStalkDVR hx Q
  obtain ⟨w,hw'⟩ := Session1.germ_of_order_nonneg hw hu (e a) hp
  obtain ⟨b,hb⟩ := (Scheme.exists_algebraMap_eq_iff_ord_nonneg (x := f x) a⁻¹).mpr
    (by rw [Scheme.ord_inv]; exact neg_nonneg.mpr hq.le)
  have hunit : IsUnit b := by
    apply (isUnit_map_iff (f.stalkMap x).hom _).mp
    refine isUnit_iff_exists_inv.mpr ⟨w,?_⟩
    apply FaithfulSMul.algebraMap_injective _ W.S.functionField
    rw [map_mul,← he',hb,hw',← map_mul,inv_mul_cancel₀ ha,map_one,map_one]
  have hzero := Scheme.ord_algebraMap_eq_zero_of_isUnit hunit
  rw [hb,Scheme.ord_inv,neg_eq_zero] at hzero
  exact hq.ne hzero

end BCHM.NV
end

/-! Composing actual pullbacks and comparing their rational frames. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {W Y X : Variety k}
variable {g : W.S ⟶ Y.S} {f : Y.S ⟶ X.S}

theorem restrictFunctionComp (hf : Function.Surjective f) (hg : Function.Surjective g)
    {s : X.F} {t : Y.F} {u : W.F} (h : RestrictsFunction f s t)
    (h' : RestrictsFunction g t u) : RestrictsFunction (g ≫ f) s u := by
  obtain ⟨a,ha,ha'⟩ := surjectiveFieldMap hf
  obtain ⟨b,hb,hb'⟩ := surjectiveFieldMap hg
  obtain ⟨c,hc,_⟩ := surjectiveFieldMap (f := g ≫ f) (hf.comp hg)
  obtain ⟨v,hv,_⟩ := (hc s (c s)).mpr rfl
  have heta : a s = algebraMap (Y.S.presheaf.stalk (g (genericPoint W.S))) Y.S.functionField
      (f.stalkMap (g (genericPoint W.S)) v) := hv ▸ ha' (g (genericPoint W.S)) v
  refine ⟨v,hv,?_⟩
  rw [← (hb t u).mp h',← (ha s t).mp h,heta,hb',Scheme.Hom.stalkMap_comp]
  change g.stalkMap _ _ = W.S.presheaf.stalkSpecializes (specializes_refl _) _
  rw [TopCat.Presheaf.stalkSpecializes_refl]
  rfl

theorem properComposition (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hx : IsNormal X.S) (hy : IsNormal Y.S)
    {A : Divisor X} {B : Divisor Y} {C : Divisor W} (h : ProperRestriction f A B)
    (h' : ProperRestriction g B C) : ProperRestriction (g ≫ f) A C := by
  have hA : RCartier A := by obtain ⟨r,c,D,hD,e,-⟩ := h; exact ⟨r,c,D,hD,e⟩
  obtain ⟨r,c,D,hD,rfl⟩ := hA
  choose E hE hE' using fun i => properCartierExists hf hx (hD i)
  choose F hF hF' using fun i => properCartierExists hg hy (hE i)
  have hb := properUnique hf hx h (properSum hE' c Finset.univ)
  have hc := properUnique hg hy (hb ▸ h' : ProperRestriction g (∑ i,c i • E i) C)
    (properSum hF' c Finset.univ)
  rw [hc]
  apply properSum _ c Finset.univ
  intro i
  refine ⟨1,fun _ => 1,fun _ => D i,fun _ => hD i,by simp,fun P => ?_⟩
  obtain ⟨a,ha,ha'⟩ := surjectiveFieldMap hf
  obtain ⟨b,hb,hb'⟩ := surjectiveFieldMap hg
  obtain ⟨s,hs⟩ := Session1.frames_of_cartier (hD i) (f (g P.val))
  have ht := properFrame hf hx (hE' i) a ha hs
  obtain ⟨O,ho,hu,he⟩ := properFrame hg hy (hF' i) b hb ht
  exact ⟨fun _ => s,fun _ => b (a s),fun _ => ⟨hs,
    restrictFunctionComp hf hg ((ha _ _).mpr rfl) ((hb _ _).mpr rfl),hu⟩,
    by simpa using he P ho⟩

/-- The subspace spanned by the principal divisors. -/
def principalSpace (X : Variety k) : Submodule ℝ (Divisor X) where
  carrier := {D | RLinEq D 0}
  zero_mem' := ⟨0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,by simp⟩
  add_mem' := by
    rintro D E ⟨m,c,A,hA,hD⟩ ⟨n,d,B,hB,hE⟩
    refine ⟨m+n,Fin.append c d,Fin.append A B,?_,?_⟩
    · intro i
      cases i using Fin.addCases with
      | left i => simpa using hA i
      | right i => simpa using hB i
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right,← hD,← hE,sub_zero]
  smul_mem' := by
    rintro t D ⟨n,c,A,hA,hD⟩
    refine ⟨n,fun i => t*c i,A,hA,?_⟩
    rw [sub_zero] at hD
    rw [sub_zero,hD,Finset.smul_sum]
    simp only [smul_smul]

theorem principalMember {D : Divisor X} {s : X.F} (h : Principal D s) :
    D ∈ principalSpace X := ⟨1,fun _ => 1,fun _ => D,fun _ => ⟨s,h⟩,by simp⟩

theorem principalCartier {D : Divisor X} {s : X.F} (h : Principal D s) : Cartier D :=
  fun _ => ⟨⊤,s,trivial,h.1,fun P _ => h.2 P⟩

theorem properPrincipal {D : Divisor X} {E : Divisor Y} {s : X.F} {t : Y.F}
    (hd : Principal D s) (he : Principal E t) (h : RestrictsFunction f s t) :
    ProperRestriction f D E := by
  refine ⟨1,fun _ => 1,fun _ => D,fun _ => principalCartier hd,by simp,fun P => ?_⟩
  exact ⟨fun _ => s,fun _ => t,fun _ => ⟨⟨⊤,trivial,hd.1,fun Q _ => hd.2 Q⟩,h,he.1⟩,
    by simp [he.2 P]⟩

theorem principalActual (hf : Function.Surjective f) (hx : IsNormal X.S)
    {D : Divisor X} {E : Divisor Y} (h : ProperRestriction f D E)
    (hd : D ∈ principalSpace X) : E ∈ principalSpace Y := by
  obtain ⟨r,c,A,hA,hD⟩ := (show RLinEq D 0 from hd)
  rw [sub_zero] at hD
  subst D
  obtain ⟨a,ha,_⟩ := surjectiveFieldMap hf
  choose s hs using hA
  choose B hB _ using fun i => principalExists (X := Y) _ ((map_ne_zero a).mpr (hs i).1)
  have hp (i) := properPrincipal (hs i) (hB i) ((ha _ _).mpr rfl)
  rw [properUnique hf hx h (properSum hp c Finset.univ)]
  exact (principalSpace Y).sum_mem fun i _ => (principalSpace Y).smul_mem _ (principalMember (hB i))

theorem principalDifference (hf : Function.Surjective f) (hx : IsNormal X.S)
    {D : Divisor X} {E G : Divisor Y} (h : Restricts f D E)
    (hg : ProperRestriction f D G) : E-G ∈ principalSpace Y := by
  obtain ⟨r,c,A,B,hAB,rfl,rfl⟩ := h
  choose C hc hC using fun i => properCartierExists hf hx (hAB i).1
  rw [properUnique hf hx hg (properSum hC c Finset.univ),← Finset.sum_sub_distrib]
  apply (principalSpace Y).sum_mem
  intro i _
  rw [← smul_sub]
  apply (principalSpace Y).smul_mem
  have he : RestrictsCartier f 0 (B i - C i) := by
    simpa only [← sub_eq_add_neg,sub_self] using Session1.restrict_add (hAB i)
      (Session1.restrict_neg (properRestricts hf hx (hC i) (hAB i).1))
  obtain ⟨s,hs⟩ := Session1.restrict_principal hx he
  exact principalMember hs

end BCHM.NV
end

/-! Descent of a real principal correction with no negative horizontal part. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {X W : Variety k}
variable {f : W.S ⟶ X.S}

/-- Principal sums obtained by pulling back from the base. -/
def principalFrom (f : W.S ⟶ X.S) : Submodule ℝ (Divisor W) where
  carrier := {D | ∃ E ∈ principalSpace X, ProperRestriction f E D}
  zero_mem' := ⟨0,(principalSpace X).zero_mem,0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,
    by simp,fun _ => ⟨Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,by simp⟩⟩
  add_mem' := by
    rintro _ _ ⟨E,hE,he⟩ ⟨F,hF,hf⟩
    exact ⟨_,(principalSpace X).add_mem hE hF,properAdd he hf⟩
  smul_mem' := by
    rintro t _ ⟨E,hE,he⟩
    have hz : ProperRestriction f 0 0 := ⟨0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,
      by simp,fun _ => ⟨Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,by simp⟩⟩
    exact ⟨_,(principalSpace X).smul_mem t hE,by simpa using properLinear hz he t⟩

theorem principalFromIntegral (hf : Contraction f) (hw : IsNormal W.S)
    {D : Divisor W} {t : W.F} (h : Principal D t)
    (he : ∀ F : Prime W, f F.val = genericPoint X.S → 0 ≤ D F) :
    D ∈ principalFrom f := by
  let B := {F : Prime W | ord F t < 0}
  have hb : B.Finite := (finiteOrderSupport t).subset fun _ h => ne_of_lt h
  let E := ⋃ F ∈ B, closure ({f F.val} : Set X.S)
  have hE : IsClosed E := hb.isClosed_biUnion fun _ _ => isClosed_closure
  let V : X.S.Opens := ⟨Eᶜ,hE.isOpen_compl⟩
  have hv : genericPoint X.S ∈ V := by
    intro h'
    obtain ⟨P,hP,hg⟩ := Set.mem_iUnion₂.mp h'
    have hp : f P.val = genericPoint X.S :=
      ((specializes_iff_mem_closure.mpr hg).antisymm (genericPoint_specializes _)).eq
    have hneg := he P hp
    rw [h.2] at hneg
    exact hneg.not_gt (by exact_mod_cast (show ord P t < 0 from hP))
  have : Nonempty V := ⟨⟨_,hv⟩⟩
  obtain ⟨x,hx⟩ := hf.2.2.1 (genericPoint X.S)
  have hx' : f x ∈ V := hx.symm ▸ hv
  have : Nonempty (f ⁻¹ᵁ V) := ⟨⟨x,hx'⟩⟩
  have hreg (F : Prime W) (hF : F.val ∈ f ⁻¹ᵁ V) : 0 ≤ ord F t := by
    by_contra! hn
    exact hF (Set.mem_iUnion₂.mpr ⟨F,hn,subset_closure (Set.mem_singleton _)⟩)
  obtain ⟨u,hu,_⟩ := regularInCodimensionOne hw _ _ hreg
  obtain ⟨v,hv⟩ := ((ConcreteCategory.isIso_iff_bijective _).mp (hf.2.2.2 V)).surjective u
  obtain ⟨a,ha,ha'⟩ := surjectiveFieldMap hf.2.2.1
  let s := X.S.germToFunctionField V v
  have ht : a s = t := by
    rw [← hu,← hv,← W.S.algebraMap_germ_eq_germToFunctionField (U := f ⁻¹ᵁ V)
      (x := x) hx',← f.germ_stalkMap_apply V x hx',← ha',
      X.S.algebraMap_germ_eq_germToFunctionField (x := f x) hx']
  have hs : s ≠ 0 := (map_ne_zero a).mp (by rw [ht]; exact h.1)
  obtain ⟨A,hA,_⟩ := principalExists s hs
  exact ⟨A,principalMember hA,properPrincipal hA h ((ha _ _).mpr ht)⟩

theorem principalDescends (hf : Contraction f) (hw : IsNormal W.S) {D : Divisor W}
    (h : D ∈ principalSpace W) (he : ∀ F : Prime W, f F.val = genericPoint X.S → 0 ≤ D F) :
    D ∈ principalFrom f := by
  obtain ⟨r,c,A,hA,hD⟩ := (show RLinEq D 0 from h)
  rw [sub_zero] at hD
  choose s hs using hA
  let P : Set (Fin r → ℝ) := {x | ∑ i, x i • A i ∈ principalFrom f}
  have hp : Convex ℝ P := by
    intro x hx y hy a b _ _ _
    change (∑ i, (a * x i + b * y i) • A i) ∈ principalFrom f
    simp only [add_smul,Finset.sum_add_distrib,← smul_smul,← Finset.smul_sum]
    exact (principalFrom f).add_mem ((principalFrom f).smul_mem a hx)
      ((principalFrom f).smul_mem b hy)
  rw [hD]
  change c ∈ P
  rw [← hp.convexHull_eq]
  apply Session5.rationalHull c (D.support.image D)
  intro φ _ hφ hr
  obtain ⟨N,n,hN,hn⟩ := rationalRealMultiple _ hr
  let G := ∑ i, φ (c i) • A i
  let t := ∏ i, s i ^ n i
  have ht : t ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hs i).1
  have hG (F : Prime W) : G F = φ (D F) := by
    unfold G
    rw [hD,Finsupp.finsetSum_apply,Finsupp.finsetSum_apply,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.smul_apply,Finsupp.smul_apply,(hs i).2,smul_eq_mul,smul_eq_mul,
      mul_comm (c i),← zsmul_eq_mul,map_zsmul,zsmul_eq_mul,mul_comm]
  have ht' : Principal ((N : ℝ) • G) t := by
    refine ⟨ht,fun F => ?_⟩
    unfold G t ord
    rw [Finsupp.smul_apply,smul_eq_mul,Finsupp.finsetSum_apply,Finset.mul_sum,
      Scheme.ord_prod _ _ _ (fun i _ => zpow_ne_zero _ (hs i).1),Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.smul_apply,smul_eq_mul,(hs i).2,← mul_assoc,hn,
      Scheme.ord_zpow,Int.cast_mul]
    rfl
  have hn' (F : Prime W) (hF : f F.val = genericPoint X.S) :
      0 ≤ ((N : ℝ) • G) F := by
    rw [Finsupp.smul_apply,smul_eq_mul,hG]
    apply mul_nonneg (Nat.cast_nonneg _)
    by_cases hz : D F = 0
    · rw [hz,map_zero]
    exact (hφ _ (Finset.mem_image_of_mem D (Finsupp.mem_support_iff.mpr hz))
      (lt_of_le_of_ne (he F hF) (Ne.symm hz))).le
  have hg := (principalFrom f).smul_mem ((N : ℝ)⁻¹) (principalFromIntegral hf hw ht' hn')
  rw [inv_smul_smul₀ (by positivity : (N : ℝ) ≠ 0)] at hg
  exact hg

end BCHM.NV
end

/-! Altering a rational frame on the ample base. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV
open Session1
variable {k : Type u} [Field k] {X Y W U V : Variety k}
variable {π : X.S ⟶ U.S}

theorem restrictLinear {f : Y.S ⟶ X.S} {D A : Divisor X} {E B : Divisor Y}
    (h : Restricts f D E) (h' : Restricts f A B) (t : ℝ) :
    Restricts f (D+t • A) (E+t • B) := by
  obtain ⟨m,c,L,M,hm,rfl,rfl⟩ := h
  obtain ⟨n,d,H,G,hn,rfl,rfl⟩ := h'
  refine ⟨m+n,Fin.append c (fun i => t * d i),Fin.append L H,Fin.append M G,?_,?_,?_⟩
  · intro i
    cases i using Fin.addCases <;> simp [hm,hn]
  · rw [Fin.sum_univ_add,Finset.smul_sum]
    simp only [Fin.append_left,Fin.append_right,smul_smul]
  · rw [Fin.sum_univ_add,Finset.smul_sum]
    simp only [Fin.append_left,Fin.append_right,smul_smul]

theorem pushPrincipal (q : Modification Y X) {D : Divisor Y} (hd : D ∈ principalSpace Y) :
    ∃ E ∈ principalSpace X, ProperRestriction q.f E D := by
  obtain ⟨r,c,A,hA,hD⟩ := (show RLinEq D 0 from hd)
  rw [sub_zero] at hD
  choose t ht using hA
  choose B hB _ using fun i => principalExists (X := X) _
    ((map_ne_zero q.pull.symm).mpr (ht i).1)
  have hp i := properPrincipal (hB i) (ht i) ((restrictFunctionMod q _ _).mpr
    (q.pull.apply_symm_apply _))
  rw [hD]
  exact ⟨_,(principalSpace X).sum_mem (t := Finset.univ) (f := fun i => c i • B i)
    fun i _ => (principalSpace X).smul_mem _ (principalMember (hB i)),properSum hp c Finset.univ⟩

theorem shiftPolarization [IsAlgClosed k] (hp : ProjectiveOver π) (hx : IsNormal X.S)
    {L E : Divisor X} (hl : Ample π L) (he : E ∈ principalSpace X) :
    Restricts (𝟙 X.S) L (L-E) ∧ Ample π (L-E) := by
  have hd := ampleReal hl
  obtain ⟨F,hF,_,hpush⟩ := pullbackExists hx hx (Modification.identity X) L hd
  have hEq : F = L := Finsupp.ext fun P => hpush P P rfl
  subst F
  have hi : Restricts (𝟙 X.S) L L :=
    properToRestricts (Resolution.surjective (Modification.identity X)) hx
      (pullProper _ hx hx hd hF)
  have h0 : Restricts (𝟙 X.S) 0 E := by
    obtain ⟨n,c,A,hA,hE⟩ := (show RLinEq E 0 from he)
    rw [sub_zero] at hE
    refine ⟨n,c,fun _ => 0,A,fun i => ?_,by simp,hE⟩
    obtain ⟨s,hs⟩ := hA i
    have h0 : LocalEquation (0 : Divisor X) (genericPoint X.S) 1 :=
      ⟨⊤,trivial,one_ne_zero,fun _ _ => by simp [ord]⟩
    refine ⟨(restrict_zero (𝟙 X.S)).1,principalCartier hs,1,s,h0,hs.1,fun P => ?_⟩
    exact ⟨1,1,⟨⊤,trivial,one_ne_zero,fun _ _ => by simp [ord]⟩,
      ⟨1,by rw [map_one,div_one],map_one _⟩,one_ne_zero,by rw [mul_one,hs.2]⟩
  have hr : Restricts (𝟙 X.S) L (L-E) := by
    simpa only [smul_zero,add_zero,neg_one_smul,← sub_eq_add_neg] using restrictLinear hi h0 (-1)
  have hd' : RCartier (L-E) := by
    obtain ⟨n,c,A,B,h,_,e⟩ := hr
    exact ⟨n,c,B,fun i => (h i).2.1,e⟩
  refine ⟨hr,(ampleConeCriterion π hp hx _ hd').mpr fun α hα hne => ?_⟩
  rw [cone_eq hd' hd (fun C _ => ?_) hα]
  · exact (ampleConeCriterion π hp hx _ hd).mp hl α hα hne
  have he := mapDegRestriction hx hx hx C C.overK (Category.id_comp X.toSpec) hr
  rw [Category.comp_id] at he
  exact he

theorem framedPullback (a : Modification W X) (hw : IsNormal W.S)
    {f : X.S ⟶ Y.S} (hc : Contraction f) (hx : IsNormal X.S)
    {A : Divisor Y} {D : Divisor X} {F G : Divisor W}
    (h : Restricts f A D) (hD : RCartier D) (hF : PullsTo a D F)
    (hG : ProperRestriction (a.f ≫ f) A G) : F-G ∈ principalSpace W := by
  have ha : RCartier A := by
    obtain ⟨n,c,L,M,hm,e,_⟩ := h
    exact ⟨n,c,L,fun i => (hm i).1,e⟩
  obtain ⟨B,hB,hB'⟩ := properExists hc.2.2.1 hc.2.1 ha
  obtain ⟨L,hL,hL'⟩ := properExists (Resolution.surjective a) hx hB
  have hL'' := properComposition hc.2.2.1 (Resolution.surjective a) hc.2.1 hx hB' hL'
  have h₁ := properUnique (f := a.f ≫ f) (hc.2.2.1.comp (Resolution.surjective a)) hc.2.1 hG hL''
  rw [h₁]
  exact principalActual (Resolution.surjective a) hx (properSub (pullProper a hx hw hD hF) hL')
    (principalDifference hc.2.2.1 hc.2.1 h hB')

end BCHM.NV
end

/-! The comparison on the two ample bases. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV
open Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X Z U R : Variety k}
variable {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S}
variable (P : LimitProblem π ζ) {t : ℝ} (T : PositivePart P t)

theorem comparisonCorrection (p : Modification R Z) (q : Modification R T.C)
    (h : T.φ.W.S ⟶ R.S) (hc : Contraction h)
    (hp : h ≫ p.f = T.φ.a.f ≫ P.f) (hq : h ≫ q.f = T.φ.b.f ≫ T.g) :
    ∃ (L : Divisor T.C) (D E : Divisor R), Restricts (𝟙 T.C.S) T.L L ∧ Ample T.b L ∧
      PullsTo p (P.M+t • P.A) D ∧ PullsTo q L E ∧ E ≤ D := by
  have hw := T.φ.normalW
  have hr := hc.2.1
  have hy := T.stein.2.1
  have hz := P.contraction.2.1
  have hM := realAdd P.pseudo.1 (realSmul (realCartier P.ample.1) t)
  have hL := ampleReal T.ample
  obtain ⟨D,hD,hDp⟩ := properExists (Resolution.surjective p) hz hM
  obtain ⟨E,hE,hEq⟩ := properExists (Resolution.surjective q) hy hL
  obtain ⟨D',_,hd⟩ := properExists hc.2.2.1 hr hD
  obtain ⟨E',_,he⟩ := properExists hc.2.2.1 hr hE
  have hd' := properComposition (Resolution.surjective p) hc.2.2.1 hz hr hDp hd
  have he' := properComposition (Resolution.surjective q) hc.2.2.1 hy hr hEq he
  rw [hp] at hd'
  rw [hq] at he'
  have hF := realCartierOfFactorial P.qfact (P.D+t • P.H)
  obtain ⟨F,hF',_,_⟩ := pullbackExists P.normal hw T.φ.a _ hF
  obtain ⟨G,hG',_,_⟩ := pullbackExists T.φ.normal hw T.φ.b _ T.neg.1.1
  have hpos : 0 ≤ F-G := by
    apply sub_nonneg.mpr
    intro A
    obtain ⟨x,y,hx,hy,hxy,_⟩ := T.neg.1.2 A
    rw [(pullbackCoeffUnique T.φ.normal hw T.φ.b A _ T.neg.1.1).unique (hG' A) hy,
      (pullbackCoeffUnique P.normal hw T.φ.a A _ hF).unique (hF' A) hx]
    exact hxy
  let J := (F-D') - (G-E')
  have hJ : J ∈ principalSpace T.φ.W := (principalSpace _).sub_mem
    (framedPullback T.φ.a hw P.contraction P.normal (restrictLinear P.pull P.pullH t) hF hF' hd')
    (framedPullback T.φ.b hw T.stein T.φ.normal T.pull T.neg.1.1 hG' he')
  have hhor (A : Prime T.φ.W) (hA : h A.val = genericPoint R.S) : 0 ≤ J A := by
    have h₁ := properHorizontal hc.2.2.1 hd A hA
    have h₂ := properHorizontal hc.2.2.1 he A hA
    simpa [J,Finsupp.sub_apply,h₁,h₂] using (hpos A)
  obtain ⟨K,hK,hK'⟩ := principalDescends hc hw hJ hhor
  have hnon : 0 ≤ D-E+K := by
    apply properReflects hc.2.2.1 hr hw (properAdd (properSub hd he) hK')
    rw [show D'-E'+J = F-G by unfold J; abel]
    exact hpos
  obtain ⟨B,hB,hB'⟩ := pushPrincipal q hK
  obtain ⟨h₁,h₂⟩ := shiftPolarization T.projective hy T.ample hB
  exact ⟨_,D,E-K,h₁,h₂,properPull p hDp,properPull q (properSub hEq hB'),
    sub_nonneg.mp (by rwa [sub_sub_eq_add_sub,add_sub_right_comm])⟩

theorem comparedModel :
    ∃ (G : Polarized ζ) (b : Modification G.W G.Y) (F : Divisor G.W),
      Induced T G ∧ b.f = G.b ∧ 0 ≤ F ∧ ∀ E : Prime G.W, ∃ a d : ℝ,
        PullbackCoeff G.a (P.M + t • P.A) E a ∧ PullbackCoeff b G.L E d ∧ F E = a - d := by
  let d := T.φ.a.f ≫ P.f
  let e := T.φ.b.f ≫ T.g
  have hd := contractionComp (contractionOfModification T.φ.a P.normal) P.contraction
  have he := contractionComp (contractionOfModification T.φ.b T.φ.normal) T.stein
  have hover : d ≫ ζ = e ≫ T.b := by
    unfold d e
    rw [Category.assoc,P.comp,T.φ.overBase,Category.assoc,T.comp]
  obtain ⟨A,hA,hA'⟩ := P.pseudo.2 P.A (P.ample.relative ζ) t T.pos
  have hm := realAdd P.pseudo.1 (realSmul (realCartier P.ample.1) t)
  obtain ⟨G,hG,hG'⟩ := properExists hd.2.2.1 hd.2.1 (realSub hm (ampleReal hA))
  have heff := properNonnegative hd.2.2.1 hd.2.1 hG' (sub_nonneg.mpr hA')
  obtain ⟨O,ho,hv⟩ := sameVertical P T A hA G hG heff (properToRestricts hd.2.2.1 hd.2.1 hG')
  obtain ⟨R,p,q,h,hc,hp,hq,heq⟩ := commonContractions P.base T.projective d e hd he
    T.φ.normalW hover O ho hv
  obtain ⟨L,D,E,hl,ha,hD,hE,hde⟩ := comparisonCorrection P T p q h hc hp hq
  let H : Polarized ζ := {
    W := R
    normal := hc.2.1
    a := p
    Y := T.C
    normalY := T.stein.2.1
    ρ := T.b
    projective := T.projective
    b := q.f
    compatible := heq.symm
    L := L
    ample := ha }
  refine ⟨H,q,D-E,?_,rfl,sub_nonneg.mpr hde,fun A => ⟨_,_,hD A,hE A,rfl⟩⟩
  refine ⟨Iso.refl T.C.S,q,T.φ.W,Modification.identity T.φ.W,h,rfl,
    Category.id_comp _,hl,hp.trans (Category.id_comp _).symm,?_⟩
  change h ≫ q.f ≫ 𝟙 T.C.S = 𝟙 T.φ.W.S ≫ T.φ.b.f ≫ T.g
  rw [Category.comp_id,Category.id_comp,hq]

end BCHM.NV
end
