module

public import BCHM.Session2.FoundationsSections
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemePullback.Basic
public import StacksFrontier.AlgebraicGeometry.Divisors.RegularImmersion.LocallyPrincipalFibre
public import StacksFrontier.AlgebraicGeometry.InvertibleClasses.Basic
public import StacksFrontier.AlgebraicGeometry.InvertibleRankOneScheme.Basic
public import StacksFrontier.AlgebraicGeometry.RelativeVeryAmple.TensorPower
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.DivisorDegree
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.DivisorDegreeTwist
import Mathlib.AlgebraicGeometry.PullbackCarrier
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierComplement
import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionIntegral
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeRegular
import StacksFrontier.AlgebraicGeometry.EulerCharIso.Basic
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Finrank

/-!
# A section cutting the closed fibre properly

A Cartier divisor on the total space which cuts a Cartier divisor on
the indicated closed fibre is flat along it. For curves this yields a
finite flat cover on a neighbourhood of the chosen base point.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.Divisors
open scoped Classical
universe u
namespace BCHM.Foundations.FlatFamily
variable {X S Y : Scheme.{u}} {k : Type u} [Field k] {π : X ⟶ S}
    {g : Y ⟶ Spec (.of k)} {p : Spec (.of k) ⟶ S} {i : Y ⟶ X}

theorem divisorSquare (D : X.IdealSheafData) (pb : IsPullback i g π p) :
    ∃ q : (D.comap i).subscheme ⟶ D.subscheme,
      IsPullback q ((D.comap i).subschemeι ≫ g) (D.subschemeι ≫ π) p := by
  let q := (D.comapIso i).hom ≫ pullback.snd i D.subschemeι
  have h : IsPullback (D.comap i).subschemeι q i D.subschemeι :=
    (IsPullback.of_hasPullback i D.subschemeι).of_iso (D.comapIso i).symm
      (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp only [q,Iso.symm_hom,Iso.refl_hom,
      Category.comp_id,Iso.inv_hom_id_assoc]) (by simp) (by simp)
  exact ⟨q,h.flip.paste_vert pb⟩

private theorem finiteFibre {Z : Scheme.{u}} {σ : Z ⟶ S}
    [AlgebraicGeometry.IsFinite g] {i : Y ⟶ Z} (pb : IsPullback i g σ p)
    {y : S} (hy : p (IsLocalRing.closedPoint k) = y) : (σ ⁻¹' {y}).Finite := by
  have hf : Finite Y := by
    have h := g.finite_preimage_singleton (IsLocalRing.closedPoint k)
    exact Set.finite_univ_iff.mp (h.subset fun x _ => Subsingleton.elim (g x) _)
  refine (Set.finite_range i).subset fun x hx => ?_
  obtain ⟨z,hz,_⟩ := Scheme.exists_preimage_of_isPullback pb x
    (IsLocalRing.closedPoint k) ((show σ x = y from hx).trans hy.symm)
  exact ⟨z,hz⟩

private theorem flatAlong [Flat π] [LocallyOfFinitePresentation π]
    (D : X.IdealSheafData) (hd : IsEffectiveCartierDivisor D)
    {y : S} (h : IsEffectiveCartierDivisor (D.comap (π.fiberι y)))
    (z : D.subscheme) (hz : (D.subschemeι ≫ π) z = y) :
    ∃ V : D.subscheme.Opens, z ∈ V ∧
      ∀ x ∈ V, ((D.subschemeι ≫ π).stalkMap x).hom.Flat := by
  let x := D.subschemeι z
  have h' : IsEffectiveCartierDivisor (D.comap (π.fiberι (π x))) := by
    rw [show π x = y from hz]; exact h
  obtain ⟨U,hU,W,hW,hWU,hzW,a,_,ha,hflat⟩ :=
    exists_affineOpen_isRegular_ideal_eq_span_of_fibre π D x z.property
      (isLocallyPrincipal_of_isEffectiveCartierDivisor D hd x)
      ⟨⊤,trivial,isPullbackDefined_of_flat (⊤ : (π.fiber (π x)).Opens).ι _ h'⟩
  have hF := flat_resLE_subschemeι_of_ideal_eq_span π D hU hW hWU a ha hflat
  refine ⟨D.subschemeι ⁻¹ᵁ W, hzW,fun t ht => ?_⟩
  exact (RingHom.Flat.respectsIso.arrow_mk_iso_iff
    (Scheme.Hom.resLEStalkMap (D.subschemeι ≫ π) (U := U) (V := D.subschemeι ⁻¹ᵁ W)
      (fun _ h => hWU h) ⟨t,ht⟩)).mp (Flat.stalkMap _ _)

private theorem finiteFlatNear {Z : Scheme.{u}} (σ : Z ⟶ S) [IsProper σ]
    (y : S) (hfin : (σ ⁻¹' {y}).Finite)
    (hflat : ∀ z : Z, σ z = y → ∃ V : Z.Opens, z ∈ V ∧ ∀ x ∈ V, (σ.stalkMap x).hom.Flat) :
    ∃ V : S.Opens, y ∈ V ∧ AlgebraicGeometry.IsFinite (σ ∣_ V) ∧ Flat (σ ∣_ V) := by
  have hq (z : Z) (hz : σ z = y) : σ.QuasiFiniteAt z := by
    subst y
    have : Finite (σ.fiber (σ z)) := (σ.fiberHomeo (σ z)).finite_iff.mpr hfin
    exact Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mpr (isOpen_discrete _)
  choose W hW hW' using fun z : σ ⁻¹' {y} => hflat z.val z.property
  let G := σ.quasiFiniteLocus ⊓ ⨆ z, W z
  let V : S.Opens := ⟨_, (σ.isClosedMap _ G.isOpen.isClosed_compl).isOpen_compl⟩
  have hV (z : Z) (h : σ z ∈ V) : z ∈ G := by
    by_contra hz
    exact h ⟨z,hz,rfl⟩
  refine ⟨V,fun h => ?_,?_,?_⟩
  · obtain ⟨x,hx,e⟩ := h
    exact hx ⟨hq x e, Opens.mem_iSup.mpr ⟨⟨x,e⟩,hW ⟨x,e⟩⟩⟩
  · suffices LocallyQuasiFinite (σ ∣_ V) from
      AlgebraicGeometry.IsFinite.of_isProper_of_locallyQuasiFinite _
    rw [← Scheme.Hom.quasiFiniteLocus_eq_top_iff]
    refine eq_top_iff.mpr fun z _ => ?_
    have hz : σ.QuasiFiniteAt ((σ ⁻¹ᵁ V).ι z) := (hV _ z.property).1
    rw [← Scheme.Hom.quasiFiniteAt_comp_iff_of_isOpenImmersion, ← morphismRestrict_ι,
      Scheme.Hom.quasiFiniteAt_comp_iff] at hz
    exact hz
  · rw [← σ.resLE_eq_morphismRestrict (U := V)]
    apply Flat.of_stalkMap
    intro z
    obtain ⟨t, ht⟩ := Opens.mem_iSup.mp (hV z.val z.property).2
    exact (RingHom.Flat.respectsIso.arrow_mk_iso_iff
      (Scheme.Hom.resLEStalkMap σ (U := V) (V := σ ⁻¹ᵁ V) le_rfl z)).mpr (hW' t z.val ht)

theorem finiteFlatCut [Flat π] [IsProper π] [LocallyOfFinitePresentation π]
    (D : X.IdealSheafData) (hd : IsEffectiveCartierDivisor D)
    (y : S) (f : π.fiber y ⟶ Spec (.of k)) [IsProper f]
    (pb : IsPullback (π.fiberι y) f π p) (hy : p (IsLocalRing.closedPoint k) = y)
    (hY : topologicalKrullDim (π.fiber y) ≤ 1)
    (h : IsEffectiveCartierDivisor (D.comap (π.fiberι y))) :
    ∃ V : S.Opens, y ∈ V ∧ AlgebraicGeometry.IsFinite ((D.subschemeι ≫ π) ∣_ V) ∧
      Flat ((D.subschemeι ≫ π) ∣_ V) := by
  obtain ⟨q,hq⟩ := divisorSquare D pb
  have := isFinite_divisorSubscheme k f hY (D.comap (π.fiberι y))
  exact finiteFlatNear _ y (finiteFibre hq hy) (flatAlong D hd h)

theorem rankAt {Z : Scheme.{u}} {σ : Z ⟶ S} {i : Y ⟶ Z}
    (pb : IsPullback i g σ p) (V : S.Opens)
    [AlgebraicGeometry.IsFinite (σ ∣_ V)] [Flat (σ ∣_ V)]
    (h : p (IsLocalRing.closedPoint k) ∈ V) :
    AlgebraicGeometry.IsFinite g ∧ Flat g ∧
      g.finrank (IsLocalRing.closedPoint k) =
        (σ ∣_ V).finrank ⟨p (IsLocalRing.closedPoint k),h⟩ := by
  have hV : Set.range p ⊆ Set.range V.ι := by
    rintro _ ⟨a,rfl⟩
    rw [show a = IsLocalRing.closedPoint k from Subsingleton.elim _ _]
    exact ⟨⟨_,h⟩,rfl⟩
  let p' := IsOpenImmersion.lift V.ι p hV
  have hp : p' ≫ V.ι = p := IsOpenImmersion.lift_fac _ _ _
  rw [← hp] at pb
  have sq := pb.of_right' (isPullback_morphismRestrict σ V).flip
  refine ⟨MorphismProperty.of_isPullback sq inferInstance,
    MorphismProperty.of_isPullback sq inferInstance,?_⟩
  refine (Scheme.Hom.finrank_of_isPullback _ _ _ _ sq (IsLocalRing.closedPoint k)).trans ?_
  exact congrArg (σ ∣_ V).finrank (Subtype.ext (congrArg
    (fun u : Spec (.of k) ⟶ S => u (IsLocalRing.closedPoint k)) hp))

end BCHM.Foundations.FlatFamily
end

/-!
# The common degree of a section regular on two fibres

For an invertible sheaf with a section cutting both fibres properly,
the degree is the rank of the finite flat divisor over the base.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Stacks.Divisors Stacks.Morphisms
open scoped Classical
universe u
namespace BCHM.Foundations.FlatFamily
variable {X S Y : Scheme.{u}} {k K : Type u} [Field k] [Field K] {π : X ⟶ S}
    {g : Y ⟶ Spec (.of K)} {p : Spec (.of K) ⟶ S} {i : Y ⟶ X}

private theorem sectionDegree (f : X ⟶ Spec (.of k)) [IsProper f]
    (hdim : topologicalKrullDim X ≤ 1) (L : X.Modules)
    [hL : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (s : Γ(L, ⊤)) (D : X.IdealSheafData) (he : AlgebraicGeometry.zeroScheme X L s = D)
    [IsEffectiveCartierDivisor D] [AlgebraicGeometry.IsFinite (D.subschemeι ≫ f)]
    [Flat (D.subschemeι ≫ f)] :
    @invertibleCurveDegree k _ X f _ hdim L hL = ((D.subschemeι ≫ f).finrank (IsLocalRing.closedPoint k) : ℤ) := by
  let t : L.sections := L.val.sectionsMk
    (fun U => L.val.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op s) (by
      intro U V g
      change L.presheaf.map g (L.presheaf.map (homOfLE le_top).op s) =
        L.presheaf.map (homOfLE le_top).op s
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      rfl)
  have heval : t.eval (op ⊤) = s := by
    change L.presheaf.map (𝟙 (op ⊤)) s = s
    simp
  have hreg := (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X L t).mp
    (by rw [heval,he]; infer_instance)
  have h := invertibleCurveDegree_eq_finrank_cohomologyOverField_zero_unit_zeroScheme
    k f hdim L t hreg
  rw [heval,he] at h
  refine h.trans (congrArg Nat.cast ?_)
  refine (finrank_cohomologyOverField_zero_unit_eq_finrank_globalSections k (D.subschemeι ≫ f)).trans ?_
  exact ((isFiniteLocallyFreeOfRank_iff_forall_finrank_eq (D.subschemeι ≫ f) _).mp
    (isFiniteLocallyFreeOfRank_divisorSubscheme k f hdim D) (IsLocalRing.closedPoint k)).symm

private theorem degreeOnOpen (L : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (s : Γ(L, ⊤)) (V : S.Opens)
    [AlgebraicGeometry.IsFinite (((AlgebraicGeometry.zeroScheme X L s).subschemeι ≫ π) ∣_ V)]
    [Flat (((AlgebraicGeometry.zeroScheme X L s).subschemeι ≫ π) ∣_ V)]
    [IsProper g] (pb : IsPullback i g π p)
    (hdim : topologicalKrullDim Y ≤ 1) (hv : p (IsLocalRing.closedPoint K) ∈ V)
    (hc : IsEffectiveCartierDivisor ((AlgebraicGeometry.zeroScheme X L s).comap i)) :
    @invertibleCurveDegree K _ Y g _ hdim ((Scheme.Modules.pullback i).obj L)
      (Stacks.Divisors.pullback_isInvertible i L) =
      ((((AlgebraicGeometry.zeroScheme X L s).subschemeι ≫ π) ∣_ V).finrank ⟨_,hv⟩ : ℤ) := by
  obtain ⟨_,hq⟩ := divisorSquare (AlgebraicGeometry.zeroScheme X L s) pb
  obtain ⟨hfin,hflat,hr⟩ := rankAt hq V hv
  exact (sectionDegree g hdim ((Scheme.Modules.pullback i).obj L) _ _ (zeroScheme_pullback i L s)).trans (congrArg Nat.cast hr)

theorem cutDegree [IsIntegral X] [IsIntegral S] [IsLocallyNoetherian S] [Flat π] [IsProper π]
    [IsProper g] (pb : IsPullback i g π p)
    (hη : p (IsLocalRing.closedPoint K) = genericPoint S)
    (hY : topologicalKrullDim Y ≤ 1)
    (y : S) (f : π.fiber y ⟶ Spec (.of k)) [IsProper f] {q : Spec (.of k) ⟶ S}
    (pb' : IsPullback (π.fiberι y) f π q) (hy : q (IsLocalRing.closedPoint k) = y)
    (hZ : topologicalKrullDim (π.fiber y) ≤ 1) (L : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (s : Γ(L, ⊤)) (hs : s ≠ 0)
    (hc : IsEffectiveCartierDivisor ((AlgebraicGeometry.zeroScheme X L s).comap i))
    (hc' : IsEffectiveCartierDivisor ((AlgebraicGeometry.zeroScheme X L s).comap (π.fiberι y))) :
    @invertibleCurveDegree K _ Y g _ hY ((Scheme.Modules.pullback i).obj L)
      (Stacks.Divisors.pullback_isInvertible i L) =
      @invertibleCurveDegree k _ (π.fiber y) f _ hZ ((Scheme.Modules.pullback (π.fiberι y)).obj L)
        (Stacks.Divisors.pullback_isInvertible (π.fiberι y) L) := by
  let D := AlgebraicGeometry.zeroScheme X L s
  have hd : IsEffectiveCartierDivisor D := isEffectiveCartierDivisor_zeroScheme_of_ne_zero L s hs
  obtain ⟨V,hv,hfin,hflat⟩ := finiteFlatCut D hd y f pb' hy hZ hc'
  have hV : p (IsLocalRing.closedPoint K) ∈ V :=
    hη.symm ▸ (genericPoint_specializes y).mem_open V.isOpen hv
  have hV' : q (IsLocalRing.closedPoint k) ∈ V := hy.symm ▸ hv
  have : Nonempty V := ⟨⟨y,hv⟩⟩
  refine (degreeOnOpen L s V pb hY hV hc).trans
    (Eq.trans ?_ (degreeOnOpen L s V pb' hZ hV' hc').symm)
  exact congrArg Nat.cast (((D.subschemeι ≫ π) ∣_ V).isLocallyConstant_finrank.apply_eq_of_preconnectedSpace
    ⟨_,hV⟩ ⟨_,hV'⟩)

end BCHM.Foundations.FlatFamily
end

/-! Degree of a pulled-back tensor product on a possibly nonreduced fibre. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.Ample Stacks.RelativeVeryAmple
open scoped Classical
universe u
namespace BCHM.Foundations.FlatFamily
variable {X S Y : Scheme.{u}} {k K : Type u} [Field k] [Field K] {π : X ⟶ S}
    {g : Y ⟶ Spec (.of K)} {p : Spec (.of K) ⟶ S} {i : Y ⟶ X}

theorem tensorInvertible (X : Scheme.{u}) (L M : X.Modules)
    [hL : IsInvertibleModule X L] [hM : IsInvertibleModule X M] :
    IsInvertibleModule X (tensorModules X L M) :=
  @Stacks.SheafOfModules.isInvertible_tensorSheaf _ _ _ X.presheaf
    X.ringCatSheaf.property _ _ _ _ hL hM

theorem tensorDegree (g : Y ⟶ Spec (.of K)) [IsProper g] (hdim : topologicalKrullDim Y ≤ 1)
    (i : Y ⟶ X) (L M : X.Modules) [IsInvertibleModule X L] [IsInvertibleModule X M]
    [IsInvertibleModule X (tensorModules X L M)] :
    invertibleCurveDegree K g hdim ((Scheme.Modules.pullback i).obj (tensorModules X L M)) =
      invertibleCurveDegree K g hdim ((Scheme.Modules.pullback i).obj L) +
      invertibleCurveDegree K g hdim ((Scheme.Modules.pullback i).obj M) := by
  let A := (Scheme.Modules.pullback i).obj L
  let B := (Scheme.Modules.pullback i).obj M
  have h := tensorInvertible Y A B
  let e : (Scheme.Modules.pullback i).obj (tensorModules X L M) ≅ tensorModules Y A B :=
    pullbackTensorModulesIso i L M
  exact (invertibleCurveDegree_eq_of_iso K g hdim e).trans
    (@invertibleCurveDegree_tensorSheaf_eq_add K _ Y g _ hdim A B _ _ h)

end BCHM.Foundations.FlatFamily
end

/-!
# Flat constancy by moving two sections

Move a common twist and the twisted bundle to sections regular on
both fibres. Their zero schemes give finite flat covers near the closed
point. Subtraction removes the common twist.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.Ample Stacks.RelativeVeryAmple
open scoped Classical
universe u
namespace BCHM.Foundations.FlatFamily
variable {S Y : Scheme.{u}} {k K : Type u} [Field k] [Field K] {X : Variety k}
    {π : X.S ⟶ S} {g : Y ⟶ Spec (.of K)} {p : Spec (.of K) ⟶ S} {i : Y ⟶ X.S}

theorem degree_eq [IsAlgClosed k] [IsIntegral S] [IsLocallyNoetherian S] [Flat π] [IsProper π]
    [IsProper g] (pb : IsPullback i g π p)
    (hη : p (IsLocalRing.closedPoint K) = genericPoint S)
    (hY : topologicalKrullDim Y ≤ 1)
    (y : S) (f : π.fiber y ⟶ Spec (.of k)) [IsProper f] {q : Spec (.of k) ⟶ S}
    (pb' : IsPullback (π.fiberι y) f π q) (hy : q (IsLocalRing.closedPoint k) = y)
    (hZ : topologicalKrullDim (π.fiber y) ≤ 1) (L : X.S.Modules)
    [IsInvertibleModule X.S L] :
    AlgebraicGeometry.curveDegree K g hY ((Scheme.Modules.pullback i).obj L) 1 =
      AlgebraicGeometry.curveDegree k f hZ ((Scheme.Modules.pullback (π.fiberι y)).obj L) 1 := by
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian g
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace g
  have : AlgebraicGeometry.IsNoetherian Y := ⟨⟩
  have : IsLocallyNoetherian (π.fiber y) := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace (π.fiber y) := QuasiCompact.compactSpace_of_compactSpace f
  have : AlgebraicGeometry.IsNoetherian (π.fiber y) := ⟨⟩
  obtain ⟨M,hM,⟨_,s,hs,hs₁,hs₂⟩,⟨hN,t,ht,ht₁,ht₂⟩⟩ := move X i (π.fiberι y) L
  have hT := tensorInvertible X.S L M
  have a := cutDegree pb hη hY y f pb' hy hZ M s hs hs₁ hs₂
  have b := cutDegree pb hη hY y f pb' hy hZ (tensorModules X.S L M) t ht ht₁ ht₂
  have h := (tensorDegree g hY i L M).symm.trans
    (b.trans (tensorDegree f hZ (π.fiberι y) L M))
  have e := add_right_cancel (h.trans (congrArg (fun n =>
    invertibleCurveDegree k f hZ ((Scheme.Modules.pullback (π.fiberι y)).obj L) + n) a.symm))
  exact (invertibleCurveDegree_eq_curveDegree_one K g hY _).symm.trans
    (e.trans (invertibleCurveDegree_eq_curveDegree_one k f hZ _))

end BCHM.Foundations.FlatFamily
end
