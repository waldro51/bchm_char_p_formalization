module

public import BCHM.Session5.CutDown
public import BCHM.Session5.GraphOpen
public import BCHM.Session5.MovGeneral
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.Variety.Curve.ModificationCurve
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-! Curves through a very general point stay in the regular part of a
proper fibre. Only components meeting the isomorphism locus matter. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NR.Cut
open NV
variable {k : Type u} [Field k] {X W : Variety k}

theorem extendOpen (O U : W.S.Opens) (h : ∀ w : W.S, w ∈ O → Order.coheight w ≤ 1 → w ∈ U) :
    ∃ V : W.S.Opens, (∀ w : W.S, Order.coheight w ≤ 1 → w ∈ V) ∧
      ∀ w : W.S, w ∈ O → w ∈ V → w ∈ U := by
  have := W.compact
  have : AlgebraicGeometry.IsNoetherian W.S := {}
  obtain ⟨S,hs,hc,hi,he⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible
    U.isOpen.isClosed_compl
  let T := {s ∈ S | (s ∩ (O : Set W.S)).Nonempty}
  have ht : T.Finite := hs.subset (fun _ h => h.1)
  have hcl : IsClosed (⋃ s ∈ T, s) := ht.isClosed_biUnion fun s hs => hc s hs.1
  refine ⟨⟨_,hcl.isOpen_compl⟩,fun w hw hm => ?_,fun w hw hm => ?_⟩
  · obtain ⟨s,hs,hw'⟩ := Set.mem_iUnion₂.mp hm
    obtain ⟨v,hv,ho⟩ := hs.2
    obtain ⟨t,ht⟩ := QuasiSober.sober (hi s hs.1) (hc s hs.1)
    have hle : w ≤ t := Scheme.le_iff_specializes.mpr (ht.specializes hw')
    have hu := h t ((ht.specializes hv).mem_open O.isOpen ho)
      ((Order.coheight_anti hle).trans hw)
    exact he.ge (Set.mem_sUnion.mpr ⟨s,hs.1,ht.def.le (subset_closure (Set.mem_singleton _))⟩) hu
  · by_contra hout
    obtain ⟨s,hs,hw'⟩ := Set.mem_sUnion.mp (he.le hout)
    exact hm (Set.mem_iUnion₂.mpr ⟨s,⟨hs,w,hw',hw⟩,hw'⟩)

theorem overRegular (hn : IsNormal X.S) (a : Modification W X) {O : X.S.Opens}
    (hi : IsIso (a.f ∣_ O)) {R : X.S.Opens} (hr : genericPoint X.S ∈ R)
    (hreg : ∀ x, x ∈ R ↔ IsRegularLocalRing (X.S.presheaf.stalk x)) :
    ∃ V : W.S.Opens, (∀ w : W.S, Order.coheight w ≤ 1 → w ∈ V) ∧
      ∀ w : W.S, a.f w ∈ O → w ∈ V → a.f w ∈ R := by
  apply extendOpen (a.f ⁻¹ᵁ O) (a.f ⁻¹ᵁ R)
  intro w hw h
  let z : (a.f ⁻¹ᵁ O).toScheme := ⟨w,hw⟩
  have hc : Order.coheight (a.f w) ≤ 1 := calc
    _ = Order.coheight ((a.f ∣_ O) z) := by
      rw [← morphismRestrict_base_coe a.f O z]
      exact coheight_eq_of_isOpenImmersion O.ι
    _ = Order.coheight z := coheight_eq_of_isOpenImmersion (a.f ∣_ O)
    _ = Order.coheight w := (coheight_eq_of_isOpenImmersion (a.f ⁻¹ᵁ O).ι).symm
    _ ≤ _ := h
  change a.f w ∈ R
  by_cases h0 : Order.coheight (a.f w) = 0
  · exact (Scheme.le_iff_specializes.mp ((Order.coheight_eq_zero.mp h0)
      (Scheme.le_iff_specializes.mpr (genericPoint_specializes _)))).mem_open R.isOpen hr
  have : IsDiscreteValuationRing (X.S.presheaf.stalk (a.f w)) :=
    primeStalkDVR hn ⟨_,hc.antisymm (ENat.one_le_iff_ne_zero.mpr h0)⟩
  exact (hreg _).mpr inferInstance

theorem transport (G : Graph X) {O : X.S.Opens} {V : G.Y.S.Opens} (ho : G.ProperOpen O V)
    {y : G.Y.S} (hy : y ∈ V) (F : NormalizedFibre G.q y)
    (C : Curve F.F) :
    ∃ D : Curve X, (∀ t : F.F.S, Meets C t → Meets D (G.p.f (F.i (F.a.f t)))) ∧
      Set.range D.f ⊆ G.fibre y ∧
      ∀ z ∈ Set.range D.f, ∃ t, z = G.p.f (F.i (F.a.f (C.f t))) := by
  have := F.finite
  have := F.closed
  have hq (z : F.F.S) : G.q (F.i (F.a.f z)) = y := F.image.le (Set.mem_range_self _)
  have hi (z : F.F.S) : G.p.f (F.i (F.a.f z)) ∈ O := by
    change F.i (F.a.f z) ∈ G.p.f ⁻¹ᵁ O
    rw [ho.2.2]
    exact show G.q _ ∈ V from (hq z).symm ▸ hy
  let f := C.f ≫ F.a.f ≫ F.i ≫ G.p.f
  have hk : f ≫ X.toSpec = C.T.toSpec := by
    simp only [f,Category.assoc,G.p.projective.2,F.overK,F.a.projective.2,C.overK]
  have hne : ∃ x y, f x ≠ f y := by
    by_contra! he
    obtain ⟨u,v,huv⟩ := C.nonconstant
    apply huv
    apply isPreconnected_univ.constant_of_mapsTo
      (F.a.f.isDiscrete_preimage_singleton (F.a.f (C.f u))) C.f.continuous.continuousOn _ trivial trivial
    intro t _
    exact F.i.isClosedEmbedding.injective
      (pointUnique ⟨O,hi (C.f u),ho.2.1⟩ (he t u))
  refine ⟨⟨C.T,C.normal,C.dim,C.proper,f,hk,hne⟩,?_,?_,?_⟩
  · rintro _ ⟨t,rfl⟩
    exact ⟨t,rfl⟩
  · rintro _ ⟨t,rfl⟩
    exact ⟨_,hq (C.f t),rfl⟩
  · rintro _ ⟨t,rfl⟩
    exact ⟨t,rfl⟩

theorem throughPoint [Uncountable k] (hn : IsNormal X.S)
    (L : Divisor X) (G : Graph X) (hg : G.Reduction L)
    (hd : topologicalKrullDim G.Y.S < topologicalKrullDim X.S)
    (reg : ∃ R : X.S.Opens, genericPoint X.S ∈ R ∧
      ∀ x, x ∈ R ↔ IsRegularLocalRing (X.S.presheaf.stalk x))
    (norm : ∀ y : G.Y.S, IsClosed ({y} : Set G.Y.S) → IsIrreducible (G.q ⁻¹' {y}) →
      Nonempty (NormalizedFibre G.q y))
    (low : ∀ (y : G.Y.S) (F : NormalizedFibre G.q y) (_ : F.F.S),
      topologicalKrullDim G.Γ.S ≤ topologicalKrullDim F.F.S + topologicalKrullDim G.Y.S)
    (avoidBad : ∀ U : G.Γ.S.Opens, (∀ w : G.Γ.S, Order.coheight w ≤ (1 : ℕ) → w ∈ U) →
      VeryGeneral G.Y fun y => ∀ (F : NormalizedFibre G.q y) (x : F.F.S),
        Order.coheight x ≤ (1 : ℕ) → F.i (F.a.f x) ∈ U) :
    VeryGeneral X (fun x => ∃ C : Curve X, Meets C x ∧ degree C L = 0 ∧
      ∀ y : C.T.S, IsRegularLocalRing (X.S.presheaf.stalk (C.f y))) := by
  obtain ⟨O,V,ho,good,hx⟩ := hg
  obtain ⟨R,hη,hreg⟩ := reg
  obtain ⟨U,hu,hU⟩ := overRegular hn G.p ho.2.1 hη hreg
  have hR : VeryGeneral X fun x => x ∈ R :=
    ⟨fun _ => (R : Set X.S)ᶜ,fun _ => ⟨R.isOpen.isClosed_compl,
      fun e => e.ge (Set.mem_univ _) hη⟩,fun _ _ h => not_not.mp (h 0)⟩
  have hy := avoidBad U (by simpa using hu)
  have hw := (hy.pull G.q G.proj.2 G.surj.denseRange).push
    G.p.f G.p.projective.2 (Resolution.surjective G.p).denseRange
  apply ((hx.inter hR).inter hw).imp
  rintro _ ⟨⟨⟨hx,_⟩,hr⟩,w,hcl,rfl,hw'⟩
  have hv : G.q w ∈ V := by
    change w ∈ G.q ⁻¹ᵁ V
    rw [← ho.2.2]
    exact hx
  have hc := NR.closedImage G.q G.proj.2 w hcl
  obtain ⟨hir,hzero⟩ := good.2.2 _ hv hc
  obtain ⟨F⟩ := norm _ hc hir
  obtain ⟨t,ht⟩ := F.image.ge (show w ∈ G.q ⁻¹' {G.q w} from rfl)
  obtain ⟨u,hu'⟩ := Resolution.surjective F.a t
  have := F.F.compact
  obtain ⟨z,hz,hcz⟩ := (hcl.preimage (F.a.f ≫ F.i).continuous).exists_closed_singleton
    ⟨u,show F.i (F.a.f u) = w from (congrArg F.i hu').trans ht⟩
  change F.i (F.a.f z) = w at hz
  have hd' : 0 < topologicalKrullDim F.F.S := by
    have := isProper_of_isProjectiveMorphism _ G.p.projective.1
    have h := low _ F z
    rw [G.p.birational.topologicalKrullDim_eq_of_isClosedMap G.p.f.isClosedMap] at h
    by_contra! hm
    exact hd.not_ge (h.trans (by simpa using add_le_add hm (le_refl (topologicalKrullDim G.Y.S))))
  let R' := (F.a.f ≫ F.i ≫ G.p.f) ⁻¹ᵁ R
  have hr' : z ∈ R' := show G.p.f (F.i (F.a.f z)) ∈ R from hz.symm ▸ hr
  have hr'' (a : F.F.S) (ha : Order.coheight a ≤ 1) : a ∈ R' := by
    apply hU (F.i (F.a.f a)) _ (hw' F a (by simpa using ha))
    change F.i (F.a.f a) ∈ G.p.f ⁻¹ᵁ O
    rw [ho.2.2]
    have he : G.q (F.i (F.a.f a)) = G.q w := F.image.le (Set.mem_range_self _)
    exact show G.q _ ∈ V from he.symm ▸ hv
  obtain ⟨C,hmeet,hreg'⟩ := curve F.proper hd' hcz R' hr' hr''
  obtain ⟨D,hm,hs,hsub⟩ := transport G ho hv F C
  exact ⟨D,by simpa only [hz] using hm z hmeet,hzero D hs,fun y => (hreg _).mp (by
    obtain ⟨s,hs'⟩ := hsub _ (Set.mem_range_self y)
    rw [hs']
    exact hreg' s)⟩

end BCHM.NR.Cut
end
