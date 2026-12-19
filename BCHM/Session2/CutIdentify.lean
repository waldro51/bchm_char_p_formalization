module
public import BCHM.Session2.CutBounds
import BCHM.Session2.Identification
import BCHM.Session2.ChartOpen
import BCHM.Session2.RestrictedOrders
import BCHM.Session2.ResolutionProduct
import BCHM.Session2.Uniform
import BCHM.Session3.AmpleModels
import BCHM.Session1.Linear
import BCHM.Divisors
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.Tactic.Linarith

/-! Identification of the cut on both targets. The graph has equal
polarizations. Descending both projections gives the isomorphism, and
comparison on the identity graph matches the actual rational frames. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Comparison.Cuts
open Resolution
variable {k : Type u} [Field k] {X Y W : Variety k} {D : TwoFloors X W}
  {L M : Prime X} {C : Crossing D} {G J : Cut C} {R : Side C L} {U : Side C M}
  {ht : Retained C}

theorem Measured.surj (h : Measured ht G) :
    Function.Surjective (G.π.stalkMap (genericPoint G.G.S)) := by
  apply (atMap_onto _ _ h.centre).mp
  intro b
  obtain ⟨z,hz⟩ := G.onto b
  rw [h.map] at hz
  exact ⟨back ht z,hz⟩

theorem Measured.evaluateOver (h : Measured ht G) (a : Modification Y G.G)
    (z : X.S.presheaf.stalk C.x) :
    a.pull (G.res z) = atMap (a.f ≫ G.π) _
      ((congrArg G.π (Refinement.generic a)).trans h.centre) (back ht z) := by
  rw [pull_generic,h.map,atMap_comp G.π a.f _ (Refinement.generic a) h.centre]
  rfl

theorem identify (hG : Measured ht G) (hJ : Measured ht J)
    (A : Witness R G G.H) (B : Witness U J J.H) :
    ∃ e : G.G.S ≅ J.G.S, e.hom ≫ J.π = G.π := by
  obtain ⟨Z,i,hi,hk,hz⟩ := closureModel (D.f.f C.x)
  obtain ⟨r,hr⟩ := toClosure hi hk hz G.π G.projective hG.centre hG.surj
  obtain ⟨s,hs⟩ := toClosure hi hk hz J.π J.projective hJ.centre hJ.surj
  obtain ⟨V,c,d,hcd,_⟩ := graph r s
  obtain ⟨T,t,hw,_⟩ := normalization V
  let a := compose c t
  let b := compose d t
  have he : a.f ≫ G.π = b.f ≫ J.π := by
    change (t.f ≫ c.f) ≫ G.π = (t.f ≫ d.f) ≫ J.π
    simp only [← hr,← hs,Category.assoc]
    rw [← Category.assoc c.f,hcd,Category.assoc]
  have eq (z : X.S.presheaf.stalk C.x) : a.pull (G.res z) = b.pull (J.res z) := by
    rw [hG.evaluateOver,hJ.evaluateOver,atMap_congr he _
      ((congrArg G.π (Refinement.generic a)).trans hG.centre)
      ((congrArg J.π (Refinement.generic b)).trans hJ.centre)]
  obtain ⟨P,hp,_,_⟩ := pullbackExists G.normal hw a G.H (Session1.ampleReal hG.ample)
  obtain ⟨Q,hq,_,_⟩ := pullbackExists J.normal hw b J.H (Session1.ampleReal hJ.ample)
  have heq : P = Q := by
    ext E
    exact le_antisymm (A.compare B a b hw eq E hJ.index (hp E) (hq E))
      (B.compare A b a hw (fun z => (eq z).symm) E hG.index (hq E) (hp E))
  subst Q
  obtain ⟨f,hf⟩ := factorPolarization a b hw G.normal J.normal J.π D.affine hG.index hJ.index
    hJ.ample hp hq
  obtain ⟨g,hg⟩ := factorPolarization b a hw J.normal G.normal G.π D.affine hJ.index hG.index
    hG.ample hq hp
  have := Session3.Models.epi_modification a
  have := Session3.Models.epi_modification b
  have hfg : f ≫ g = 𝟙 _ := by rw [← cancel_epi a.f,← Category.assoc,hf,hg,Category.comp_id]
  have hgf : g ≫ f = 𝟙 _ := by rw [← cancel_epi b.f,← Category.assoc,hg,hf,Category.comp_id]
  exact ⟨⟨f,g,hfg,hgf⟩,show f ≫ _ = _ by
    rw [← cancel_epi a.f,← Category.assoc,hf,he]⟩

theorem same (hG : Measured ht G) (A : Witness R G G.H)
    {H : Divisor G.G} (B : Witness U G H) (hq : QCartier H) (hc : RCartier H) :
    G.H = H := by
  let a := Modification.identity G.G
  ext E
  obtain ⟨d,hd,_⟩ := pullbackCoeffUnique G.normal G.normal a E G.H (Session1.ampleReal hG.ample)
  obtain ⟨d',hd',_⟩ := pullbackCoeffUnique G.normal G.normal a E H hc
  rw [← identityCoeff _ _ hd,← identityCoeff _ _ hd']
  exact le_antisymm (A.compare B a a G.normal (fun _ => rfl) E hq hd hd')
    (B.compare A a a G.normal (fun _ => rfl) E hG.index hd' hd)

theorem move (e : G.G.S ≅ J.G.S) (he : e.hom ≫ J.π = G.π)
    {F : Prime U.T} (ν : Normalization F J.G) :
    ∃ μ : Normalization F G.G, μ.ι = e.hom ≫ ν.ι := by
  have hη : e.hom (genericPoint G.G.S) = genericPoint J.G.S := by
    refine IsGenericPoint.eq ?_ (genericPoint_spec J.G.S)
    have h : Function.Surjective e.hom := e.hom.homeomorph.surjective
    have h' := (genericPoint_spec G.G.S).image e.hom.continuous
    rw [Set.image_univ,h.range_eq,closure_univ] at h'
    exact h'
  have := ν.finite
  refine ⟨⟨e.hom ≫ ν.ι,inferInstance,G.normal,?_,?_,?_⟩,rfl⟩
  · rw [Category.assoc,ν.overK,← J.projective.2,← Category.assoc,he,G.projective.2]
  · rw [Scheme.Hom.comp_apply,hη,ν.generic]
  · intro b
    have hs : Function.Surjective ((e.hom ≫ ν.ι).stalkMap (genericPoint G.G.S)) := by
      rw [Scheme.Hom.stalkMap_comp]
      have hh : Function.Surjective (ν.ι.stalkMap (e.hom (genericPoint G.G.S))) := by
        rw [hη]
        exact onto ν
      exact (ConcreteCategory.bijective_of_isIso (e.hom.stalkMap (genericPoint G.G.S))).2.comp hh
    obtain ⟨u,hu⟩ := hs b
    exact ⟨_,u,rfl,hu⟩

theorem transport (hG : Measured ht G) (A : Witness R G G.H)
    (hu : U.Valid) {F : Prime U.T} (hf : MarkedSide U F)
    {i j : ℤ} {f : X.F} (ho : OtherDivisor U i j f F.divisor)
    (ν : Normalization F J.G) (hv : ν.ι ≫ U.π = J.π)
    (hi : ∀ y : J.G.S, Order.coheight y ≤ 1 → ν.ι y ∉ U.I.support)
    (e : G.G.S ≅ J.G.S) (he : e.hom ≫ J.π = G.π) : G.OnSide U i j f := by
  obtain ⟨μ,hμ⟩ := move e he ν
  have hπ : μ.ι ≫ U.π = G.π := by rw [hμ,Category.assoc,hv,he]
  obtain ⟨H,hh,hq,hc⟩ := restrictionExists U.normal μ hu.1 hf.2.1
  obtain ⟨Q,hQ,_,_⟩ := restrictionExists U.normal μ hu.2.2.1 hf.2.2.1
  have h (a : X.F) (b : G.G.F) (ha : G.reduces a b) :
      ∃ c : U.U.F, RestrictsFunction U.ν.ι a c ∧ RestrictsFunction μ.ι (U.field c) b := by
    obtain ⟨z,rfl,rfl⟩ := ha
    rw [hG.map,RingHom.comp_apply,← atMap_congr hπ _
      ((congrArg U.π μ.generic).trans hf.2.2.2.1) hG.centre]
    exact evaluate U ht hf.2.2.2.1 μ z
  let B : Witness U G H := ⟨hu,F,μ,hf.2.1,hf.2.2.2.2 _ (subset_closure (Set.mem_singleton _))
    (by rw [F.property];norm_num),hh,h⟩
  have hH := same hG A B hq hc
  have hpr := relation U hu μ hf.2.1 hf.2.2.1 hh hQ (h _ _ hG.reduces)
  have hshift : G.Q = Q := by
    ext P
    have hh' := (hG.principal.2 P).trans (hpr.2 P).symm
    rw [hH,Finsupp.add_apply,Finsupp.add_apply,add_left_inj,
      Finsupp.smul_apply,Finsupp.smul_apply,nsmul_eq_mul,nsmul_eq_mul] at hh'
    exact mul_left_cancel₀ (Nat.cast_pos.mpr C.positive : 0 < (C.h:ℝ)).ne' hh'
  refine ⟨F,μ,hπ,ho,hf.1,?_,hH.symm ▸ hh,hshift.symm ▸ hQ,h⟩
  intro y hy
  rw [hμ,Scheme.Hom.comp_apply]
  apply hi
  have hy' := ringKrullDim_eq_of_ringEquiv
    (asIso (e.hom.stalkMap y)).commRingCatIsoToRingEquiv
  rw [ringKrullDim_stalk_eq_coheight,ringKrullDim_stalk_eq_coheight] at hy'
  exact (WithBot.coe_injective hy').le.trans hy

end BCHM.Comparison.Cuts
end
