module

import BCHM.Session5.DesPullback
public import BCHM.Session5.MovStrict
import BCHM.Session5.MovDegrees
import StacksFrontier.AlgebraicGeometry.Morphisms.Integral.Dimension
import StacksFrontier.AlgebraicGeometry.Variety.FibreDimension
import StacksFrontier.Topology.Dimension.Krull
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import BCHM.Session5.InFrame
public import BCHM.Session5.DesModels
public import BCHM.Session5.MovNef
import BCHM.Session1.Restriction
import StacksFrontier.AlgebraicGeometry.Chow.Vocabulary.PrincipalCycle
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
public import BCHM.Session5.DesGraph
public import BCHM.Session5.DesExceptionSign
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Removing codimension two from a normalized general fibre. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.GeneralFibre
variable {k : Type u} [Field k] {X Y W Z : Variety k}

lemma closedDim (I : X.S.IdealSheafData) :
    topologicalKrullDim I.subscheme = topologicalKrullDim (I.support : Set X.S) :=
  (I.subschemeι.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr
    (Scheme.IdealSheafData.range_subschemeι I))).isHomeomorph.topologicalKrullDim_eq

lemma finitePreimage {f : X.S ⟶ W.S} [AlgebraicGeometry.IsFinite f] {C : Set W.S} (hc : IsClosed C) :
    topologicalKrullDim (f ⁻¹' C) ≤ topologicalKrullDim C := by
  let I := Scheme.IdealSheafData.vanishingIdeal (⟨C,hc⟩ : Closeds W.S)
  have he : (I.support : Set W.S) = C := Scheme.IdealSheafData.coe_support_vanishingIdeal _
  have he' : ((I.comap f).support : Set X.S) = f ⁻¹' C := by
    rw [Scheme.IdealSheafData.support_comap,Closeds.coe_preimage,he]
  have h := topologicalKrullDim_le_of_isIntegralHom
    ((I.comapIso f).hom ≫ Limits.pullback.snd f I.subschemeι)
  rwa [closedDim,closedDim,he',he] at h

lemma codim (x : X.S) : topologicalKrullDim X.S =
    topologicalKrullDim (closure ({x} : Set X.S)) + (Order.coheight x : WithBot ℕ∞) := by
  have := NR.varietyFiniteType X
  rw [topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k X.S X.toSpec x,
    topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k X.S X.toSpec x,
    topologicalKrullDim_closure_singleton_eq_trdeg k X.S X.toSpec x,
    ringKrullDim_stalk_eq_coheight]

lemma fibreLower (g : X.S ⟶ Y.S) (hg : g ≫ Y.toSpec = X.toSpec) (x : X.S) :
    topologicalKrullDim X.S ≤ topologicalKrullDim (g ⁻¹' {g x}) + topologicalKrullDim Y.S := by
  have := NR.varietyFiniteType X
  have := NR.varietyFiniteType Y
  have h := topologicalKrullDim_le_fiber_add_imageClosure k X.toSpec Y.toSpec g hg x
  rw [closedDim] at h
  rw [← (g.fiberHomeo (g x)).isHomeomorph.topologicalKrullDim_eq]
  exact h.trans (add_le_add (topologicalKrullDimAt_le_topologicalKrullDim _) (topologicalKrullDim_subspace_le _ _))

lemma fibreUpper (g : X.S ⟶ Y.S) (hg : ProjectiveOver g) :
    ∃ O : Y.S.Opens, genericPoint Y.S ∈ O ∧ ∀ x : X.S, g x ∈ O →
      topologicalKrullDim (g ⁻¹' {g x}) + topologicalKrullDim Y.S ≤ topologicalKrullDim X.S := by
  have := NR.varietyFiniteType X
  have := NR.varietyFiniteType Y
  have := isProper_of_isProjectiveMorphism g hg.1
  by_cases h : Function.Surjective g
  · have : Surjective g := ⟨h⟩
    have hf := topologicalKrullDim_fiber_genericPoint_eq_imageClosure_sub k
      X.toSpec Y.toSpec g hg.2 _ (genericPoint_spec X.S)
    have he : topologicalKrullDim
        (Scheme.IdealSheafData.vanishingIdeal (Closeds.closure (Set.range g))).subscheme =
        topologicalKrullDim Y.S := by
      rw [closedDim,Scheme.IdealSheafData.coe_support_vanishingIdeal,Closeds.coe_closure,
        h.range_eq,closure_univ]
      exact (Homeomorph.Set.univ Y.S).isHomeomorph.topologicalKrullDim_eq
    have hgen : g (genericPoint X.S) = genericPoint Y.S := by
      obtain ⟨x,hx⟩ := h (genericPoint Y.S)
      exact ((show g (genericPoint X.S) ⤳ genericPoint Y.S from hx ▸
        (genericPoint_specializes x).map g.continuous).antisymm (genericPoint_specializes _)).eq
    rw [hgen,he] at hf
    obtain ⟨O,ho,_,_,_,_,_,hO⟩ :=
      Stacks.AlgebraicGeometry.ProperFibreDimension.exists_affineOpen_fiberDimension_le _ _ _ hf.le
    refine ⟨O,ho,fun x hx => ?_⟩
    rw [← (g.fiberHomeo (g x)).isHomeomorph.topologicalKrullDim_eq]
    refine (add_le_add (hO _ hx) le_rfl).trans ?_
    have hd := Topology.topologicalKrullDim_le_of_surjective_of_specializingMap_or_generalizingMap
      g g.continuous h (Or.inl g.isClosedMap.specializingMap)
    have hx := dimensionNat X
    have hy := dimensionNat Y
    generalize ((topologicalKrullDim X.S).unbotD 0).toNat = n at hx ⊢
    generalize ((topologicalKrullDim Y.S).unbotD 0).toNat = m at hy ⊢
    rw [hx,hy] at hd ⊢
    have hmn : m ≤ n := by exact_mod_cast hd
    rw [← Nat.cast_add,Nat.sub_add_cancel hmn]
  have hc : IsClosed (Set.range g) := g.isClosedMap.isClosed_range
  exact ⟨⟨_,hc.isOpen_compl⟩,fun hη => h (fun y =>
    (genericPoint_specializes y).mem_closed hc hη),fun x hx => (hx (Set.mem_range_self _)).elim⟩

lemma normDim (g : X.S ⟶ Y.S) (y : Y.S) (F : NormalizedFibre g y) :
    topologicalKrullDim F.F.S = topologicalKrullDim (g ⁻¹' {y}) := by
  have := F.finite
  have := F.closed
  have : Surjective F.a.f := ⟨Resolution.surjective _⟩
  exact (topologicalKrullDim_eq_of_isIntegralHom_of_surjective F.a.f).trans
    ((F.i.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr F.image)).isHomeomorph.topologicalKrullDim_eq)

lemma normPoint (g : X.S ⟶ Y.S) (y : Y.S) (F : NormalizedFibre g y) (x : F.F.S) :
    g (F.i (F.a.f x)) = y := F.image.le (Set.mem_range_self _)

lemma sliceLower (g : X.S ⟶ Y.S) (hg : g ≫ Y.toSpec = X.toSpec)
    (y : Y.S) (F : NormalizedFibre g y) (x : F.F.S) :
    topologicalKrullDim X.S ≤ topologicalKrullDim F.F.S + topologicalKrullDim Y.S := by
  have h := fibreLower g hg (F.i (F.a.f x))
  rwa [normPoint,← normDim g y F] at h

lemma sliceUpper (g : X.S ⟶ Y.S) (hg : ProjectiveOver g) (z : X.S) :
    ∃ O : Y.S.Opens, genericPoint Y.S ∈ O ∧ ∀ y ∈ O, ∀ (F : NormalizedFibre g y) (x : F.F.S),
      z ⤳ F.i (F.a.f x) →
      topologicalKrullDim (closure ({x} : Set F.F.S)) + topologicalKrullDim Y.S ≤
        topologicalKrullDim (closure ({z} : Set X.S)) := by
  obtain ⟨Z,j,hj,hc,he⟩ := pointClosure z
  let p := j ≫ g
  have hp : ProjectiveOver p := ⟨IsProjectiveMorphism.comp hj.1 hg.1,by
    rw [show p = j ≫ g from rfl,Category.assoc,hg.2,hj.2]⟩
  obtain ⟨O,hO,hu⟩ := fibreUpper p hp
  refine ⟨O,hO,fun y hy F x hx => ?_⟩
  obtain ⟨w,hw⟩ : F.i (F.a.f x) ∈ Set.range j :=
    he.ge (specializes_iff_mem_closure.mp hx)
  have hw' : p w = y := by rw [show p = j ≫ g from rfl,Scheme.Hom.comp_apply,hw,normPoint]
  have h := hu w (hw'.symm ▸ hy)
  rw [hw',(j.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr he)).isHomeomorph.topologicalKrullDim_eq] at h
  refine le_trans (add_le_add ?_ le_rfl) h
  have := F.finite
  have := F.closed
  let C := closure ({z} : Set X.S)
  have hsub : closure ({x} : Set F.F.S) ⊆ F.a.f ⁻¹' (F.i ⁻¹' C) :=
    closure_minimal (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hx))
      ((isClosed_closure.preimage F.i.continuous).preimage F.a.f.continuous)
  refine (topologicalKrullDim_le_of_subset hsub).trans
    ((finitePreimage (isClosed_closure.preimage F.i.continuous)).trans ?_)
  have hset : F.i '' (F.i ⁻¹' C) = j '' (p ⁻¹' {y}) := by
    rw [Set.image_preimage_eq_inter_range,F.image]
    have hpre : p ⁻¹' {y} = j ⁻¹' (g ⁻¹' {y}) := rfl
    rw [hpre,Set.image_preimage_eq_inter_range,he,Set.inter_comm]
  rw [(F.i.isEmbedding.homeomorphImage _).isHomeomorph.topologicalKrullDim_eq,hset,
    ← (j.isEmbedding.homeomorphImage _).isHomeomorph.topologicalKrullDim_eq]

end BCHM.NV.GeneralFibre
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.GeneralFibre
variable {k : Type u} [Field k] {X Y : Variety k}

lemma avoids (g : X.S ⟶ Y.S) (hg : ProjectiveOver g) (U : X.S.Opens) (d : ℕ)
    (hu : ∀ x : X.S, Order.coheight x ≤ d → x ∈ U) :
    VeryGeneral Y fun y => ∀ (F : NormalizedFibre g y) (x : F.F.S),
      Order.coheight x ≤ d → F.i (F.a.f x) ∈ U := by
  have := X.compact
  have : AlgebraicGeometry.IsNoetherian X.S := {}
  obtain ⟨S,hs,hc,hi,he⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible
    U.isOpen.isClosed_compl
  have : Finite S := hs.to_subtype
  choose z hz using fun i : S => QuasiSober.sober (hi i.val i.property) (hc i.val i.property)
  choose O hO hub using fun i => sliceUpper g hg (z i)
  let V : Y.S.Opens := ⟨⋂ i,(O i : Set Y.S),isOpen_iInter_of_finite fun i => (O i).isOpen⟩
  have hv : genericPoint Y.S ∈ V := Set.mem_iInter.mpr hO
  refine ⟨fun _ => (V : Set Y.S)ᶜ,fun _ => ⟨V.isOpen.isClosed_compl,
    fun h => h.ge (Set.mem_univ _) hv⟩,fun y _ hy F x hx => ?_⟩
  have hv' : y ∈ V := not_not.mp (hy 0)
  by_contra h
  obtain ⟨C,hC,hx'⟩ := Set.mem_sUnion.mp (he.le h)
  let i : S := ⟨C,hC⟩
  have hz' : d+1 ≤ Order.coheight (z i) := by
    apply (ENat.add_one_le_iff (by simp : (d : ℕ∞) ≠ ⊤)).mpr
    by_contra! h'
    have hZ : z i ∈ C := (hz i).def.le (subset_closure (Set.mem_singleton _))
    exact he.ge (Set.mem_sUnion.mpr ⟨C,hC,hZ⟩) (hu _ h')
  have hle := hub i y (Set.mem_iInter.mp hv' i) F x ((hz i).specializes hx')
  have hlt : topologicalKrullDim X.S + 1 ≤ topologicalKrullDim X.S := by
    calc
      _ ≤ topologicalKrullDim F.F.S + topologicalKrullDim Y.S + 1 :=
        add_le_add (sliceLower g hg.2 y F x) le_rfl
      _ = topologicalKrullDim (closure ({x} : Set F.F.S)) + topologicalKrullDim Y.S +
          ((Order.coheight x : WithBot ℕ∞) + 1) := by rw [codim x]; ac_rfl
      _ ≤ topologicalKrullDim (closure ({z i} : Set X.S)) + (Order.coheight (z i) : WithBot ℕ∞) :=
        add_le_add hle (by exact_mod_cast (add_le_add hx le_rfl).trans hz')
      _ = _ := (codim _).symm
  rw [dimensionNat X] at hlt
  generalize ((topologicalKrullDim X.S).unbotD 0).toNat = n at hlt
  exact Nat.not_succ_le_self n (by exact_mod_cast hlt)

end BCHM.NV.GeneralFibre
end

/-! The trace of a Cartier restriction in a commutative diagram agrees
in codimension one with the restriction of the trace. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.GeneralFibre
open Session1
variable {k : Type u} [Field k] {X Y Z U W F T V : Variety k}

lemma generic (b : Modification Y X) : b.f (genericPoint Y.S) = genericPoint X.S := by
  have h := b.birational.bijOn.mapsTo
    (show genericPoint Y.S ∈ genericPoints Y.S from by rw [genericPoints_eq_singleton];rfl)
  rwa [genericPoints_eq_singleton,Set.mem_singleton_iff] at h

lemma fibreIso (g : X.S ⟶ V.S) (hg : ProjectiveOver g)
    (b : Modification Y X) (hx : IsNormal X.S) :
    VeryGeneral V fun y => ∀ (F : NormalizedFibre g y) (x : F.F.S), Order.coheight x ≤ 1 →
      IsoAt b.f (F.i (F.a.f x)) := by
  obtain ⟨U,hU⟩ := greatestIsoOpen b.f
  have h (x : X.S) (hx' : Order.coheight x ≤ (1 : ℕ)) : x ∈ U := by
    simp only [Nat.cast_one] at hx'
    have hi : IsoAt b.f x := by
      rcases hx'.eq_or_lt with h|h
      · exact b.isoAtPrime hx ⟨x,h⟩
      have h₀ : Order.coheight x = 0 := by
        by_contra hn
        have hl := lt_of_le_of_ne (show 0 ≤ Order.coheight x from bot_le) (Ne.symm hn)
        have h₁ : 1 ≤ Order.coheight x := by
          simpa using (ENat.add_one_le_iff (by decide : (0:ℕ∞) ≠ ⊤)).mpr hl
        exact h.not_ge h₁
      have hη : x = genericPoint X.S :=
        ((genericPoint_specializes x).antisymm ((Order.coheight_eq_zero.mp h₀)
          (genericPoint_specializes x))).eq.symm
      have := isProper_of_isProjectiveMorphism b.f b.projective.1
      obtain ⟨O,⟨y,hy⟩,hi⟩ := isoOpenOfBirational b.f b.birational
      exact ⟨O,hη.symm ▸ (genericPoint_specializes y).mem_open O.isOpen hy,hi⟩
    obtain ⟨O,ho,hi⟩ := hi
    exact hU.2 hi ho
  exact (avoids g hg U 1 h).imp (fun y hy F x hx => ⟨U,hy F x (by simpa),hU.1⟩)

lemma afterMod (b : Modification Z Y) (f : Y.S ⟶ X.S) {s : X.F} {t : Y.F}
    (h : RestrictsFunction f s t) : RestrictsFunction (b.f ≫ f) s (b.pull t) := by
  let η := genericPoint Z.S
  have hh : ∃ u : X.S.presheaf.stalk (f (b.f η)),
      algebraMap (X.S.presheaf.stalk (f (b.f η))) X.S.functionField u = s ∧
      algebraMap (Y.S.presheaf.stalk (b.f η)) Y.S.functionField (f.stalkMap (b.f η) u) = t := by
    unfold η
    rw [generic]
    obtain ⟨u,hu,rfl⟩ := h
    refine ⟨u,hu,?_⟩
    change Y.S.presheaf.stalkSpecializes (specializes_refl _) _ = _
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    rfl
  obtain ⟨u,hu,hv⟩ := hh
  refine ⟨u,hu,?_⟩
  rw [Scheme.Hom.stalkMap_comp,← hv]
  have h := b.pull_stalk η (f.stalkMap (b.f η) u)
  change Z.S.presheaf.stalkSpecializes (specializes_refl (genericPoint Z.S)) _ = _ at h
  rw [TopCat.Presheaf.stalkSpecializes_refl] at h
  exact h

lemma beforeMod (b : Modification Y X) (f : Z.S ⟶ Y.S) {s : X.F} {t : Z.F}
    (h : RestrictsFunction (f ≫ b.f) s t) : RestrictsFunction f (b.pull s) t := by
  obtain ⟨u,hu,hv⟩ := h
  refine ⟨b.f.stalkMap _ u,(b.pull_stalk _ u).trans (congrArg b.pull hu),?_⟩
  rw [Scheme.Hom.stalkMap_comp] at hv
  exact hv

lemma traceEquation (b : Modification Y W) (hw : IsNormal W.S)
    {D : Divisor Y} {B : Divisor W} (h : PushesTo b D B)
    {y : Y.S} {s : Y.F} (hy : IsoAt b.f (b.f y)) (hs : LocalEquation D y s) :
    LocalEquation B (b.f y) (b.pull.symm s) := by
  have := isProper_of_isProjectiveMorphism b.f b.projective.1
  obtain ⟨O,ho,hi⟩ := hy
  obtain ⟨U,hu,hs,he⟩ := hs
  let V : W.S.Opens := ⟨_,(b.f.isClosedMap _ U.isOpen.isClosed_compl).isOpen_compl⟩
  have hv : b.f y ∈ V := by
    rintro ⟨z,hz,h⟩
    let z' : (b.f ⁻¹ᵁ O).toScheme := ⟨z,show b.f z ∈ O by rwa [h]⟩
    let y' : (b.f ⁻¹ᵁ O).toScheme := ⟨y,ho⟩
    have h' : (b.f ∣_ O) z' = (b.f ∣_ O) y' := by
      apply O.ι.isOpenEmbedding.injective
      rw [← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,morphismRestrict_ι]
      exact h
    have he : z = y := congrArg Subtype.val ((b.f ∣_ O).homeomorph.injective h')
    exact hz (he.symm ▸ hu)
  refine ⟨V,hv,(map_ne_zero _).mpr hs,fun Q hQ => ?_⟩
  obtain ⟨F,hF⟩ := liftPrime b hw Q
  have hu' : F.val ∈ U := by
    by_contra hn
    exact hQ ⟨F.val,hn,hF⟩
  have ho := Resolution.ord_pull b hw F.val (by rw [hF,Q.property]) (b.pull.symm s)
  rw [b.pull.apply_symm_apply,hF] at ho
  rw [← h Q F hF,he F hu',ord,ord,ho]

end BCHM.NV.GeneralFibre
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.GeneralFibre
open Session1
variable {k : Type u} [Field k] {Y Z W F T : Variety k}
variable {b : Modification Y W} {c : Modification Y Z}
variable {a : Modification T F} {e : F.S ⟶ W.S} {r : T.S ⟶ Z.S}

def Square (b : Modification Y W) (c : Modification Y Z) (a : Modification T F)
    (e : F.S ⟶ W.S) (r : T.S ⟶ Z.S) : Prop :=
  (∀ x : F.S, Order.coheight x ≤ 1 → IsoAt b.f (e x)) ∧
    ∃ (R : Variety k) (u : Modification R T) (v : R.S ⟶ Y.S),
      v ≫ b.f = u.f ≫ a.f ≫ e ∧ v ≫ c.f = u.f ≫ r

lemma Square.ratio (h : Square b c a e r) {s : Z.F} {t : F.F} {w : T.F}
    (hs : RestrictsFunction e (b.pull.symm (c.pull s)) t)
    (hw : RestrictsFunction r s w) : a.pull t = w := by
  obtain ⟨_,R,u,v,hb,hc⟩ := h
  have h₁ := afterMod u _ (afterMod a _ hs)
  have h₂ := afterMod u _ hw
  rw [← hb] at h₁
  rw [← hc] at h₂
  have h₃ := beforeMod b _ h₁
  rw [b.pull.apply_symm_apply] at h₃
  exact u.pull.injective (restrict_unique h₃ (beforeMod c _ h₂))

lemma Square.frame (h : Square b c a e r)
    (hw : IsNormal W.S) (hy : IsNormal Y.S) (hz : IsNormal Z.S)
    {D : Divisor Z} {L : Divisor Y} {B : Divisor W} (hd : Cartier D)
    (hl : PullsTo c D L) (hb : PushesTo b L B)
    (y : T.S) (h₀ : Order.coheight (a.f y) ≤ 1)
    {s : Z.F} (hs : LocalEquation D (r y) s) :
    LocalEquation B (e (a.f y)) (b.pull.symm (c.pull s)) := by
  obtain ⟨hi,R,u,v,hb',hc⟩ := h
  obtain ⟨z,rfl⟩ := Resolution.surjective u y
  have he : b.f (v z) = e (a.f (u.f z)) :=
    congrArg (fun f : R.S ⟶ W.S => f z) hb'
  have he' : c.f (v z) = r (u.f z) := congrArg (fun f : R.S ⟶ Z.S => f z) hc
  rw [← he]
  refine traceEquation b hw hb (by rw [he];exact hi _ h₀) ?_
  exact pullEquation hz hy hd hl (by rwa [he'])

lemma Square.push (h : Square b c a e r)
    (hw : IsNormal W.S) (hy : IsNormal Y.S) (hz : IsNormal Z.S) (hf : IsNormal F.S)
    {D : Divisor Z} {L : Divisor Y} {B : Divisor W}
    (hl : PullsTo c D L) (hb : PushesTo b L B) (hB : Cartier B)
    {s : Z.F} {G : Divisor T} (hG : InFrame r D s G) :
    ∃ E, RestrictsCartier e B E ∧ PushesTo a G E := by
  let t := b.pull.symm (c.pull s)
  have h₀ : Order.coheight (a.f (genericPoint T.S)) ≤ 1 := by
    rw [generic,Order.coheight_eq_zero.mpr
      (show IsMax (genericPoint F.S) from fun _ _ => genericPoint_specializes _)]
    exact zero_le_one
  have ht := h.frame hw hy hz hG.1 hl hb _ h₀ hG.2.2.1
  rw [generic] at ht
  obtain ⟨E,hE⟩ := InFrame.exists hw hB ht
  refine ⟨E,hE.restrict,fun P Q hQ => ?_⟩
  obtain ⟨d,hd⟩ := frames_of_cartier hG.1 (r Q.val)
  have he := h.frame hw hy hz hG.1 hl hb Q.val (by rw [hQ,P.property]) hd
  rw [hQ] at he
  obtain ⟨w,hw',_,he'⟩ := hE.2.2.2 P _ he
  obtain ⟨v,hv,_,hv'⟩ := hG.2.2.2 Q _ hd
  rw [← map_div₀,← map_div₀] at hw'
  have hval := h.ratio hw' hv
  have ho := Resolution.ord_pull a hf Q.val (by rw [hQ,P.property]) w
  rw [hval,hQ] at ho
  rw [he',hv',ord,ord,ho]

end BCHM.NV.GeneralFibre
end
