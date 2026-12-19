module

public import BCHM.Session1.SystemsOrders
public import BCHM.Session1.SystemsTwists
public import BCHM.Session1.IntegralChange
public import BCHM.Session1.Ordinary
public import BCHM.Steps
public import BCHM.Applications
import BCHM.Session1.FrameRelations
import BCHM.Session1.Restriction
import BCHM.Session2.ResolutionProduct
import Mathlib.Tactic.Ring
import BCHM.Session2.AdjunctionRestriction
import BCHM.Session2.AdjunctionRelation
import BCHM.Session2.Lower
import BCHM.Session2.ResolutionGraph
import BCHM.Session3.GStepsStein
import BCHM.Session3.GStepsSupport
import BCHM.Session1.SystemsExtract
import BCHM.Session1.SystemsMarkCentre
import BCHM.Session1.SystemsMarkAdjunction
import Mathlib.Order.Preorder.Finite
import BCHM.Session4.StageRestrict
import BCHM.Session4.FibreDimensions
import BCHM.Session5.MovMulti
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import StacksFrontier.AlgebraicGeometry.Morphisms.Integral.GenericFibrePoint
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-!
# Adjunction at an exceptional component meeting a strict transform

Over a rationally factorial target, a fibre meeting an exceptional divisor
is covered by exceptional divisors. Apply this at a maximal centre, and
then use normalized adjunction and Stein factorization. For a rational
Cartier mark, connectedness of the fibre suffices even when the target
is not rationally factorial.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Bounded.Meeting
open Session1
variable {k : Type u} [Field k] {X Y Z W : Variety k} {p n : ℕ}
section Cover

theorem primeEq {P Q : Prime X} (h : P.val ∈ Q.locus) : P = Q := by
  have hs := specializes_iff_mem_closure.mpr h
  by_contra hn
  have hlt : P.val < Q.val := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr hs)
    (fun h' => hn (Subtype.ext ((Scheme.le_iff_specializes.mp h').antisymm hs).eq))
  have := Order.coheight_add_one_le hlt
  rw [P.property,Q.property] at this
  norm_num at this

private theorem primeSupport (P : Prime X) (hn : 0 < n) : support (n • P.divisor) = P.locus := by
  ext x
  simp [support,Prime.divisor,Finsupp.mem_support_iff,Finsupp.single_apply,nsmul_eq_mul,hn.ne',
    Prime.locus]

private theorem generizationOverPrime (a : Modification Y X) (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hf : QFactorial X) (P : Prime X) (y : Y.S) (hp : P.val ⤳ a.f y)
    (h : ∀ E : Prime Y, E.val ⤳ y → Order.coheight (a.f E.val) = 1) :
    ∃ Q : Prime Y, Q.val ⤳ y ∧ a.f Q.val = P.val := by
  obtain ⟨m,hm,hc⟩ := hf P.divisor (fun Q => by
    by_cases hP : P = Q
    · exact ⟨1,by simp [Prime.divisor,hP]⟩
    exact ⟨0,by simp [Prime.divisor,hP]⟩)
  have hnn : 0 ≤ P.divisor := by
    intro Q
    simp [Prime.divisor,Finsupp.single_apply]
    split <;> simp
  have : Surjective a.f := ⟨Resolution.surjective a⟩
  have hη : a.f (genericPoint Y.S) ∉ support (m • P.divisor) := by
    rw [primeSupport P hm,map_genericPoint_of_isDominant]
    intro hP
    have he : P.val = genericPoint X.S :=
      ((specializes_iff_mem_closure.mpr hP).antisymm (genericPoint_specializes _)).eq
    have h0 : Order.coheight P.val = 0 := Order.coheight_eq_zero.mpr
      (fun z _ => Scheme.le_iff_specializes.mpr (he.symm ▸ genericPoint_specializes z))
    rw [P.property] at h0
    exact one_ne_zero h0
  obtain ⟨F,_,_,hF⟩ := BPF.restrictEffectiveCartier hy hx hc (nsmul_nonneg hnn m) hη
  rw [primeSupport P hm] at hF
  obtain ⟨Q,hQ,hy'⟩ := Set.mem_iUnion₂.mp (show y ∈ support F by
    rw [hF]; exact hp.mem_closure)
  have hQ' : Q.val ∈ support F :=
    Set.mem_iUnion₂.mpr ⟨Q,hQ,subset_closure (Set.mem_singleton _)⟩
  rw [hF] at hQ'
  have hs := specializes_iff_mem_closure.mpr hy'
  exact ⟨Q,hs,congrArg Subtype.val
    (primeEq (P := ⟨a.f Q.val,h Q hs⟩) (Q := P) hQ')⟩

private theorem descends (a : Modification Y X) (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hf : QFactorial X) (y : Y.S)
    (h : ∀ E : Prime Y, E.val ⤳ y → Order.coheight (a.f E.val) = 1)
    (V : Y.S.Opens) [Nonempty V] (hv : y ∈ V) (s : Γ(Y.S,V)) :
    ∃ b : X.S.presheaf.stalk (a.f y), a.pull (algebraMap _ X.F b) =
      Y.S.germToFunctionField V s := by
  obtain ⟨f,hf'⟩ := a.pull.surjective (Y.S.germToFunctionField V s)
  let S := (finiteOrderSupport f).toFinset.filter (fun P => ord P f < 0)
  let U : X.S.Opens := ⟨⋂ P ∈ S, P.locusᶜ,
    isOpen_biInter_finset (fun P _ => isClosed_closure.isOpen_compl)⟩
  have hu : a.f y ∈ U := by
    refine Set.mem_iInter₂.mpr fun P hP hp => ?_
    obtain ⟨Q,hQ,hQ'⟩ := generizationOverPrime a hx hy hf P y
      (specializes_iff_mem_closure.mpr hp) h
    have hlt := (Finset.mem_filter.mp hP).2
    rw [← a.ord_pull hx hy Q P hQ',hf'] at hlt
    exact hlt.not_ge (Scheme.ord_algebraMap_section_nonneg ⟨Q.val,hQ.mem_open V.isOpen hv⟩
      (by intro hs; rw [hs,map_zero] at hlt; simp [ord] at hlt))
  obtain ⟨b,hb⟩ := germ_of_order_nonneg hx hu f (by
    intro P hp
    by_contra! hn
    have hS : P ∈ S := Finset.mem_filter.mpr ⟨(finiteOrderSupport f).mem_toFinset.mpr hn.ne,hn⟩
    exact Set.mem_iInter₂.mp hp P hS (subset_closure (Set.mem_singleton _)))
  exact ⟨b,by rw [hb,hf']⟩

/-- Away from exceptional divisors all regular functions descend at the given
point. They cannot then distinguish two points in the same fibre. -/
private theorem coverExceptional (a : Modification Y X)
    (hx : IsNormal X.S) (hy : IsNormal Y.S) (hf : QFactorial X)
    (E : Prime Y) (he : Order.coheight (a.f E.val) ≠ 1)
    (y : Y.S) (h : a.f y = a.f E.val) :
    ∃ F : Prime Y, F.val ⤳ y ∧ Order.coheight (a.f F.val) ≠ 1 := by
  by_contra! hout
  have hyE : y ∉ E.locus :=
    fun h => he (hout E (specializes_iff_mem_closure.mpr h))
  obtain ⟨V,hV,hm⟩ := Graphs.affine_for_finite Y (Set.toFinite ({E.val,y} : Set Y.S))
  have hvE : E.val ∈ V := hm (by simp)
  have hv : y ∈ V := hm (by simp)
  let U : Y.S.Opens := ⟨E.locusᶜ,isClosed_closure.isOpen_compl⟩
  obtain ⟨s,hs,hs'⟩ := hV.exists_basicOpen_le (V := U) ⟨y,hyE⟩ hv
  have : Nonempty V := ⟨⟨y,hv⟩⟩
  obtain ⟨b,hb⟩ := descends a hx hy hf y hout V hv s
  have heq (z : Y.S) (hz : z ∈ V) (x : X.S) (hx : a.f z = x) (b : X.S.presheaf.stalk x)
        (hb : a.pull (algebraMap _ X.F b) = Y.S.germToFunctionField V s) :
        z ∈ Y.S.basicOpen s ↔ IsUnit b := by
      subst x
      have he : Y.S.presheaf.germ V z hz s = a.f.stalkMap z b :=
        (IsFractionRing.injective _ Y.S.functionField)
          (by rw [Y.S.algebraMap_germ_eq_germToFunctionField hz,a.pull_stalk,hb])
      rw [Y.S.mem_basicOpen s z hz,he,isUnit_map_iff (a.f.stalkMap z).hom]
  have hem := (heq E.val hvE _ h.symm b hb).mpr ((heq y hv _ rfl b hb).mp hs')
  exact hs hem (subset_closure (Set.mem_singleton _))
end Cover

section Centre

variable [IsAlgClosed k] {K C D : Divisor X} {L G : Divisor Y} {a : Modification Y X}

private theorem centre (hc : LC K C) (hd : KltPair K (C-D))
    (hw : IsNormal W.S) (b : Modification W X) (E : Prime W)
    (h : LogDiscrepancy b K C E 0) : b.f E.val ∈ support D := by
  have hD : RCartier D := by
    have he := realSub hc.2.1.2.2 hd.1.2.2
    rwa [show K+C - (K+(C-D)) = D by abel] at he
  obtain ⟨H,hH,_⟩ := pullbackExists hc.2.1.1 hw b D hD
  obtain ⟨δ,hδ,hδ'⟩ := discPositive hd hw b E
  have t := discSub hδ' (hH E)
  rw [sub_add_cancel] at t
  have heq := discUnique hc.2.1 hw t h
  exact Graphs.pull_support_subset hc.2.1.1 hH (Graphs.support_of_coeff (P := E)
    (show H E ≠ 0 by linarith))

private theorem unitExists (hc : LC K C) (hd : KltPair K (C-D))
    (hw : IsNormal W.S) (b : Modification W X) (E : Prime W)
    (h : LogDiscrepancy b K C E 0)
    (hf : QFactorial Y) (hg : Dlt L G) (hl : PushesTo a L K)
    (hp : PullsTo a (K+C) (L+G)) :
    ∃ Q : Prime Y, G Q = 1 := by
  obtain ⟨T,c,d,ht,he⟩ := commonModel hc.2.1.1 b a
  obtain ⟨F,hF,_⟩ := c.primeOver hw E
  have h' := (crepantDiscrepancy a d (Resolution.compose b c) he.symm ht
    K C L G hc.2.1 hg.1.2.1 hl hp F 0).mpr (onHigher hc.2.1 hw h ht c F hF)
  by_cases hs : Order.coheight (d.f F.val) = 1
  · let Q : Prime Y := ⟨_,hs⟩
    obtain ⟨M,_,hm,hm'⟩ := h'
    have e := coeffSource hg.1.2.1.1 ht hg.1.2.1.2.2 hm' Q rfl
    rw [hm Q F rfl,Finsupp.add_apply] at e
    exact ⟨Q,by linarith⟩
  by_contra! hn
  obtain ⟨P,_,_⟩ := Set.mem_iUnion₂.mp (centre hc hd hw b E h)
  obtain ⟨J,_,_⟩ := a.primeOver hc.2.1.1 P
  have ha : Plt L G := Comparison.Floors.plt hf hg G hg.1.1 le_rfl J fun P _ =>
    lt_of_le_of_ne (hg.1.2.bound P) (hn P)
  exact (ha.2 T ht d F hs 0 h').false

/-- A component with maximal centre meets a strict transform of the marking
over the generic point of that centre. -/
private theorem meeting (hx : QFactorial X ∨ (0 ≤ D ∧ QCartier D)) (hc : LC K C) (hd : KltPair K (C-D))
    (hlt : ∀ P, C P < 1)
    (hw : IsNormal W.S) (b : Modification W X) (E : Prime W)
    (h : LogDiscrepancy b K C E 0)
    (hf : QFactorial Y) (hg : Dlt L G) (hl : PushesTo a L K)
    (hb : PushesTo a G C) (hex : ∀ E, Exceptional a E → G E = 1)
    (hp : PullsTo a (K+C) (L+G)) :
    ∃ (Q F : Prime Y) (P : Prime X) (y : Y.S),
      G Q = 1 ∧ a.f F.val = P.val ∧ D P ≠ 0 ∧ Q ≠ F ∧
      y ∈ Q.locus ∧ y ∈ F.locus ∧ a.f y = a.f Q.val := by
  let S := G.support.filter fun Q => G Q = 1
  have hmem (Q : Prime Y) : Q ∈ S ↔ G Q = 1 :=
    ⟨fun h => (Finset.mem_filter.mp h).2,
      fun h => Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (by rw [h]; exact one_ne_zero),h⟩⟩
  obtain ⟨J,hJ⟩ := unitExists hc hd hw b E h hf hg hl hp
  obtain ⟨R,hR,hmax⟩ := S.exists_maximalFor (fun Q => a.f Q.val) ⟨J,(hmem J).mpr hJ⟩
  have hr := (hmem R).mp hR
  have hre : Exceptional a R := by
    intro he
    let P : Prime X := ⟨_,he⟩
    exact (hlt P).ne ((hb P R rfl).symm.trans hr)
  have hz : LogDiscrepancy a K C R 0 := by
    refine ⟨L,hg.1.2.1.2.1,hl,?_⟩
    simpa [hr,add_comm] using hp R
  have hcentre := centre hc hd hg.1.2.1.1 a R hz
  obtain ⟨Q,F,P,y,hQ',hF,hP,hyQ,hy,he⟩ :
      ∃ (Q F : Prime Y) (P : Prime X) (y : Y.S),
        Exceptional a Q ∧ a.f F.val = P.val ∧ D P ≠ 0 ∧
        y ∈ Q.locus ∧ y ∈ F.locus ∧ a.f y = a.f R.val := by
    rcases hx with hx | ⟨hD,hq⟩
    · obtain ⟨P,hP,hpos⟩ := Set.mem_iUnion₂.mp hcentre
      obtain ⟨F,hF,_⟩ := a.primeOver hc.2.1.1 P
      have : IsProper a.f := isProper_of_isProjectiveMorphism _ a.projective.1
      have hh : P.val ∈ a.f '' F.locus := ⟨F.val,subset_closure rfl,hF⟩
      obtain ⟨y,hy,he⟩ : a.f R.val ∈ a.f '' F.locus :=
        closure_minimal (Set.singleton_subset_iff.mpr hh)
          (a.f.isClosedMap _ isClosed_closure) hpos
      obtain ⟨Q,hQ,hQ'⟩ := coverExceptional a hc.2.1.1 hg.1.2.1.1 hx R hre y he
      exact ⟨Q,F,P,y,hQ',hF,Finsupp.mem_support_iff.mp hP,
        specializes_iff_mem_closure.mp hQ,hy,he⟩
    exact markedCrossing a hc.2.1.1 hg.1.2.1.1 hq hD R hre hcentre
  have hQ := specializes_iff_mem_closure.mpr hyQ
  have hle : a.f R.val ≤ a.f Q.val := he ▸ Scheme.le_iff_specializes.mpr
    (hQ.map a.f.continuous)
  have hq := hex Q hQ'
  refine ⟨Q,F,P,y,hq,hF,hP,?_,hyQ,hy,he.trans ((Scheme.le_iff_specializes.mp
      (hmax ((hmem Q).mpr hq) hle)).antisymm (Scheme.le_iff_specializes.mp hle)).eq⟩
  rintro rfl
  exact hQ' (by rw [hF,P.property])
end Centre


attribute [local instance] Variety.scalars
theorem modificationDim [IsAlgClosed k] (a : Modification Y X) :
    topologicalKrullDim Y.S = topologicalKrullDim X.S := by
  let e : X.F ≃ₐ[k] Y.F := AlgEquiv.ofCommutes a.pull a.pull_constants
  rw [Y.genericDimension.2, ← e.trdeg_eq, ← X.genericDimension.2]

theorem normalizePrime [IsAlgClosed k] (E : Prime Y) :
    ∃ N : PrimeNormalization E, ProjectiveOver N.ν ∧ Set.range N.ν = E.locus ∧
      topologicalKrullDim Y.S = topologicalKrullDim N.T.S + 1 := by
  obtain ⟨R,i,hi,hc,he⟩ := NV.pointClosure E.val
  obtain ⟨T,n,hn,hf⟩ := Resolution.normalization R
  let N : PrimeNormalization E := ⟨R,T,i,hc,hi.2,he,n,hf,hn⟩
  have hh : ProjectiveOver N.ν :=
    ⟨IsProjectiveMorphism.comp n.projective.1 hi.1,
      by rw [PrimeNormalization.ν,Category.assoc,hi.2,n.projective.2]⟩
  refine ⟨N,hh,?_,?_⟩
  · change Set.range (n.f ≫ i) = E.locus
    rw [Scheme.Hom.comp_base,TopCat.coe_comp,Set.range_comp,Set.range_eq_univ.mpr
      (Resolution.surjective n),Set.image_univ]
    exact he
  · have hdim : topologicalKrullDim R.S = topologicalKrullDim (closure {E.val}) :=
      (i.isClosedEmbedding.isEmbedding.toHomeomorph.trans
        (Homeomorph.setCongr he)).isHomeomorph.topologicalKrullDim_eq
    change topologicalKrullDim Y.S = topologicalKrullDim T.S + 1
    rw [modificationDim n,hdim,Session4.dimensionAt Y E.val,E.property,WithBot.coe_one]


private theorem horizontalMeeting [IsAlgClosed k] (a : Modification Y X) (hy : IsNormal Y.S) (hf : QFactorial Y)
    (E F : Prime Y) (hne : E ≠ F) (y : Y.S)
    (hyE : y ∈ E.locus) (hyF : y ∈ F.locus) (he : a.f y = a.f E.val) :
    ∃ (N : PrimeNormalization E) (Z : Variety k) (π : N.T.S ⟶ Z.S) (g : Z.S ⟶ X.S)
      (Q : Prime N.T), Contraction π ∧ π ≫ g = N.ν ≫ a.f ∧
      topologicalKrullDim X.S = topologicalKrullDim N.T.S + 1 ∧
      N.ν (genericPoint N.T.S) = E.val ∧
      π Q.val = genericPoint Z.S ∧ N.ν Q.val ∈ F.locus := by
  obtain ⟨N,hp,him,hd⟩ := normalizePrime E
  rw [modificationDim a] at hd
  have hπ : ProjectiveOver (N.ν ≫ a.f) :=
    ⟨IsProjectiveMorphism.comp hp.1 a.projective.1, by rw [Category.assoc,a.projective.2,hp.2]⟩
  obtain ⟨Z,π,g,hcon,_,hfin,hcomm⟩ := Applications.projectiveStein _ hπ N.normal
  have hη : N.ν (genericPoint N.T.S) = E.val := by
    have hs := specializes_iff_mem_closure.mpr
      (show N.ν (genericPoint N.T.S) ∈ E.locus by rw [← him]; exact ⟨_,rfl⟩)
    obtain ⟨x,hx⟩ : E.val ∈ Set.range N.ν := by rw [him]; exact subset_closure rfl
    have hv := (genericPoint_specializes x).map N.ν.continuous
    rw [hx] at hv
    exact (hv.antisymm hs).eq
  obtain ⟨m,hm,hc⟩ := hf F.divisor (fun Q => by
    by_cases hF : F = Q
    · exact ⟨1,by simp [Prime.divisor,hF]⟩
    exact ⟨0,by simp [Prime.divisor,hF]⟩)
  have hnn : 0 ≤ F.divisor := by
    intro Q
    simp [Prime.divisor,Finsupp.single_apply]
    split <;> simp
  have hη' : N.ν (genericPoint N.T.S) ∉ support (m • F.divisor) := by
    rw [primeSupport F hm,hη]
    exact fun h => hne (primeEq h)
  obtain ⟨H,_,_,hH⟩ := BPF.restrictEffectiveCartier N.normal hy hc (nsmul_nonneg hnn m) hη'
  rw [primeSupport F hm] at hH
  obtain ⟨z,hz⟩ : y ∈ Set.range N.ν := by rwa [him]
  obtain ⟨Q,hQ,hzQ⟩ := Set.mem_iUnion₂.mp (show z ∈ support H by
    rw [hH]; exact show N.ν z ∈ F.locus by rwa [hz])
  have hQ' : Q.val ∈ support H := Graphs.support_of_coeff (Finsupp.mem_support_iff.mp hQ)
  rw [hH] at hQ'
  refine ⟨N,Z,π,g,Q,hcon,hcomm,hd,hη,?_,hQ'⟩
  have hg (x : N.T.S) : g (π x) = a.f (N.ν x) :=
    congrArg (fun f : N.T.S ⟶ X.S => f x) hcomm
  have hgen : π (genericPoint N.T.S) = genericPoint Z.S := by
    have : IsDominant π := ⟨hcon.2.2.1.denseRange⟩
    exact map_genericPoint_of_isDominant π
  have hge : g (genericPoint Z.S) = g (π z) := by rw [← hgen,hg,hg,hη,hz,he]
  have hs := (specializes_iff_mem_closure.mpr hzQ).map π.continuous
  have h := eq_of_specializes_of_base_eq_of_isIntegralHom g
    (genericPoint_specializes (π z)) hge
  rw [← h] at hs
  exact (hs.antisymm (genericPoint_specializes _)).eq

section Local

open Session1

theorem twistOfLocal {π : X.S ⟶ Z.S} (hπ : Contraction π)
    (hx : IsNormal X.S) {D : Divisor X}
    (h : ∀ z : Z.S, ∃ (U : Z.S.Opens) (t : X.F), z ∈ U ∧ EquationOn D (π ⁻¹ᵁ U) t) :
    BaseTwist π D := by
  have : Surjective π := ⟨hπ.2.2.1⟩
  obtain ⟨φ,hφ⟩ := field_map_of_generic π (map_genericPoint_of_isDominant π)
  choose V t hv ht using h
  have hn (i j : Z.S) : Nonempty (V i ⊓ V j : Z.S.Opens) := by
    have hm (x : Z.S) : genericPoint Z.S ∈ V x :=
      (genericPoint_specializes x).mem_open (V x).isOpen (hv x)
    exact ⟨⟨_,hm i,hm j⟩⟩
  have hn' (i j : Z.S) : Nonempty (π ⁻¹ᵁ (V i ⊓ V j)) := by
    obtain ⟨z,hz⟩ := Classical.arbitrary (V i ⊓ V j : Z.S.Opens)
    obtain ⟨x,rfl⟩ := hπ.2.2.1 z
    exact ⟨⟨x,hz⟩⟩
  have hp (i j : Z.S) (s : Γ(Z.S,V i ⊓ V j)) :
      φ (Z.S.germToFunctionField _ s) = X.S.germToFunctionField _ (π.app _ s) := by
    obtain ⟨x,hx⟩ := Classical.arbitrary (π ⁻¹ᵁ (V i ⊓ V j))
    rw [← Z.S.algebraMap_germ_eq_germToFunctionField (U := V i ⊓ V j) (x := π x) hx,
      ← X.S.algebraMap_germ_eq_germToFunctionField hx,← π.germ_stalkMap_apply _ x hx]
    exact (compatible_stalk hφ x _).symm
  have hu (i j : Z.S) : ∃ u : Γ(Z.S,V i ⊓ V j)ˣ,
      φ (Z.S.germToFunctionField _ u.val) = t i / t j := by
    have h0 (P : Prime X) (hP : P.val ∈ π ⁻¹ᵁ (V i ⊓ V j)) : ord P (t i / t j) = 0 := by
      rw [ord,Scheme.ord_div _ (ht i).1 (ht j).1,sub_eq_zero]
      exact Int.cast_injective (α := ℝ) (((ht i).2 P hP.1).symm.trans ((ht j).2 P hP.2))
    obtain ⟨u,hu,_⟩ := regularInCodimensionOne hx (π ⁻¹ᵁ (V i ⊓ V j)) (t i / t j)
      (fun P hP => (h0 P hP).ge)
    obtain ⟨w,hw,_⟩ := regularInCodimensionOne hx (π ⁻¹ᵁ (V i ⊓ V j)) (t i / t j)⁻¹ (by
      intro P hP
      change 0 ≤ Scheme.ord _ _
      rw [Scheme.ord_inv,show Scheme.ord (t i / t j) P.val = 0 from h0 P hP,neg_zero])
    have heq : u*w = 1 := X.S.germToFunctionField_injective _ (by
      rw [map_mul,hu,hw,mul_inv_cancel₀ (div_ne_zero (ht i).1 (ht j).1),map_one])
    have := hπ.2.2.2 (V i ⊓ V j)
    let e := (asIso (π.app (V i ⊓ V j))).commRingCatIsoToRingEquiv
    refine ⟨Units.map e.symm.toMonoidHom ⟨u,w,heq,(mul_comm _ _).trans heq⟩,?_⟩
    rw [hp]
    change X.S.germToFunctionField _ (e (e.symm u)) = _
    rwa [e.apply_symm_apply]
  choose g hg using hu
  refine ⟨fun x => ⟨_,_,hv (π x),ht (π x)⟩,Z.S,V,t,top_unique fun x _ =>
    Opens.mem_iSup.mpr ⟨x,hv x⟩,ht,g,?_,?_⟩
  · intro i j x h l hl
    apply IsFractionRing.injective (Z.S.presheaf.stalk x) Z.S.functionField
    apply φ.injective
    rw [map_mul,Z.S.algebraMap_germ_eq_germToFunctionField h,
      Z.S.algebraMap_germ_eq_germToFunctionField (U := V j ⊓ V l) ⟨h.2,hl⟩,
      Z.S.algebraMap_germ_eq_germToFunctionField (U := V i ⊓ V l) ⟨h.1,hl⟩,
      map_mul,hg,hg,hg,div_mul_div_cancel₀ (ht j).1]
  · intro i j _
    exact (hp i j _).symm.trans (hg i j)


theorem restrictEquation {E : Prime Y} {N : PrimeNormalization E}
    (hy : IsNormal Y.S) (hη : N.ν (genericPoint N.T.S) = E.val)
    {D : Divisor Y} {H : Divisor N.T} (h : ProperRestriction N.ν D H)
    {U : Y.S.Opens} (he : E.val ∈ U) (Q : Prime N.T)
    {m : ℕ} {u : Y.F} (hu : EquationOn (m • D) U u) :
    ∃ v : N.T.F, EquationOn (m • H) (N.ν ⁻¹ᵁ U) v := by
  obtain ⟨r,c,A,_,rfl,h⟩ := h
  have ho : ord E u = 0 := by
    obtain ⟨a,b,ha,_⟩ := h Q
    have h0 (i : Fin r) : A i E = 0 := by
      obtain ⟨V,hV,_,hA⟩ := (ha i).1
      have hs := (genericPoint_specializes Q.val).map N.ν.continuous
      rw [hη] at hs
      rw [hA E (hs.mem_open V.isOpen hV),
        Adjunction.orderOfRestriction hy hη (ha i).2.1 (ha i).2.2,Int.cast_zero]
    have hh := hu.2 E he
    simp only [Finsupp.nsmul_apply,Finset.sum_apply',Finsupp.smul_apply,h0,smul_zero,
      Finset.sum_const_zero] at hh
    exact_mod_cast hh.symm
  obtain ⟨v,hv,hv'⟩ := Adjunction.restrictionOfOrder hy hη hu.1 ho
  refine ⟨v,hv',fun R hR => ?_⟩
  obtain ⟨a,b,ha,hH⟩ := h R
  choose V hV hA using fun i => (ha i).1
  have hcompare := Adjunction.compareOrder (f := N.ν) hy (fun i => (m : ℝ)*c i)
    (fun _ : Fin 1 => 1) R a b (fun _ => u) (fun _ => v)
    (fun i => ⟨(hA i).1,(ha i).2⟩) (fun _ => ⟨hu.1,hv,hv'⟩) (by
      intro P hp
      simp only [Fin.sum_univ_one,one_mul,← hu.2 P (hp.mem_open U.isOpen hR),
        Finsupp.nsmul_apply,nsmul_eq_mul,Finset.sum_apply',Finsupp.smul_apply,smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [(hA i).2 P (hp.mem_open (V i).isOpen (hV i)),mul_assoc])
  simpa only [Finsupp.nsmul_apply,nsmul_eq_mul,hH,Fin.sum_univ_one,one_mul,Finset.mul_sum,
    mul_assoc] using hcompare

private theorem restrictQRel {E : Prime Y} {N : PrimeNormalization E}
    (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hη : N.ν (genericPoint N.T.S) = E.val)
    (a : Modification Y X) {π : N.T.S ⟶ Z.S} {g : Z.S ⟶ X.S}
    (hπ : Contraction π) (hcomm : π ≫ g = N.ν ≫ a.f) (Q : Prime N.T)
    {D : Divisor X} {L G L' : Divisor Y} {H : Divisor N.T} (hd : QCartier D)
    (hp : PullsTo a D (L+G)) (hl : LinEq L' L)
    (h : ProperRestriction N.ν (L'+G) H) : QRel π H 0 := by
  obtain ⟨m,hm,hD⟩ := hd
  obtain ⟨r,hr,he⟩ := hl
  refine ⟨m,hm,?_⟩
  rw [sub_zero]
  apply twistOfLocal hπ N.normal
  intro z
  obtain ⟨V,t,hz,ht⟩ := hD (g z)
  have hgen : g (genericPoint Z.S) ∈ V :=
    (genericPoint_specializes z).mem_open (g ⁻¹ᵁ V).isOpen hz
  have : Surjective π := ⟨hπ.2.2.1⟩
  have hE : E.val ∈ a.f ⁻¹ᵁ V := by
    rw [← hη]
    change (N.ν ≫ a.f) _ ∈ V
    rw [← hcomm,Scheme.Hom.comp_apply,
      show π (genericPoint N.T.S) = genericPoint Z.S from map_genericPoint_of_isDominant π]
    exact hgen
  have hnt := (map_ne_zero_iff _ a.pull.injective).mpr ht.1
  have hu : EquationOn (m • (L'+G)) (a.f ⁻¹ᵁ V) (r^m * a.pull t) := by
    refine ⟨mul_ne_zero (pow_ne_zero _ hr) hnt,fun R hR => ?_⟩
    have hs := coeffSmul (hp R) (m : ℝ)
    rw [Nat.cast_smul_eq_nsmul] at hs
    have eq := hs.unique (EquationOn.pullCoeff ht a R hR) hx
    simp only [Finsupp.add_apply,Finsupp.nsmul_apply,nsmul_eq_mul,ord,
      Scheme.ord_mul (pow_ne_zero m hr) hnt,Scheme.ord_pow,Int.cast_add,Int.cast_mul,
      Int.cast_natCast] at eq ⊢
    have he' := he R
    rw [Finsupp.sub_apply,ord] at he'
    rw [← eq,← he']
    ring
  obtain ⟨v,hv⟩ := restrictEquation hy hη h hE Q hu
  refine ⟨g ⁻¹ᵁ V,v,hz,?_⟩
  change EquationOn _ ((π ≫ g) ⁻¹ᵁ V) _
  rw [hcomm]
  exact hv
end Local


set_option maxHeartbeats 1200000 in
/-- The exposed marking contributes positively to a horizontal coefficient
of a normalized different one dimension lower. -/
theorem lowerOfExtraction [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    {K C D : Divisor X} (hx : QFactorial X ∨ (0 ≤ D ∧ QCartier D)) (hc : LC K C)
    (hd : KltPair K (C-D)) (hs : ∀ P, D P ≠ 0 → C P ≠ 0)
    (hlt : ∀ P, C P < 1) (hq : QCartier (K+C))
    (hw : IsNormal W.S) (b : Modification W X) (E : Prime W)
    (h : LogDiscrepancy b K C E 0)
    {a : Modification Y X} {L G : Divisor Y}
    (hf : QFactorial Y) (hg : Dlt L G) (hl : PushesTo a L K)
    (hb : PushesTo a G C) (hex : ∀ E, Exceptional a E → G E = 1)
    (ha : PullsTo a (K+C) (L+G)) :
    ∃ (Y T Z : Variety k) (π : T.S ⟶ Z.S) (J Θ : Divisor T) (Q : Prime T)
      (B : Divisor Y) (F : Prime Y) (P : Prime X),
      topologicalKrullDim X.S = topologicalKrullDim T.S + 1 ∧ Contraction π ∧
      LC J Θ ∧ QRel π (J+Θ) 0 ∧ Horizontal π Q ∧
      (∀ R ∈ B.support, B R = 1 ∨ ∃ P : Prime X, B R = C P) ∧
      F ∈ B.support ∧ B F = C P ∧ D P ≠ 0 ∧
      ∀ R : Prime T, ∃ (m : ℕ) (l : Prime Y → ℕ), 0 < m ∧ (R = Q → 0 < l F) ∧
        Θ R = 1 - (1 - ∑ A ∈ B.support, (l A : ℝ) * B A) / m := by
  have hy := hg.1.2.1.1
  obtain ⟨S,F,P,y,hsG,hF,hP,hne,hyS,hyF,he⟩ :=
    meeting hx hc hd hlt hw b E h hf hg hl hb hex ha
  obtain ⟨N,Z,π,g,Q,hπ,hcomm,hdim,hη,horiz,hit⟩ :=
    horizontalMeeting a hy hf S F hne y hyS hyF he
  let B := G - S.divisor
  have e : S.divisor + B = G := add_sub_cancel _ _
  have hnn : 0 ≤ S.divisor := by
    intro A
    simp [Prime.divisor,Finsupp.single_apply]
    split <;> simp
  have hle : S.divisor ≤ G := by
    intro A
    by_cases h : S = A
    · subst A; simp [Prime.divisor,hsG]
    simpa [Prime.divisor,h] using hg.1.1 A
  have hB : 0 ≤ B := sub_nonneg.mpr hle
  have hS : B S = 0 := by simp [B,Prime.divisor,hsG]
  have hplt := Comparison.Floors.plt hf hg S.divisor hnn hle S
    (fun A hn => by simp [Prime.divisor,Ne.symm hn])
  obtain ⟨J,Θ,hΘ,hJ,hcoef⟩ := markedAdjunction hp L B
    (by rw [e]; exact hg.1) hplt hf hB hS N
  obtain ⟨L',hl',_,hrest⟩ := hΘ.2
  rw [add_assoc,e] at hrest
  have hqrel := restrictQRel hc.2.1.1 hy hη a hπ hcomm Q hq ha hl' hrest
  have hFC : B F = C P := by simp [B,Prime.divisor,hne,hb P F hF]
  have hmem : F ∈ B.support := Finsupp.mem_support_iff.mpr (by rw [hFC]; exact hs P hP)
  refine ⟨Y,N.T,Z,π,J,Θ,Q,B,F,P,hdim,hπ,hJ,hqrel,horiz,?_,hmem,hFC,hP,?_⟩
  · intro R hR
    have hn : S ≠ R := by rintro rfl; exact Finsupp.mem_support_iff.mp hR hS
    have eq : B R = G R := by simp [B,Prime.divisor,hn]
    rw [eq]
    by_cases h : Order.coheight (a.f R.val) = 1
    · exact Or.inr ⟨⟨_,h⟩,hb _ R rfl⟩
    exact Or.inl (hex R h)
  intro R
  obtain ⟨m,l,hm,heq,hmark⟩ := hcoef R
  refine ⟨m,l,hm,?_,heq⟩
  rintro rfl
  exact hmark F hmem hit

end BCHM.Bounded.Meeting
end
