module

public import BCHM.Session3.OpenModel
public import BCHM.Session3.FlipOpen
import BCHM.Session3.Exterior
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport
import Mathlib.Tactic.Linarith

/-! Restriction of rational top forms and the all-place plt criterion. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Session3.Open
open Graphs
variable {k : Type u} [Field k] {X Y W T : Variety k}
attribute [local instance] Variety.scalars

theorem open_bijective (i : Y.S ⟶ X.S) [IsOpenImmersion i] [IsDominant i] :
    Function.Bijective (dominantFunctionFieldMap i) := by
  refine ⟨(dominantFunctionFieldMap i).injective,fun z => ?_⟩
  let y := genericPoint Y.S
  obtain ⟨a,ha⟩ := (asIso (i.stalkMap y)).commRingCatIsoToRingEquiv.surjective z
  refine ⟨algebraMap (X.S.presheaf.stalk (i y)) X.S.functionField a,?_⟩
  rw [dominant_stalk]
  change Y.S.presheaf.stalkSpecializes (specializes_refl y) (i.stalkMap y a) = _
  rw [TopCat.Presheaf.stalkSpecializes_refl]
  exact ha

theorem constants (i : Y.S ⟶ X.S) [IsDominant i] (hi : i ≫ X.toSpec = Y.toSpec) (c : k) :
    dominantFunctionFieldMap i (algebraMap k X.F c) = algebraMap k Y.F c := by
  let t := (Scheme.ΓSpecIso (CommRingCat.of k)).inv c
  obtain ⟨y⟩ := (inferInstance : Nonempty Y.S)
  change dominantFunctionFieldMap i (X.S.germToFunctionField ⊤ (X.toSpec.appTop t)) =
    Y.S.germToFunctionField ⊤ (Y.toSpec.appTop t)
  rw [← X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top (i y)),
    dominant_stalk,i.germ_stalkMap_apply]
  change algebraMap (Y.S.presheaf.stalk y) Y.S.functionField
    (Y.S.presheaf.germ ⊤ y (Opens.mem_top _) ((i ≫ X.toSpec).appTop t)) = _
  rw [hi,Y.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top y)]

theorem canonical [PerfectField k] (i : W.S ⟶ X.S) [IsOpenImmersion i]
    (hi : i ≫ X.toSpec = W.toSpec) {K : Divisor X} (hK : IsCanonical K) :
    IsCanonical (divisor i K) := by
  have := dominant i
  let e : X.F ≃ₐ[k] W.F :=
    AlgEquiv.ofCommutes (RingEquiv.ofBijective _ (open_bijective i)) (constants i hi)
  have reg (E : Prime W) (z : X.F) :
      e z ∈ Set.range (algebraMap (W.S.presheaf.stalk E.val) W.S.functionField) ↔
        z ∈ Set.range (algebraMap (X.S.presheaf.stalk (i E.val)) X.S.functionField) := by
    constructor
    · rintro ⟨t,ht⟩
      obtain ⟨s,rfl⟩ := (asIso (i.stalkMap E.val)).commRingCatIsoToRingEquiv.surjective t
      exact ⟨s,e.injective ((dominant_stalk i E.val s).trans ht)⟩
    · rintro ⟨s,rfl⟩
      exact ⟨_,(dominant_stalk i E.val s).symm⟩
  obtain ⟨n,hn,ω,hω,hK⟩ := hK
  have hn' : topologicalKrullDim W.S = n := by
    rw [W.genericDimension.2, ← e.trdeg_eq, ← X.genericDimension.2, hn]
  obtain ⟨g, hsmul, hd⟩ := exterior_transport e n
  have hnz : g ω ≠ 0 := by
    obtain ⟨s, hs⟩ := exists_nonzero_wedge (fun x : W.F => x)
      (KaehlerDifferential.span_range_derivation k W.F) (W.topLine n hn')
    obtain ⟨r, hr⟩ := exists_smul_eq_of_finrank_eq_one (X.topLine n hn) hω
      (exteriorPower.ιMulti X.F n fun i => KaehlerDifferential.D k X.F (e.symm (s i)))
    have he := hd fun i => e.symm (s i)
    simp only [← hr, hsmul, AlgEquiv.apply_symm_apply] at he
    intro h
    exact hs (by simpa [h] using he.symm)
  have hinj : Function.Injective g := by
    intro x y h
    obtain ⟨r, rfl⟩ := exists_smul_eq_of_finrank_eq_one (X.topLine n hn) hω x
    obtain ⟨s, rfl⟩ := exists_smul_eq_of_finrank_eq_one (X.topLine n hn) hω y
    rw [hsmul, hsmul] at h
    rw [e.injective ((smul_left_injective W.F hnz) h)]
  refine ⟨n,hn',g ω,hnz,fun E => ?_⟩
  obtain ⟨m,hm,hs⟩ := hK (prime i E)
  refine ⟨m,hm,?_⟩
  change IsLeast (frameOrders E (g ω)) (-m)
  suffices eq : frameOrders E (g ω) = frameOrders (prime i E) ω by rw [eq]; exact hs
  ext z
  constructor
  · rintro ⟨s,r,hr,hr',hv,rfl⟩
    refine ⟨fun l => e.symm (s l), e.symm r, fun l => ?_,
      (map_ne_zero_iff _ e.symm.injective).mpr hr', hinj ?_, ?_⟩
    · apply (reg E _).mp
      rw [e.apply_symm_apply]
      exact hr l
    · rw [hd,hsmul]
      simpa only [AlgEquiv.apply_symm_apply] using hv
    · change ord E r = Scheme.ord (e.symm r) (i E.val)
      rw [← ord_dominantFunctionFieldMap_of_isOpenImmersion i]
      change ord E r = ord E (e (e.symm r))
      rw [e.apply_symm_apply]
  · rintro ⟨s,r,hr,hr',hv,rfl⟩
    exact ⟨fun l => e (s l),e r,fun l => (reg E _).mpr (hr l),
      (map_ne_zero_iff _ e.injective).mpr hr',by rw [← hd,hv,hsmul],
      (ord_dominantFunctionFieldMap_of_isOpenImmersion i r E.val).symm⟩

theorem pull_eq (a : Modification Y X) [IsDominant a.f] (z : X.F) :
    dominantFunctionFieldMap a.f z = a.pull z := by
  obtain ⟨s,hs,_⟩ := restrictsDominant a.f z
  rw [← hs,dominant_stalk,a.pull_stalk]

theorem pull_square (a : Modification T Y) (b : Modification W X)
    (i : Y.S ⟶ X.S) (j : T.S ⟶ W.S) [IsDominant i] [IsDominant j]
    (he : j ≫ b.f = a.f ≫ i) (z : X.F) :
    a.pull (dominantFunctionFieldMap i z) = dominantFunctionFieldMap j (b.pull z) := by
  have : IsDominant a.f := ⟨(Resolution.surjective a).denseRange⟩
  have : IsDominant b.f := ⟨(Resolution.surjective b).denseRange⟩
  rw [← pull_eq,← pull_eq]
  change ((dominantFunctionFieldMap a.f).comp (dominantFunctionFieldMap i)) z =
    ((dominantFunctionFieldMap j).comp (dominantFunctionFieldMap b.f)) z
  rw [← dominantFunctionFieldMap_comp,← dominantFunctionFieldMap_comp]
  congr 2
  exact he.symm

theorem discrepancy [PerfectField k] (a : Modification T Y) (b : Modification W X)
    (i : Y.S ⟶ X.S) (j : T.S ⟶ W.S) [IsOpenImmersion i] [IsOpenImmersion j]
    (hi : i ≫ X.toSpec = Y.toSpec) (he : j ≫ b.f = a.f ≫ i)
    {K B : Divisor X} {E : Prime T} {d : ℝ} (h : LogDiscrepancy b K B (prime j E) d) :
    LogDiscrepancy a (divisor i K) (divisor i B) E d := by
  have := dominant i
  have := dominant j
  have hj : j ≫ W.toSpec = T.toSpec := by
    rw [← b.projective.2,← Category.assoc,he,Category.assoc,hi,a.projective.2]
  obtain ⟨L,hL,hp,V,n,c,f,hv,hf,hg,hd⟩ := h
  have eq (x : T.S) : b.f (j x) = i (a.f x) := congrArg (fun g : T.S ⟶ X.S => g x) he
  refine ⟨divisor j L,canonical j hj hL,?_,i ⁻¹ᵁ V,n,c,fun l => dominantFunctionFieldMap i (f l),
    ?_,fun l => (map_ne_zero _).mpr (hf l),?_,?_⟩
  · intro P Q hQ
    exact hp (prime i P) (prime j Q) ((eq _).trans (congrArg i hQ))
  · change i (a.f E.val) ∈ V
    rw [← eq]; exact hv
  · intro Q hQ
    simp only [ord,ord_dominantFunctionFieldMap_of_isOpenImmersion]
    exact hg (prime i Q) hQ
  · simp only [pull_square a b i j he,ord,ord_dominantFunctionFieldMap_of_isOpenImmersion]
    exact hd

theorem plt [PerfectField k] (i : Y.S ⟶ X.S) [IsOpenImmersion i]
    (hi : i ≫ X.toSpec = Y.toSpec) (hy : IsNormal Y.S) (hf : QFactorial Y)
    {K B : Divisor X} (h : Plt K B) : Plt (divisor i K) (divisor i B) := by
  have hk := canonical i hi h.1.2.1.2.1
  refine ⟨⟨fun P => h.1.1 (prime i P),⟨hy,hk,realCartierOfFactorial hf _⟩,?_⟩,?_⟩
  · intro T ht a E
    obtain ⟨W,b,j,hw,hj,he⟩ := extend i hi a ht
    obtain ⟨d,hd,hd'⟩ := h.1.2.2 W hw b (prime j E)
    exact ⟨d,discrepancy a b i j hi he hd,hd'⟩
  · intro T ht a E hE d hd
    obtain ⟨W,b,j,hw,hj,he⟩ := extend i hi a ht
    have hq : Order.coheight (b.f (prime j E).val) ≠ 1 := by
      change Order.coheight ((j ≫ b.f) E.val) ≠ 1
      rw [he,Scheme.Hom.comp_apply,coheight_eq_of_isOpenImmersion i]
      exact hE
    obtain ⟨e,he',_⟩ := h.1.2.2 W hw b (prime j E)
    have he0 := h.2 W hw b _ hq e he'
    obtain ⟨L,hl,hp,hc⟩ := hd
    obtain ⟨M,hm,hr,hc'⟩ := discrepancy a b i j hi he he'
    obtain rfl := (canonicalLift a hy ht _ hk).unique ⟨hl,hp⟩ ⟨hm,hr⟩
    have := hc.unique hc' hy
    linarith

end BCHM.Session3.Open
end
