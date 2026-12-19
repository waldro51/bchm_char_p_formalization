module

public import BCHM.Session3.OpenDiscrepancy
public import BCHM.Session3.ValPrime
import BCHM.Session2.ResolutionLocus
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! # Restricting discrepancy tests along an open immersion

The test values are unchanged. For the reverse inclusion we extend the
regular test model and resolve its complement without changing the open. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow Stacks.HProjective
open scoped Classical
universe u

namespace BCHM.Session3.Open
open Graphs
variable {k : Type u} [Field k] {X Y W T : Variety k}

private lemma center_iff (i : Y.S ⟶ X.S) [IsOpenImmersion i] [IsDominant i]
    {v : X.F → ℝ} {w : Y.F → ℝ} (hv : ∀ f, w (dominantFunctionFieldMap i f) = v f)
    (y : Y.S) : Center Y w y ↔ Center X v (i y) := by
  let e := (asIso (i.stalkMap y)).commRingCatIsoToRingEquiv
  have he (a : X.S.presheaf.stalk (i y)) :
      w (germ Y y (e a)) = v (germ X (i y) a) := by
    unfold germ
    rw [← hv,dominant_stalk]
    rfl
  have : IsLocalHom e := isLocalHom_of_leftInverse e.symm e.left_inv
  constructor
  · intro h a ha
    have ht := h (e a) ((map_ne_zero_iff _ e.injective).mpr ha)
    rwa [he,isUnit_map_iff e] at ht
  · intro h b hb
    obtain ⟨a,rfl⟩ := e.surjective b
    rw [he,isUnit_map_iff e]
    exact h a ((map_ne_zero_iff _ e.injective).mp hb)

private lemma centered_image (i : Y.S ⟶ X.S) [IsOpenImmersion i] [IsDominant i]
    (hi : i ≫ X.toSpec = Y.toSpec)
    {v : X.F → ℝ} {w : Y.F → ℝ} (hv : ∀ f, w (dominantFunctionFieldMap i f) = v f)
    (h : Centered Y w) : Centered X v := by
  obtain ⟨⟨h0,hk,hm,ha⟩,y,hy⟩ := h
  refine ⟨⟨?_,?_,?_,?_⟩,i y,(center_iff i hv y).mp hy⟩
  · rw [← hv,map_zero,h0]
  · intro c
    rw [← hv,constants i hi,hk]
  · intro f g hf hg
    rw [← hv,← hv f,← hv g,map_mul]
    exact hm _ _ ((map_ne_zero _).mpr hf) ((map_ne_zero _).mpr hg)
  · intro f g hf hg ht
    rw [← hv,← hv g,← hv (f+g),map_add]
    exact ha _ _ ((map_ne_zero _).mpr hf) ((map_ne_zero _).mpr hg)
      (by rw [← map_add];exact (map_ne_zero _).mpr ht)

private lemma value_at (i : Y.S ⟶ X.S) [IsOpenImmersion i] [IsDominant i]
    {v : X.F → ℝ} {w : Y.F → ℝ} (hv : ∀ f, w (dominantFunctionFieldMap i f) = v f)
    (hw : Weight X v) (y : Y.S) (hy : Center Y w y)
    {D : Divisor X} {b : ℝ} (h : Value v D b) : Value w (divisor i D) b := by
  obtain ⟨x,U,n,c,g,hx,hu,hg,hd,hb⟩ := h
  rw [hw.center_unique hx ((center_iff i hv y).mp hy)] at hu
  refine ⟨y,i ⁻¹ᵁ U,n,c,fun l => dominantFunctionFieldMap i (g l),hy,hu,
    fun l => (map_ne_zero _).mpr (hg l),fun P hP => ?_,?_⟩
  · simp only [ord,ord_dominantFunctionFieldMap_of_isOpenImmersion]
    exact hd (prime i P) hP
  · simp only [hv,hb]

/-- The part of a regular discrepancy test at a specified centre. -/
private def atCenter (D : Divisor X) (v : X.F → ℝ) (x : X.S) (r : ℝ) : Prop :=
  ∃ (n : ℕ) (t : Fin n → X.S.presheaf.stalk x) (b : ℝ),
    Center X v x ∧ ringKrullDim (X.S.presheaf.stalk x) = n ∧
    Ideal.span (Set.range t) = IsLocalRing.maximalIdeal _ ∧
    Value v D b ∧ r = b + ∑ l, v (germ X x (t l))

private lemma atCenter_iff (i : Y.S ⟶ X.S) [IsOpenImmersion i] [IsDominant i]
    (hx : Regular X) (hy : Regular Y)
    {v : X.F → ℝ} {w : Y.F → ℝ} (hv : ∀ f, w (dominantFunctionFieldMap i f) = v f)
    (h1 : Weight X v) (h2 : Weight Y w)
    (y : Y.S) (D : Divisor X) (r : ℝ) :
    atCenter D v (i y) r ↔ atCenter (divisor i D) w y r := by
  let e := (asIso (i.stalkMap y)).commRingCatIsoToRingEquiv
  have he (a : X.S.presheaf.stalk (i y)) :
      w (germ Y y (e a)) = v (germ X (i y) a) := by
    unfold germ
    rw [← hv,dominant_stalk]
    rfl
  constructor
  · rintro ⟨n,t,b,hc,hd,ht,hb,hr⟩
    have hc' := (center_iff i hv y).mpr hc
    refine ⟨n,e ∘ t,b,hc',(ringKrullDim_eq_of_ringEquiv e).symm.trans hd,?_,
      value_at i hv h1 y hc' hb,?_⟩
    · rw [Set.range_comp,← Ideal.map_span,ht,IsLocalRing.map_ringEquiv_maximalIdeal]
    · simp only [Function.comp_apply,he,hr]
  · rintro ⟨n,t,b,hc,hd,ht,hb,hr⟩
    have hc' := (center_iff i hv y).mp hc
    obtain ⟨b',hb'⟩ := RCartier.value_exists D (hx.realCartier _) ⟨h1,_,hc'⟩
    have hbb := (value_at i hv h1 y hc hb').unique h2 hy.normal hb
    refine ⟨n,e.symm ∘ t,b,hc',(ringKrullDim_eq_of_ringEquiv e).trans hd,?_,hbb ▸ hb',?_⟩
    · rw [Set.range_comp,← Ideal.map_span,ht,IsLocalRing.map_ringEquiv_maximalIdeal]
    · rw [hr]
      refine congrArg (b + ·) (Finset.sum_congr rfl fun l _ => ?_)
      rw [Function.comp_apply,← he,e.apply_symm_apply]

private lemma pull_open (a : Modification T Y) (b : Modification W X)
    (i : Y.S ⟶ X.S) (j : T.S ⟶ W.S) [IsOpenImmersion i] [IsOpenImmersion j]
    (he : j ≫ b.f = a.f ≫ i) {K B : Divisor X} {G : Divisor W}
    (h : PullsTo b (K+B) G) : PullsTo a (divisor i K + divisor i B) (divisor j G) := by
  have := dominant i
  have := dominant j
  intro P
  obtain ⟨U,n,c,f,hu,hf,hd,hg⟩ := h (prime j P)
  refine ⟨i ⁻¹ᵁ U,n,c,fun l => dominantFunctionFieldMap i (f l),?_,
    fun l => (map_ne_zero _).mpr (hf l),fun Q hQ => ?_,?_⟩
  · change (a.f ≫ i) P.val ∈ U
    rw [← he]
    exact hu
  · simp only [ord,ord_dominantFunctionFieldMap_of_isOpenImmersion]
    exact hd (prime i Q) hQ
  · simp only [pull_square a b i j he,ord,ord_dominantFunctionFieldMap_of_isOpenImmersion]
    exact hg

private lemma push_open (a : Modification T Y) (b : Modification W X)
    (i : Y.S ⟶ X.S) (j : T.S ⟶ W.S) [IsOpenImmersion i] [IsOpenImmersion j]
    (he : j ≫ b.f = a.f ≫ i) {K : Divisor X} {L : Divisor W}
    (h : PushesTo b L K) : PushesTo a (divisor j L) (divisor i K) := by
  intro P Q hQ
  apply h (prime i P) (prime j Q)
  change (j ≫ b.f) Q.val = i P.val
  rw [he,Scheme.Hom.comp_apply,hQ]

private lemma weight_square (a : Modification T Y) (b : Modification W X)
    (i : Y.S ⟶ X.S) (j : T.S ⟶ W.S) [IsDominant i] [IsDominant j]
    (he : j ≫ b.f = a.f ≫ i)
    {v : X.F → ℝ} {w : Y.F → ℝ} (hv : ∀ f, w (dominantFunctionFieldMap i f) = v f)
    (f : W.F) : (w ∘ a.pull.symm) (dominantFunctionFieldMap j f) = (v ∘ b.pull.symm) f := by
  obtain ⟨z,rfl⟩ := b.pull.surjective f
  rw [← pull_square a b i j he,Function.comp_apply,Function.comp_apply,
    RingEquiv.symm_apply_apply,RingEquiv.symm_apply_apply,hv]

private lemma restrict_regular (b : Modification W X) (hw : Regular W)
    (i : Y.S ⟶ X.S) [IsOpenImmersion i] (hi : i ≫ X.toSpec = Y.toSpec)
    (x : W.S) (hx : b.f x ∈ Set.range i) :
    ∃ (T : Variety k) (a : Modification T Y) (j : T.S ⟶ W.S),
      Regular T ∧ IsOpenImmersion j ∧ j ≫ W.toSpec = T.toSpec ∧
      j ≫ b.f = a.f ≫ i ∧ x ∈ Set.range j := by
  let U := i.opensRange
  let V := b.f ⁻¹ᵁ U
  have hu : (U : Set X.S).Nonempty := Set.range_nonempty _
  have hv : (V : Set W.S).Nonempty := ⟨x,hx⟩
  let T := BCHM.Session3.Open.openPart W V hv
  let Y' := BCHM.Session3.Open.openPart X U hu
  let e : Y'.S ≅ Y.S := i.isoOpensRange.symm
  obtain ⟨c,hc⟩ := openModel b U hu hv
  have he : e.hom ≫ i = U.ι := by
    rw [← cancel_epi e.inv,Iso.inv_hom_id_assoc]
    exact i.isoOpensRange_hom_ι.symm
  have he' : e.hom ≫ Y.toSpec = Y'.toSpec := by rw [← hi,← Category.assoc,he]
  have hpr : ProjectiveOver (X := T) (U := Y) (c.f ≫ e.hom) :=
    ⟨IsProjectiveMorphism.of_iso (Iso.refl _) e (by simp) c.projective.1,
      by rw [Category.assoc,he',c.projective.2]⟩
  obtain ⟨a,ha⟩ := Resolution.modification_of_birational _ hpr
    (c.birational.comp (birational (X := Y) (Y := Y') e.hom))
  refine ⟨T,a,V.ι,?_,inferInstance,rfl,?_,⟨⟨x,hx⟩,rfl⟩⟩
  · intro t
    have := hw (V.ι t)
    exact IsRegularLocalRing.of_ringEquiv (asIso (V.ι.stalkMap t)).commRingCatIsoToRingEquiv
  · rw [ha,Category.assoc,he,hc,morphismRestrict_ι]

private lemma extend_regular [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (a : Modification T Y) (ht : Regular T)
    (i : Y.S ⟶ X.S) [IsOpenImmersion i] (hi : i ≫ X.toSpec = Y.toSpec) :
    ∃ (W : Variety k) (b : Modification W X) (j : T.S ⟶ W.S),
      Regular W ∧ IsOpenImmersion j ∧ j ≫ W.toSpec = T.toSpec ∧ j ≫ b.f = a.f ≫ i := by
  obtain ⟨V,c,l,hV,hl,he⟩ := extend i hi a ht.normal
  have : Fact p.Prime := ⟨hp⟩
  have hfrob : (frobenius k p).Finite :=
    RingHom.Finite.of_surjective _ (surjective_frobenius k p)
  obtain ⟨W,d,_,hw,hd,-⟩ := initialResolution hfrob hV
  let U := l.opensRange
  have hIso : IsIso (d.f ∣_ U) := by
    apply Resolution.iso_of_local
    rintro _ ⟨x,rfl⟩
    have := ht x
    exact hd _ (IsRegularLocalRing.of_ringEquiv (asIso (l.stalkMap x)).commRingCatIsoToRingEquiv.symm)
  let j : T.S ⟶ W.S := l.isoOpensRange.hom ≫ inv (d.f ∣_ U) ≫ (d.f ⁻¹ᵁ U).ι
  have hj : j ≫ d.f = l := by
    unfold j
    rw [Category.assoc,Category.assoc,← morphismRestrict_ι,IsIso.inv_hom_id_assoc]
    exact l.isoOpensRange_hom_ι
  let b := Resolution.compose c d
  have hb : j ≫ b.f = a.f ≫ i := by
    change j ≫ d.f ≫ c.f = _
    rw [← Category.assoc,hj,he]
  refine ⟨W,b,j,hw,by unfold j;infer_instance,?_,hb⟩
  rw [← b.projective.2,← Category.assoc,hb,Category.assoc,hi,a.projective.2]

/-- A valuation centred on an open subset has the same discrepancy test
values on the ambient variety and on that open. -/
theorem pair_from_open [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (i : Y.S ⟶ X.S) [IsOpenImmersion i] [IsDominant i] (hi : i ≫ X.toSpec = Y.toSpec)
    {K B : Divisor X} (hs : SubPair K B)
    {v : X.F → ℝ} {w : Y.F → ℝ} (hv : ∀ f, w (dominantFunctionFieldMap i f) = v f)
    {r : ℝ} (h : PairDiscrepancy (divisor i K) (divisor i B) w r) :
    PairDiscrepancy K B v r := by
  have hv' := centered_image i hi hv h.2.1
  have htest : {s | Test K B v s} = {s | Test (divisor i K) (divisor i B) w s} := by
    ext s
    constructor
    · rintro ⟨W,hw,b,L,G,hL,hl,hg,x,ht⟩
      obtain ⟨y,hy⟩ := h.2.1.2
      have hxs : Center W (v ∘ b.pull.symm) x := by
        obtain ⟨_,_,_,hx,-⟩ := ht
        exact hx
      have hx : b.f x ∈ Set.range i :=
        ⟨y,hv'.1.center_unique ((center_iff i hv y).mp hy) (hxs.downstairs b)⟩
      obtain ⟨T,a,j,hT,hj,hj',he,z,hz⟩ := restrict_regular b hw i hi x hx
      have := dominant j
      have hx' : atCenter (L-G) (v ∘ b.pull.symm) (j z) s := hz.symm ▸
        (show atCenter (L-G) (v ∘ b.pull.symm) x s from ht)
      have hz' := (atCenter_iff j hw hT (weight_square a b i j he hv)
        (hv'.1.pull b) (h.2.1.1.pull a) z _ _).mp hx'
      have hsub : divisor j (L-G) = divisor j L - divisor j G := by ext; rfl
      rw [hsub] at hz'
      exact ⟨T,hT,a,_,_,canonical j hj' hL,push_open a b i j he hl,
        pull_open a b i j he hg,z,hz'⟩
    · rintro ⟨T,hT,a,N,H,hN,hn,hh,z,ht⟩
      obtain ⟨W,b,j,hw,hj,hj',he⟩ := extend_regular hp a hT i hi
      have := dominant j
      obtain ⟨L,⟨hL,hl⟩,_⟩ := canonicalLift b hs.1 hw.normal K hs.2.1
      obtain ⟨G,hG,-⟩ := pullbackExists hs.1 hw.normal b (K+B) hs.2.2
      have hn' : N = divisor j L :=
        (canonicalLift a h.1.1 hT.normal _ h.1.2.1).unique ⟨hN,hn⟩
          ⟨canonical j hj' hL,push_open a b i j he hl⟩
      have hh' : H = divisor j G := by
        ext P
        exact (hh P).unique (pull_open a b i j he hG P) h.1.1
      have htest' : atCenter (N-H) (w ∘ a.pull.symm) z s := ht
      rw [hn',hh',show divisor j L - divisor j G = divisor j (L-G) by ext; rfl] at htest'
      exact ⟨W,hw,b,L,G,hL,hl,hG,j z,(atCenter_iff j hw hT (weight_square a b i j he hv)
        (hv'.1.pull b) (h.2.1.1.pull a) z _ _).mpr htest'⟩
  exact ⟨hs,hv',htest.symm ▸ h.2.2⟩

end BCHM.Session3.Open
end
