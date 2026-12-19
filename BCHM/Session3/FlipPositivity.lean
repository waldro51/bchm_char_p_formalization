module

public import BCHM.Session3.FlipOpen
public import BCHM.Numerical
import BCHM.Session1.BBRestriction
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport
import Mathlib.Tactic.Abel

/-! Relative positivity and the numerical space on an open of the base. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Session3.Open
open Graphs
variable {k : Type u} [Field k] {X Y W T : Variety k}

theorem prime_of_image (i : Y.S ⟶ X.S) [IsOpenImmersion i] (P : Prime X)
    (h : P.val ∈ Set.range i) : ∃ Q, prime i Q = P := by
  obtain ⟨y,hy⟩ := h
  exact ⟨⟨y,by rw [← coheight_eq_of_isOpenImmersion i,hy]; exact P.property⟩,Subtype.ext hy⟩

theorem generates (i : Y.S ⟶ X.S) [IsOpenImmersion i] [IsDominant i]
    {D : Divisor X} {m : ℕ} {f : X.F} (y : Y.S) :
    GeneratesAt (divisor i D) m (dominantFunctionFieldMap i f) y ↔ GeneratesAt D m f (i y) := by
  constructor
  · rintro ⟨hf,V,hv,h⟩
    refine ⟨(map_ne_zero_iff _ (dominantFunctionFieldMap i).injective).mp hf,
      i ''ᵁ V,⟨y,hv,rfl⟩,fun P hp => ?_⟩
    obtain ⟨z,hz,he⟩ := hp
    change i z = P.val at he
    let Q : Prime Y := ⟨z,by rw [← coheight_eq_of_isOpenImmersion i,he]; exact P.property⟩
    have e : prime i Q = P := Subtype.ext he
    have hq := h Q hz
    rw [coeff,ord,ord_dominantFunctionFieldMap_of_isOpenImmersion] at hq
    rw [← e]
    exact hq
  · rintro ⟨hf,V,hv,h⟩
    refine ⟨(map_ne_zero _).mpr hf,i ⁻¹ᵁ V,hv,fun Q hQ => ?_⟩
    rw [coeff,ord,ord_dominantFunctionFieldMap_of_isOpenImmersion]
    exact h (prime i Q) hQ

variable {π : X.S ⟶ W.S} {ρ : Y.S ⟶ T.S}

theorem ampleCartier (i : Y.S ⟶ X.S) (j : T.S ⟶ W.S) [IsOpenImmersion i] [IsOpenImmersion j]
    (he : i ≫ π = ρ ≫ j) (hr : Set.range i = π ⁻¹' Set.range j)
    {D : Divisor X} (h : AmpleCartier π D) : AmpleCartier ρ (divisor i D) := by
  have := dominant i
  refine ⟨cartier i h.1,fun V y hy => ?_⟩
  let U : W.S.affineOpens := ⟨j ''ᵁ V.1,j.isAffineOpen_iff_of_isOpenImmersion.mpr V.2⟩
  have hu (z : Y.S) : π (i z) ∈ U.1 ↔ ρ z ∈ V.1 := by
    change (i ≫ π) z ∈ j '' (V.1 : Set T.S) ↔ _
    rw [he,Scheme.Hom.comp_apply]
    exact ⟨fun ⟨t,ht,et⟩ => j.isOpenEmbedding.injective et ▸ ht,fun h => ⟨_,h,rfl⟩⟩
  obtain ⟨m,f,A,hm,hf,ha,hA,hg⟩ := h.2 U (i y) ((hu _).mpr hy)
  have hsub : A ≤ i.opensRange := by
    intro x hx
    change x ∈ Set.range i
    rw [hr]
    obtain ⟨t,_,ht⟩ := ((hg _).mp hx).1
    exact ⟨t,ht⟩
  refine ⟨m,dominantFunctionFieldMap i f,i ⁻¹ᵁ A,hm,?_,ha,hA.preimage_of_isOpenImmersion i hsub,
    fun z => ?_⟩
  · rcases hf with rfl|hf
    · exact Or.inl (map_zero _)
    right
    intro P hp
    rw [coeff,ord,ord_dominantFunctionFieldMap_of_isOpenImmersion]
    exact hf (prime i P) ((hu _).mpr hp)
  · change i z ∈ A ↔ _
    rw [hg,hu,generates]

theorem ample (i : Y.S ⟶ X.S) (j : T.S ⟶ W.S) [IsOpenImmersion i] [IsOpenImmersion j]
    (he : i ≫ π = ρ ≫ j) (hr : Set.range i = π ⁻¹' Set.range j)
    {D : Divisor X} (h : Ample π D) : Ample ρ (divisor i D) := by
  obtain ⟨r,c,A,hc,rfl⟩ := h
  refine ⟨r,c,fun l => divisor i (A l),fun l => ⟨(hc l).1,ampleCartier i j he hr (hc l).2⟩,?_⟩
  ext P
  simp only [coeff,Finset.sum_apply',Finsupp.smul_apply]

theorem restrict_real (i : Y.S ⟶ X.S) [IsOpenImmersion i] {D : Divisor X} (h : RCartier D) :
    Restricts i D (divisor i D) := by
  have := dominant i
  obtain ⟨n,c,A,hA,rfl⟩ := h
  refine ⟨n,c,A,fun l => divisor i (A l),fun l => ?_,rfl,?_⟩
  · obtain ⟨V,t,hv,ht,he⟩ := hA l (i (genericPoint Y.S))
    let p := dominantFunctionFieldMap i
    refine ⟨hA l,cartier i (hA l),t,p t,⟨V,hv,ht,he⟩,(map_ne_zero p).mpr ht,fun Q => ?_⟩
    obtain ⟨U,a,ha,ha0,heq⟩ := hA l (i Q.val)
    refine ⟨a,p (a/t),⟨U,ha,ha0,heq⟩,restrictsDominant i _,
      (map_ne_zero p).mpr (div_ne_zero ha0 ht),?_⟩
    rw [← map_mul, mul_div_cancel₀ _ ht,coeff,heq (prime i Q) ha]
    exact congrArg (Int.cast : ℤ → ℝ)
      (ord_dominantFunctionFieldMap_of_isOpenImmersion i a Q.val).symm
  · ext P
    simp only [coeff,Finset.sum_apply',Finsupp.smul_apply]

theorem restrict_num [IsAlgClosed k]
    (hx : IsNormal X.S) (hy : IsNormal Y.S) (i : Y.S ⟶ X.S) [IsOpenImmersion i]
    (hi : i ≫ X.toSpec = Y.toSpec) (j : T.S ⟶ W.S) (he : i ≫ π = ρ ≫ j)
    {D : Divisor X} {G : Divisor Y} (hr : Restricts i D G) (hz : NumEq π D 0) :
    NumEq ρ G 0 := by
  rw [NumEq,sub_zero] at hz ⊢
  obtain ⟨n,c,A,L,h,rfl,rfl⟩ := hr
  have hG : RCartier (∑ r, c r • L r) := ⟨n,c,L,fun r => (h r).2.1,rfl⟩
  refine ⟨hG,fun C hv => ?_⟩
  have hn : ∃ x y, i (C.f x) ≠ i (C.f y) := by
    obtain ⟨x,y,hxy⟩ := C.nonconstant
    exact ⟨x,y,fun h => hxy (i.isOpenEmbedding.injective h)⟩
  let E : Curve X := ⟨C.T,C.normal,C.dim,C.proper,C.f ≫ i,by rw [Category.assoc,hi,C.overK],hn⟩
  have hv' : E.Vertical π := by
    intro x y
    change (i ≫ π) (C.f x) = (i ≫ π) (C.f y)
    rw [he]
    exact congrArg j (hv x y)
  choose B hB using fun r => Session1.restrictCartier_exists hx E.f (h r).1
  have h1 : Restricts E.f (∑ r, c r • A r) (∑ r, c r • B r) := ⟨n,c,A,B,hB,rfl,rfl⟩
  have h2 : Restricts C.f (∑ r, c r • L r) (∑ r, c r • B r) :=
    ⟨n,c,L,B,fun r => Session1.restrictCartierThrough hx (h r) (hB r),rfl,rfl⟩
  exact (Session1.degree_value hy C h2).trans ((Session1.degree_value hx E h1).symm.trans
    (hz.2 E hv'))

theorem rank [IsAlgClosed k] (hx : IsNormal X.S) (hy : IsNormal Y.S) (hf : QFactorial X)
    (i : Y.S ⟶ X.S) [IsOpenImmersion i] (hi : i ≫ X.toSpec = Y.toSpec)
    (j : T.S ⟶ W.S) (he : i ≫ π = ρ ≫ j) (hr : RankOne π)
    (hn : ∃ D : Divisor Y, ¬ NumEq ρ D 0) : RankOne ρ := by
  obtain ⟨H,hH,_,hs⟩ := hr
  have hu (D : Divisor Y) : ∃ t : ℝ, NumEq ρ D (t • divisor i H) := by
    let G := D.embDomain (prime i)
    obtain ⟨t,ht⟩ := hs G (realCartierOfFactorial hf _)
    have hr' := restrict_real i (realCartierOfFactorial hf (G - t • H))
    have h₀ : NumEq π (G - t • H) 0 := by simpa only [NumEq,sub_zero] using ht
    have heq : divisor i (G - t • H) = D - t • divisor i H := by
      ext Q
      simp [G]
    have hz := restrict_num hx hy i hi j he hr' h₀
    exact ⟨t,by simpa only [heq,NumEq,sub_zero] using hz⟩
  refine ⟨_,realCartierOfFactorial (factorial i hf) _,?_,fun D _ => hu D⟩
  intro h0
  obtain ⟨D,hD⟩ := hn
  obtain ⟨t,ht⟩ := hu D
  rw [NumEq,sub_zero] at h0
  apply hD
  rw [NumEq,sub_zero]
  have hd := realCartierOfFactorial (factorial i hf) D
  refine ⟨hd,fun C hv => ?_⟩
  have hl := linearDegree hy C D (divisor i H) (-t) hd h0.1
  simpa only [neg_smul,← sub_eq_add_neg,ht.2 C hv,h0.2 C hv,mul_zero,add_zero] using hl.symm

theorem flip_self (b : Modification Y T) (hy : IsNormal Y.S) (hf : QFactorial Y)
    (hs : Small b) (hc : Contraction b.f) (K B : Divisor Y) (ha : Ample b.f (K+B)) :
    FlipExists b K B := by
  let φ : BirationalContraction b.f :=
    { Y := Y, normal := hy, ρ := b.f, projective := b.projective, W := Y, normalW := hy
      a := Modification.identity _, b := Modification.identity _, overBase := rfl
      noExtraction := fun _ h => h }
  refine ⟨φ,b,K+B,rfl,hs,hc,hf,?_,ha⟩
  intro E P Q hp hq
  exact congrArg (K+B) (Subtype.ext (hq.symm.trans hp))

end BCHM.Session3.Open
end
