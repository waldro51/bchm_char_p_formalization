module
public import BCHM.Session3.CharacterDimension
public import BCHM.Types.Graphs
public import BCHM.Divisors
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Finite affine data for a complement of one Weil prime. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session3.Descent
variable {k L : Type u} [Field k] [Field L] {X W U : Variety k}

def baseMap (W : Variety k) : k →+* Γ(W.S, ⊤) :=
  W.toSpec.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom

theorem baseMap_finite (W : Variety k) [IsAffine W.S] : (baseMap W).FiniteType := by
  have := W.locallyFiniteType
  let e := (Scheme.ΓSpecIso (CommRingCat.of k)).inv
  have he : e.hom.FiniteType := .of_surjective _ (ConcreteCategory.bijective_of_isIso e).2
  have ht : W.toSpec.appTop.hom.FiniteType := by
    have h := W.toSpec.finiteType_appLE (isAffineOpen_top _) (V := W.toSpec ⁻¹ᵁ ⊤)
      (isAffineOpen_top _) le_rfl
    rw [Scheme.Hom.appLE_eq_app] at h
    exact h
  exact ht.comp he

theorem affine_generators [IsAffine W.S] (f : Γ(W.S,⊤) →+* L)
    (j : k →+* L) (h : ∀ t, f (baseMap W t) = j t) :
    FiniteOver (Set.range j) (f.range : Set L) := by
  let := (baseMap W).toAlgebra
  have hfg : Algebra.FiniteType k Γ(W.S,⊤) := baseMap_finite W
  obtain ⟨S,hS⟩ := hfg.out
  let E := S.image f
  let B := Subring.closure (Set.range j ∪ (E : Set L))
  have h1 : Set.range j ⊆ (f.range : Set L) := by
    rintro _ ⟨t,rfl⟩
    exact ⟨_,h t⟩
  have h2 : (E : Set L) ⊆ (f.range : Set L) := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hy
    exact ⟨x,rfl⟩
  refine ⟨E,Set.Subset.antisymm ?_ (Subring.closure_le.mpr (Set.union_subset h1 h2))⟩
  rintro _ ⟨x,rfl⟩
  have hx : x ∈ Algebra.adjoin k (S : Set Γ(W.S,⊤)) := by rw [hS]; trivial
  change f x ∈ B
  induction hx using Algebra.adjoin_induction with
  | mem y hy => exact Subring.subset_closure (.inr (Finset.mem_image.mpr ⟨y,hy,rfl⟩))
  | algebraMap t => exact Subring.subset_closure (.inl ⟨t,(h t).symm⟩)
  | add x y _ _ hx hy => rw [map_add]; exact B.add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact B.mul_mem hx hy

private theorem off_prime {P Q : Prime W} (h : P ≠ Q) : P.val ∉ Q.locus := by
  intro hmem
  have hle := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr hmem)
  have hlt := lt_of_le_not_ge hle (fun hge => h (Subtype.ext
    ((Scheme.le_iff_specializes.mp hle).antisymm (Scheme.le_iff_specializes.mp hge)).eq.symm))
  have := Order.coheight_add_one_le hlt
  rw [P.property,Q.property] at this
  norm_num at this

theorem complement_cover [IsAffine W.S] (D : Prime W) :
    ∃ S : Finset Γ(W.S,⊤), S.Nonempty ∧
      (∀ a ∈ S, a ≠ 0 ∧ D.val ∉ W.S.basicOpen a) ∧
      ∀ x : W.S, x ∉ D.locus → ∃ a ∈ S, x ∈ W.S.basicOpen a := by
  let V : W.S.Opens := ⟨D.locusᶜ,isClosed_closure.isOpen_compl⟩
  have hg : genericPoint W.S ∈ V := by
    intro h
    have he := (specializes_iff_mem_closure.mpr h).antisymm (genericPoint_specializes D.val)
    have hp := D.property
    rw [he.eq,show Order.coheight (genericPoint W.S) = 0 from Order.coheight_top _] at hp
    exact zero_ne_one hp
  choose a ha ha' using fun x : V => (isAffineOpen_top W.S).exists_basicOpen_le x trivial
  have := W.compact
  have : AlgebraicGeometry.IsNoetherian W.S := ⟨⟩
  obtain ⟨s,hs⟩ := (NoetherianSpace.isCompact (V : Set W.S)).elim_finite_subcover
    (fun x => (W.S.basicOpen (a x) : Set W.S)) (fun x => (W.S.basicOpen (a x)).isOpen)
    (fun y hy => Set.mem_iUnion.mpr ⟨⟨y,hy⟩,ha' _⟩)
  obtain ⟨x,hx,_⟩ := Set.mem_iUnion₂.mp (hs hg)
  refine ⟨s.image a,⟨_,Finset.mem_image.mpr ⟨x,hx,rfl⟩⟩,?_,fun P hp => ?_⟩
  · intro t ht
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ht
    refine ⟨fun e => ?_,fun h => ha x h (subset_closure (Set.mem_singleton _))⟩
    have hh := ha' x
    simp [e] at hh
  · obtain ⟨x,hx,h⟩ := Set.mem_iUnion₂.mp (hs hp)
    exact ⟨_,Finset.mem_image.mpr ⟨x,hx,rfl⟩,h⟩

def poleRingSet (e : W.F ≃+* L) (D : Prime W) : Set L :=
  {x | x = 0 ∨ ∀ P : Prime W, P ≠ D → 0 ≤ ord P (e.symm x)}

def coord (e : W.F ≃+* L) : Γ(W.S,⊤) →+* L :=
  e.toRingHom.comp (algebraMap Γ(W.S,⊤) W.S.functionField)

theorem complement_charts [IsAffine W.S] (hw : IsNormal W.S)
    (e : W.F ≃+* L) (j : k →+* L) (hj : ∀ t, e (Graphs.scalar W t) = j t) (D : Prime W) :
    ∃ C : Subring L, (C : Set L) = poleRingSet e D ∧ Charts j (coord e).range C ∧
      ∀ x : W.S, x ∉ D.locus → ∃ t : Γ(W.S,⊤), x ∈ W.S.basicOpen t ∧
        ∀ y ∈ C, y ∈ PrincipalOpen (coord e).range (coord e t) := by
  have := functionField_isFractionRing_of_isAffineOpen W.S ⊤ (isAffineOpen_top W.S)
  let f := coord e
  let R := f.range
  obtain ⟨S,hS,hs,hcov⟩ := complement_cover D
  let B := S.image f
  have hb (s) (hs : s ∈ B) : s ∈ R := by
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hs
    exact ⟨a,rfl⟩
  have hf : Function.Injective f := e.injective.comp (IsFractionRing.injective _ _)
  have h0 (s) (h : s ∈ B) : s ≠ 0 := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
    exact (map_ne_zero_iff f hf).mpr (hs a ha).1
  let C := ⨅ s : B, invert R s.val (hb _ s.property)
  have hc (x) : x ∈ C ↔ ∀ b ∈ B, x ∈ PrincipalOpen R b := by
    rw [show C = _ from rfl,Subring.mem_iInf]
    exact ⟨fun h b h' => h ⟨b,h'⟩,fun h s => h s.val s.property⟩
  have hcov' (x : W.S) (hx : x ∉ D.locus) : ∃ t : Γ(W.S,⊤), x ∈ W.S.basicOpen t ∧
      ∀ y ∈ C, y ∈ PrincipalOpen R (f t) := by
    obtain ⟨a,ha,hx'⟩ := hcov x hx
    exact ⟨a,hx',fun y hy => (hc y).mp hy _ (Finset.mem_image.mpr ⟨a,ha,rfl⟩)⟩
  refine ⟨C,?_,⟨affine_generators (W := W) f j hj,?_,B,hS.image f,h0,hc⟩,hcov'⟩
  · ext x
    change x ∈ C ↔ _
    rw [hc]
    by_cases hx : x = 0
    · subst x
      exact iff_of_true (fun s _ => ⟨0,by simp⟩) (.inl rfl)
    let y := e.symm x
    have hy : y ≠ 0 := (map_ne_zero_iff _ e.symm.injective).mpr hx
    constructor
    · intro h
      right
      intro P hp
      obtain ⟨a,ha,hP⟩ := hcov P.val (off_prime hp)
      obtain ⟨n,t,ht⟩ := h _ (Finset.mem_image.mpr ⟨a,ha,rfl⟩)
      let r := algebraMap Γ(W.S,⊤) W.S.functionField
      have he : r t = r a ^ n * y := by
        apply e.injective
        rw [map_mul,map_pow,show e y = x from e.apply_symm_apply _]
        exact ht
      have ha0 : r a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (hs _ ha).1
      have ht0 : t ≠ 0 := fun h => mul_ne_zero (pow_ne_zero n ha0) hy
        (by rw [← he,h,map_zero])
      have hz : 0 ≤ ord P (r t) :=
        Scheme.ord_algebraMap_section_nonneg (U := ⊤) ⟨P.val,trivial⟩ ht0
      have ho : ord P (r a) = 0 :=
        Scheme.ord_eq_zero_of_mem_basicOpen (U := ⊤) ⟨P.val,trivial⟩ hP
      rw [he,ord,Scheme.ord_mul (pow_ne_zero n ha0) hy,Scheme.ord_pow] at hz
      rwa [show W.S.ord (r a) P.val = 0 from ho,mul_zero,zero_add] at hz
    · intro h s hsb
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hsb
      let r := algebraMap Γ(W.S,⊤) W.S.functionField
      have ha0 : r a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (hs _ ha).1
      let n := (-ord D y).toNat
      have hh (P : Prime W) : 0 ≤ ord P (r a ^ n * y) := by
        rw [ord,Scheme.ord_mul (pow_ne_zero n ha0) hy,Scheme.ord_pow]
        change 0 ≤ (n : ℤ) * ord P (r a) + ord P y
        by_cases hp : P = D
        · subst P
          have := primeStalkDVR hw D
          have h1 : 1 ≤ ord D (r a) :=
            (Scheme.one_le_ord_iff_notMem_basicOpen (U := ⊤) ⟨D.val,trivial⟩
              (hs a ha).1).mpr (hs a ha).2
          have hn : -ord D y ≤ (n : ℤ) := Int.self_le_toNat _
          have h2 := mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg n)
          omega
        exact add_nonneg (mul_nonneg (Int.natCast_nonneg n)
          (Scheme.ord_algebraMap_section_nonneg (U := ⊤) ⟨P.val,trivial⟩ (hs _ ha).1))
          (h.resolve_left hx P hp)
      obtain ⟨t,ht,_⟩ := regularInCodimensionOne hw ⊤ _ (fun P _ => hh P)
      refine ⟨n,t,?_⟩
      change e (r t) = e (r a) ^ n * x
      rw [show r t = _ from ht,map_mul,map_pow,show e y = x from e.apply_symm_apply _]
  · intro x
    obtain ⟨a,b,_,h⟩ := IsFractionRing.div_surjective Γ(W.S,⊤) (e.symm x)
    refine ⟨⟨f a,a,rfl⟩,⟨f b,b,rfl⟩,?_⟩
    exact (e.apply_symm_apply x).symm.trans ((congrArg e h.symm).trans (map_div₀ _ _ _))

theorem affine_point [IsAffine W.S] (g : Γ(W.S,⊤) →+* k) (hg : Function.Surjective g) :
    ∃ w : W.S, IsClosed ({w} : Set W.S) ∧
      ∀ t : Γ(W.S,⊤), g t = 0 ↔ w ∉ W.S.basicOpen t := by
  let P : PrimeSpectrum Γ(W.S,⊤) := ⟨RingHom.ker g,RingHom.ker_isPrime g⟩
  let U := isAffineOpen_top W.S
  let w := U.fromSpec P
  have hp : U.primeIdealOf ⟨w,trivial⟩ = P :=
    U.fromSpec.isOpenEmbedding.injective (U.fromSpec_primeIdealOf ⟨w,trivial⟩)
  have hP : IsClosed ({P} : Set (Spec Γ(W.S,⊤))) :=
    P.isClosed_singleton_iff_isMaximal.mpr (RingHom.ker_isMaximal_of_surjective g hg)
  refine ⟨w,?_,fun t => ?_⟩
  · change IsClosed ({(isAffineOpen_top W.S).fromSpec P} : Set W.S)
    rw [IsAffineOpen.fromSpec_top]
    have hh := W.S.isoSpec.inv.homeomorph.isClosedMap _ hP
    exact (congrArg IsClosed (Set.image_singleton (f := W.S.isoSpec.inv.homeomorph)
      (a := (P : Spec Γ(W.S,⊤))))).mp hh
  · have hm := U.mem_basicOpen_iff_notMem_primeIdealOf ⟨w,trivial⟩ t
    rw [hp] at hm
    exact (RingHom.mem_ker (f := g) (r := t)).symm.trans (not_iff_not.mp
      (show ¬t ∈ P.asIdeal ↔ ¬w ∉ W.S.basicOpen t by simpa using hm.symm))

variable {T : Variety k}

open Graphs in
theorem badCharacterProof [IsAlgClosed k] (hk : LargeConstants k)
    (Z : Chart T) (hf : ¬Graphs.FiniteType T Z.C) :
    ∃ (χ : T.F → k) (w : Z.W.S), Character T Z.C χ ∧
      (∀ s ∈ Z.C, χ s ≠ 0 → ¬Graphs.FiniteType T (Invert Z.C s)) ∧
      IsClosed ({w} : Set Z.W.S) ∧ w ∈ Z.D.locus ∧
      ∀ f ∈ Z.A, χ f = 0 ↔ ∃ t : Z.W.S.presheaf.stalk w,
        ¬ IsUnit t ∧ germ Z.W w t = Z.a.pull.symm (Z.ι f) := by
  have := Z.affine
  have hw : IsNormal Z.W.S := Z.data.2.2.2.2.2.2.1.2.1
  let e := Z.a.pull.trans Z.ι.symm
  let j := (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ T.toSpec.appTop ≫ T.S.germToFunctionField ⊤
  have hj (t : k) : e (scalar Z.W t) = j.hom t := by
    exact Z.ι.symm_apply_eq.mpr ((Z.a.pull_constants t).trans (Z.const t).symm)
  obtain ⟨C,hC,h,hcov⟩ := complement_charts hw e j.hom hj Z.D
  have he : (C : Set T.F) = Z.C := by
    rw [hC]
    ext x
    change (x = 0 ∨ _) ↔ (Z.ι x = 0 ∨ _)
    rw [map_eq_zero_iff _ Z.ι.injective]
    rfl
  have hn : ¬FiniteOver (Set.range j.hom) (C : Set T.F) := by rw [he]; exact hf
  obtain ⟨χ,hχ,hop,hbad⟩ := h.allConstants hk hn
  let f := coord e
  have hf' (t) : f t ∈ C := h.contains (show f t ∈ f.range from ⟨t,rfl⟩)
  let g : Γ(Z.W.S,⊤) →+* k := {
    toFun := fun t => χ (f t)
    map_zero' := by rw [map_zero,← j.hom.map_zero,hχ]
    map_one' := by rw [map_one,← j.hom.map_one,hχ]
    map_add' := fun t u => by rw [map_add]; exact (hop _ (hf' t) _ (hf' u)).1
    map_mul' := fun t u => by rw [map_mul]; exact (hop _ (hf' t) _ (hf' u)).2 }
  have hg : Function.Surjective g :=
    fun t => ⟨baseMap Z.W t,(congrArg χ (hj t)).trans (hχ t)⟩
  obtain ⟨w,hcl,hker⟩ := affine_point (W := Z.W) g hg
  have hd : w ∈ Z.D.locus := by
    by_contra ho
    obtain ⟨a,ha,hA⟩ := hcov w ho
    have hh : χ (f a) ≠ 0 := fun h => (hker a).mp h ha
    have hs : f a ≠ 0 := by
      intro he'
      apply hh
      rw [he',← j.hom.map_zero,hχ]
    exact hbad _ (hf' a) hh (finite_inverted h _ ⟨a,rfl⟩ hs hA)
  have hc : Character T (C : Set T.F) χ := ⟨hχ,hop⟩
  have hb : ∀ s ∈ (C : Set T.F), χ s ≠ 0 → ¬Graphs.FiniteType T (Invert C s) := hbad
  rw [he] at hc hb
  refine ⟨χ,w,hc,hb,hcl,hd,fun x hx => ?_⟩
  obtain ⟨t,ht,_⟩ := regularInCodimensionOne hw ⊤ (e.symm x) (by
    intro P hp
    change IsSection (0 : Divisor Z.W) ⊤ 1 (e.symm x) at hx
    rcases hx with hx|hx
    · simp [hx,ord]
    · simpa using hx P hp)
  have hfx : f t = x := e.toEquiv.eq_symm_apply.mp ht
  have hval : g t = χ x := congrArg χ hfx
  let u := Z.W.S.presheaf.germ ⊤ w (Opens.mem_top _) t
  have hu : germ Z.W w u = Z.a.pull.symm (Z.ι x) :=
    (Z.W.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top w) t).trans ht
  rw [← hval,hker, Z.W.S.mem_basicOpen t w (Opens.mem_top w)]
  refine ⟨fun nh => ⟨u,nh,hu⟩,?_⟩
  rintro ⟨v,hv,hv'⟩
  have huv : u = v := IsFractionRing.injective (Z.W.S.presheaf.stalk w)
    Z.W.S.functionField (hu.trans hv'.symm)
  change ¬ IsUnit u
  rwa [huv]

end BCHM.Session3.Descent
end
