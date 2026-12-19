module

public import BCHM.Session5.JointWeights
public import BCHM.Session2.ResolutionGraph
import BCHM.Session1.BoundedAmple
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import StacksFrontier.AlgebraicGeometry.Varieties.FunctionFieldEquivalence.Basic
import StacksFrontier.AlgebraicGeometry.FunctionField.DominantMap

/-!
Bigness forces a contraction carrying the divisor to be birational.
On the generic fibre all orders of a regular nonzero rational function
vanish. An ample frame then puts every horizontal prime in a single affine
open, where a nonzero regular function can vanish at a chosen prime.
-/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session5
variable {k : Type u} [Field k] {X Z U : Variety k}
variable {g : X.S ⟶ Z.S}

/-- Eliminate the images of the finitely many poles before descending a section. -/
private theorem descendGeneric (hx : IsNormal X.S) (hg : Contraction g)
    {f : X.F} (h : ∀ P : Prime X, g P.val = genericPoint Z.S → 0 ≤ ord P f) :
    ∃ (V : Z.S.Opens) (_ : genericPoint Z.S ∈ V) (_ : Nonempty (g ⁻¹ᵁ V))
      (s : Γ(Z.S,V)), X.S.germToFunctionField _ (g.app V s) = f := by
  let S := {P : Prime X | ord P f < 0}
  have hf : S.Finite := (finiteOrderSupport f).subset fun P hP => ne_of_lt hP
  let V : Z.S.Opens := ⟨⋂ P ∈ S, (closure {g P.val})ᶜ,
    hf.isOpen_biInter (fun _ _ => isClosed_closure.isOpen_compl)⟩
  have hv : genericPoint Z.S ∈ V := by
    refine Set.mem_iInter₂.mpr fun P hP hcl => ?_
    exact (h P ((specializes_iff_mem_closure.mpr hcl).antisymm
      ((genericPoint_spec Z.S).specializes trivial)).eq).not_gt hP
  obtain ⟨x,hx'⟩ := hg.2.2.1 (genericPoint Z.S)
  have hne : Nonempty (g ⁻¹ᵁ V) := ⟨x, show g x ∈ V by rwa [hx']⟩
  have hr (P : Prime X) (hP : P.val ∈ g ⁻¹ᵁ V) : 0 ≤ ord P f := by
    by_contra! hn
    exact Set.mem_iInter₂.mp (show g P.val ∈ V from hP) P hn (subset_closure (Set.mem_singleton _))
  obtain ⟨s, hs, _⟩ := regularInCodimensionOne hx (g ⁻¹ᵁ V) f hr
  have := hg.2.2.2 V
  obtain ⟨b,rfl⟩ := (ConcreteCategory.bijective_of_isIso (g.app V)).2 s
  exact ⟨V,hv,hne,b,hs⟩

private theorem genericUnit (hx : IsNormal X.S) (hg : Contraction g)
    {f : X.F} (hf : f ≠ 0) (h : ∀ P : Prime X, g P.val = genericPoint Z.S → 0 ≤ ord P f)
    (Q : Prime X) (hq : g Q.val = genericPoint Z.S) : ord Q f = 0 := by
  obtain ⟨V,hv,_,s,he⟩ := descendGeneric hx hg h
  have hm : g Q.val ∈ V := by rwa [hq]
  have hst : IsField (Z.S.presheaf.stalk (g Q.val)) := by
    rw [hq]
    exact Field.toIsField _
  have heq : algebraMap (X.S.presheaf.stalk Q.val) X.S.functionField
      (g.stalkMap Q.val (Z.S.presheaf.germ V _ hm s)) = f := by
    rw [g.germ_stalkMap_apply, X.S.algebraMap_germ_eq_germToFunctionField hm, he]
  have hn : Z.S.presheaf.germ V _ hm s ≠ 0 := by
    intro hz
    rw [hz,map_zero,map_zero] at heq
    exact hf heq.symm
  rw [← heq]
  let _ := hst.toField
  exact Scheme.ord_algebraMap_eq_zero_of_isUnit (IsUnit.map _ (isUnit_iff_ne_zero.mpr hn))

private theorem frameOnGeneric (hg : Contraction g) {L : Divisor Z} {D : Divisor X}
    (hr : RestrictsCartier g L D) :
    ∃ s : X.F, s ≠ 0 ∧ ∀ P : Prime X, g P.val = genericPoint Z.S → D P = ord P s := by
  obtain ⟨_,_,t,s,ht,hs,he⟩ := hr
  have : Surjective g := ⟨hg.2.2.1⟩
  rw [map_genericPoint_of_isDominant g] at ht
  have ht0 : t ≠ 0 := by obtain ⟨_,_,h⟩ := ht; exact h.1
  have hu : RestrictsFunction g (t/t) 1 := ⟨1,by simp [ht0],map_one _⟩
  refine ⟨s,hs,fun P hp => ?_⟩
  obtain ⟨a,b,ha,hb,hb0,heq⟩ := he P
  have ht' : LocalEquation L (g P.val) t := hp.symm ▸ ht
  have h := Session1.order_agreement hg.2.1 P ha ht' ht0 hb hu one_ne_zero
  unfold ord at h
  simp only [heq, ord, Scheme.ord_mul hs hb0, h, Scheme.ord_one, Pi.zero_apply, add_zero]

private theorem noHorizontal (hx : IsNormal X.S) (hg : Contraction g)
    (q : Z.S ⟶ U.S) {L : Divisor Z} {D A : Divisor X}
    (hr : RestrictsCartier g L D) (ha : AmpleCartier (g ≫ q) A) (hle : A ≤ D)
    (P : Prime X) (hp : g P.val = genericPoint Z.S) : False := by
  obtain ⟨s,hs,he⟩ := frameOnGeneric hg hr
  obtain ⟨V,hv,hm,_⟩ := exists_isAffineOpen_mem_and_subset
    (show (g ≫ q) P.val ∈ (⊤ : U.S.Opens) from trivial)
  obtain ⟨m,t,O,_,ht,hO,ho,hg'⟩ := ha.2 ⟨V,hv⟩ P.val hm
  have ht0 := ((hg' _).mp hO).2.1
  have hv' (Q : Prime X) (hq : g Q.val = genericPoint Z.S) : (g ≫ q) Q.val ∈ V := by
    change q (g Q.val) ∈ V
    rwa [hq,← hp]
  have hsec (Q : Prime X) (hq : g Q.val = genericPoint Z.S) :
      0 ≤ (ord Q t : ℝ) + m*A Q :=
    (unroundedSectionTest _ _ _ _ ht0).mp ht Q (hv' Q hq)
  have hge (Q : Prime X) (hq : g Q.val = genericPoint Z.S) :
      (ord Q t : ℝ) + m*A Q ≤ (ord Q (t * s^m) : ℝ) := by
    unfold ord
    rw [Scheme.ord_mul ht0 (pow_ne_zero m hs), Scheme.ord_pow, Int.cast_add,
      Int.cast_mul, Int.cast_natCast]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      ((hle Q).trans_eq (he Q hq)) (Nat.cast_nonneg _))
  have hreg (Q : Prime X) (hq : g Q.val = genericPoint Z.S) : 0 ≤ ord Q (t*s^m) := by
    exact_mod_cast (hsec Q hq).trans (hge Q hq)
  obtain ⟨a,ha',hpa,hqa⟩ := Bounded.affineFactor hx O ho P hO
  apply hpa.ne'
  refine genericUnit hx hg ha' (fun Q hq => hqa Q ((hg' _).mpr ⟨hv' Q hq,
    Bounded.generatesAtPrime ht0 ?_⟩)) P hp
  have hz := genericUnit hx hg (mul_ne_zero ht0 (pow_ne_zero m hs)) hreg Q hq
  exact le_antisymm ((hge Q hq).trans_eq (by rw [hz,Int.cast_zero])) (hsec Q hq)

theorem bigRestrictionIntegral (hx : IsNormal X.S) (hg : Contraction g)
    (q : Z.S ⟶ U.S) {L : Divisor Z} {D A : Divisor X}
    (hr : RestrictsCartier g L D) (ha : AmpleCartier (g ≫ q) A) (hle : A ≤ D) :
    IsBirational g := by
  have : Surjective g := ⟨hg.2.2.1⟩
  have hη := map_genericPoint_of_isDominant g
  have hsurj : Function.Surjective (g.stalkMap (genericPoint X.S)) := by
    intro f
    obtain ⟨V,hv,_,s,he⟩ := descendGeneric hx hg (f := f)
      (fun Q hQ => (noHorizontal hx hg q hr ha hle Q hQ).elim)
    have hm : g (genericPoint X.S) ∈ V := by rwa [hη]
    exact ⟨_, (g.germ_stalkMap_apply V (genericPoint X.S) hm s).trans he⟩
  have he : IsIso (g.stalkMap (genericPoint X.S)) := by
    let _ := (isField_stalk_map_genericPoint g).toField
    let e := RingEquiv.ofBijective (g.stalkMap (genericPoint X.S)).hom
      ⟨(g.stalkMap (genericPoint X.S)).hom.injective, hsurj⟩
    exact e.toCommRingCatIso.isIso_hom
  simp only [isBirational_iff, genericPoints_eq_singleton, Set.bijOn_singleton,
    Set.mem_singleton_iff, forall_eq]
  exact ⟨hη, he⟩

/-- Choose a single rational functional preserving the positive ample
weights and the strict inequalities on the support of the effective part. -/
theorem bigRestrictionBirational (hx : IsNormal X.S) (hg : Contraction g)
    (q : Z.S ⟶ U.S) {L : Divisor Z} {D : Divisor X}
    (hr : Restricts g L D) (hd : Big (g ≫ q) D) : IsBirational g := by
  obtain ⟨A,⟨n,c,B,hB,hA⟩,hle⟩ := hd
  obtain ⟨r,d,H,F,hH,hL,hD⟩ := hr
  let E := D - A
  let S := Finset.univ.image c ∪ E.support.image E
  have hs : ∀ x ∈ S, 0 < x := by
    intro x hx'
    rcases Finset.mem_union.mp hx' with h|h
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact (hB i).1
    obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp h
    have he : 0 ≤ E P := sub_nonneg.mpr (hle P)
    exact lt_of_le_of_ne he (Finsupp.mem_support_iff.mp hP).symm
  obtain ⟨φ,hp,hi⟩ := integerWeights S (S ∪ Finset.univ.image d) hs
  have hres : RestrictsCartier g (mapped φ L) (mapped φ D) := by
    rw [hL,hD]
    exact mappedRestriction H F d hH φ fun i => hi _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem d (Finset.mem_univ i)))
  apply bigRestrictionIntegral hx hg q hres (A := mapped φ A)
  · have hmem (i : Fin (n+1)) : c i ∈ S :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem c (Finset.mem_univ _))
    choose m hm hm' using fun i => positiveIndex φ (hp _ (hmem i))
      (hi _ (Finset.mem_union_left _ (hmem i)))
    rw [hA,map_sum]
    refine sumAmpleCartier _ _ (fun i => ?_) Finset.univ_nonempty
    rw [mappedCartier φ (hB i).2.1 (show φ (c i) = ((m i : ℤ) : ℚ) by simpa using hm' i),
      natCast_zsmul]
    exact natAmpleCartier (hB i).2 (hm i)
  · rw [← sub_nonneg,← map_sub]
    intro P
    change 0 ≤ (φ (E P) : ℝ)
    by_cases h : E P = 0
    · simp [h]
    exact_mod_cast (hp _ (Finset.mem_union_right _ (Finset.mem_image_of_mem E
      (Finsupp.mem_support_iff.mpr h)))).le

end BCHM.Session5
end
end
