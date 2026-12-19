module

public import BCHM.Session4.InductionBound
public import BCHM.Session5.OpenBig
public import BCHM.Session5.Sequence
public import BCHM.Session5.BigEffective
public import BCHM.DropBase
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport
import StacksFrontier.AlgebraicGeometry.Morphisms.Dominant.FunctionFieldMap
import Mathlib.Tactic.Abel

/-! Effectivity on the generic fibre extends after clearing vertical poles. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.NV
open Session5
variable {k : Type u} [Field k] {X W U V : Variety k}
variable {π : X.S ⟶ U.S} {g : W.S ⟶ V.S}

theorem generatedEffective (hx : IsNormal X.S) {D : Divisor X} (hd : SemiampleQ π D) :
    EffectiveOver π D := by
  obtain ⟨V,hV,hη,_⟩ := exists_isAffineOpen_mem_and_subset
    (show π (genericPoint X.S) ∈ (⊤ : U.S.Opens) from trivial)
  obtain ⟨m,hm,_,h⟩ := hd
  obtain ⟨f,hsec,hf,_⟩ := h ⟨V,hV⟩ _ hη
  obtain ⟨L,hl,_⟩ := principalExists f hf
  have hloc (P : Prime X) (hP : π P.val ∈ V) : 0 ≤ (D + (m : ℝ)⁻¹ • L) P := by
    have hpos : 0 < (m : ℝ) := by exact_mod_cast hm
    rw [← Nat.cast_smul_eq_nsmul ℝ] at hsec
    have he := (unroundedSectionTest _ _ _ _ hf).mp hsec P hP
    rw [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,hl.2,
      ← mul_nonneg_iff_of_pos_left hpos,mul_add,mul_inv_cancel_left₀ hpos.ne',add_comm]
    simpa using he
  obtain ⟨A,ha,he⟩ := clearVertical hx V hη hloc
  refine ⟨A,ha,RelLinEq.trans ?_ he⟩
  simpa only [smul_zero,add_zero] using
    (RelLinEq.refl π D).add ((RelLinEq.ofTwist (principalTwist hl π)).symm.smul (m : ℝ)⁻¹)

theorem semiampleEffective (hx : IsNormal X.S) {D : Divisor X} (hd : Semiample π D) :
    EffectiveOver π D := by
  obtain ⟨r,c,L,hL,he⟩ := hd
  choose G hg h using fun i => generatedEffective hx (hL i).2
  exact ⟨∑ i, c i • G i,Finset.sum_nonneg (fun i _ => smul_nonneg (hL i).1.le (hg i)),
    he.trans (RelLinEq.sum Finset.univ (fun i => (h i).smul _))⟩

theorem adjointEffective [IsAlgClosed k] {p : ℕ} [CharP k p] [InductionBound.{u} p] (hp : p.Prime)
    (hr : InScope p X) (hπ : ProjectiveOver π) (hf : QFactorial X)
    (K B : Divisor X) (hk : KltPair K B) (hb : Big π B) (he : EffectiveClass π (K+B)) :
    EffectiveOver π (K+B) := by
  obtain ⟨φ,⟨_,J,G,_,hj,hG,_,_,hn,_⟩,M,hm,hsemi⟩ :=
    effectiveGoodOfClass hp hr hπ hf K B hk hb he
  have ht : TransformsTo φ (K+B) (J+G) := by
    intro F P Q ha hb
    rw [Finsupp.add_apply,Finsupp.add_apply,hj F P Q ha hb,hG F P Q ha hb]
  obtain rfl := (transformUnique hk.1.1 φ _).unique hm ht
  obtain ⟨D,hd,_,_⟩ := pullbackExists hk.1.1 φ.normalW φ.a _ hk.1.2.2
  obtain ⟨D',hd',_,_⟩ := pullbackExists φ.normal φ.normalW φ.b _ hn.1.1
  have hle : D' ≤ D := by
    intro E
    obtain ⟨d,e,h,h',hle,_⟩ := hn.1.2 E
    rw [(pullbackCoeffUnique hk.1.1 φ.normalW φ.a E _ hk.1.2.2).unique (hd E) h,
      (pullbackCoeffUnique φ.normal φ.normalW φ.b E _ hn.1.1).unique (hd' E) h']
    exact hle
  refine returnEffective hπ hk.1.1 φ.normal φ.a φ.b φ.normalW φ.overBase
    _ _ D D' (D-D') 0 hd hd' (sub_nonneg.mpr hle) le_rfl (by simp) ?_
    (semiampleEffective φ.normal hsemi)
  rw [add_zero,show D' + (D-D') = D by abel]

theorem openEffective (i : W.S ⟶ X.S) (j : V.S ⟶ U.S)
    [IsOpenImmersion i] [IsOpenImmersion j] (he : i ≫ π = g ≫ j)
    (hs : π ⁻¹' Set.range j ⊆ Set.range i) (hπ : Function.Surjective π)
    (hx : IsNormal X.S) {D : Divisor X} (hd : EffectiveOver g (openDiv i D)) :
    EffectiveOver π D := by
  have : IsDominant i := ⟨i.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty i)⟩
  obtain ⟨G,hG,r,c,L,hL,heq⟩ := hd
  have h (l : Fin r) : ∃ A : Divisor X, BaseTwist π A ∧
      ∀ Q : Prime W, g Q.val = genericPoint V.S → A (primeInclusion i Q) = L l Q := by
    obtain ⟨_,I,O,t,hO,ht,_⟩ := hL l
    obtain ⟨a,ha⟩ := Opens.mem_iSup.mp
      (show genericPoint V.S ∈ iSup O from hO.symm ▸ Opens.mem_top _)
    obtain ⟨f,hf⟩ := openField i (t a)
    have hf' : f ≠ 0 := fun h => (ht a).1 (hf.symm.trans (h ▸ map_zero _))
    obtain ⟨A,hA,_⟩ := principalExists _ hf'
    refine ⟨A,principalTwist hA π,fun Q hQ => ?_⟩
    rw [hA.2,(ht a).2 Q (show g Q.val ∈ O a from hQ.symm ▸ ha),← hf,
      ord,ord,ord_dominantFunctionFieldMap_of_isOpenImmersion]
    rfl
  choose A hA ha using h
  let M := D - ∑ l, c l • A l
  have hη : j (genericPoint V.S) = genericPoint U.S := by
    have : IsDominant j := ⟨j.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty j)⟩
    exact ((tfae_isDominant_of_isIntegral j).out 1 2).mp this
  have hm (P : Prime X) (hP : π P.val = genericPoint U.S) : 0 ≤ M P := by
    obtain ⟨Q,rfl⟩ := primeOnOpen i P (hs ⟨_,hη.trans hP.symm⟩)
    have hg : g Q.val = genericPoint V.S := by
      apply j.isOpenEmbedding.injective
      change (g ≫ j) Q.val = _
      rw [← he,hη]
      exact hP
    have eq := DFunLike.congr_fun heq Q
    simp only [Finsupp.sub_apply,openDiv_apply,Finset.sum_apply',Finsupp.smul_apply] at eq
    have eq' : M (primeInclusion i Q) = G Q := by
      simp only [M,Finsupp.sub_apply,Finset.sum_apply',Finsupp.smul_apply,
        fun l => ha l Q hg,← eq,sub_sub_cancel]
    exact eq'.symm ▸ hG Q
  obtain ⟨O,hO,havoid⟩ := avoidNongeneric (Y := U) (fun E : Prime X => π E.val) M.support
  have hl : RelLinEq π D M := ⟨r,c,A,hA,sub_sub_cancel _ _⟩
  obtain ⟨x,hx'⟩ := hπ (genericPoint U.S)
  have hp : π (genericPoint X.S) ∈ O :=
    ((genericPoint_specializes x).map π.continuous).mem_open O.isOpen (hx'.symm ▸ hO)
  obtain ⟨E,hE,hrel⟩ := clearVertical (π := π) (D := M) hx O hp (fun P hP => by
    by_cases h : P ∈ M.support
    · exact hm P (havoid P h hP)
    · exact (Finsupp.notMem_support_iff.mp h).ge)
  exact ⟨E,hE,hl.trans hrel⟩

end BCHM.NV
end
