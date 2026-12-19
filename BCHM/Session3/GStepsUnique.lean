module

public import BCHM.Session3.FlipOpen
public import BCHM.Session3.GStepsOneWall
import BCHM.Session4.NonLocus
import BCHM.Session3.OpenDiscrepancy
import BCHM.Session5.MovImage
import BCHM.Session5.Box
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport

/-!
# Following one coefficient-one prime after restricting the base

A change of boundary retaining a single unit prime can be made once on
the first spread. Its strict transforms retain the same relative class
on every spread. In particular the all-place condition on the new
boundary survives each intervening restriction to an open.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Session3.Open
variable {k : Type u} [Field k] {X Y U V : Variety k} {π : X.S ⟶ U.S}
    {ρ : Y.S ⟶ V.S} {D H : Divisor X}

theorem base_twist (i : Y.S ⟶ X.S) [IsOpenImmersion i] (h : BaseTwist π D) :
    BaseTwist (i ≫ π) (divisor i D) := by
  have := dominant i
  obtain ⟨hc,I,O,t,ho,he,g,hg,hr⟩ := h
  refine ⟨cartier i hc,I,O,fun l => dominantFunctionFieldMap i (t l),ho,?_,g,hg,?_⟩
  · intro l
    refine ⟨(map_ne_zero _).mpr (he l).1,fun P hp => ?_⟩
    rw [coeff,(he l).2 (prime i P) hp,ord,ord,ord_dominantFunctionFieldMap_of_isOpenImmersion]
    rfl
  · intro l m h
    obtain ⟨y,hy⟩ := Classical.arbitrary ((i ≫ π) ⁻¹ᵁ (O l ⊓ O m))
    have hy' : i y ∈ π ⁻¹ᵁ (O l ⊓ O m) := hy
    have : Nonempty (π ⁻¹ᵁ (O l ⊓ O m)) := ⟨⟨_,hy'⟩⟩
    rw [← map_div₀,← hr l m,← X.S.algebraMap_germ_eq_germToFunctionField hy',
      Graphs.dominant_stalk,i.germ_stalkMap_apply]
    exact (Y.S.algebraMap_germ_eq_germToFunctionField hy
      (f := (i ≫ π).app (O l ⊓ O m) (g l m).val)).symm

theorem relative (i : Y.S ⟶ X.S) [IsOpenImmersion i] (u : V.S ⟶ U.S)
    (h : i ≫ π = ρ ≫ u) (he : RelLinEq π D H) :
    RelLinEq ρ (divisor i D) (divisor i H) := by
  apply NV.linearOnImage h.symm
  obtain ⟨n,c,A,hA,he⟩ := he
  refine ⟨n,c,fun l => divisor i (A l),fun l => base_twist i (hA l),?_⟩
  ext P
  simpa only [Finsupp.sub_apply,Finsupp.finsetSum_apply,Finsupp.smul_apply,coeff]
    using congrArg (fun G : Divisor X => G (prime i P)) he

end BCHM.Session3.Open

namespace BCHM.Graphs.Single
open Session3 Directed
variable {k : Type u} [Field k] [IsAlgClosed k] {U V : Variety k}
    {s : Stage U} {t : Stage V} {P : Prime s.X}

theorem plt (A : OpenReplacement s P) : Plt s.K A.B := by
  refine ⟨A.pair.1,fun T ht a E hex d hd => ?_⟩
  obtain ⟨e,he,hle⟩ := A.pair.1.2.2 T ht a E
  have h : 0 ≤ d := hle.trans_eq (Session4.discrepancyUnique A.pair.1.2.1 ht he hd)
  exact h.lt_of_ne fun hz => hex (by
    rw [A.unique T ht a E (hz.symm ▸ hd),P.property])

theorem only (A : OpenReplacement s P) (Q : Prime s.X) : A.B Q = 1 ↔ Q = P := by
  refine ⟨fun he => Subtype.ext (A.unique s.X A.pair.1.2.1.1 (.identity s.X) Q ?_),
    fun h => h.symm ▸ A.unit⟩
  refine ⟨s.K,A.pair.1.2.1.2.1,fun R E h => congrArg s.K (Subtype.ext h),?_⟩
  obtain ⟨d,hd,_⟩ := pullbackCoeffUnique A.pair.1.2.1.1 A.pair.1.2.1.1
    (.identity s.X) Q _ A.pair.1.2.1.2.2
  rw [identityCoeff _ _ hd] at hd
  simpa [he,add_comm] using hd

theorem restrict_zero (j : t.X.S ⟶ s.X.S) [IsOpenImmersion j]
    (hj : j ≫ s.X.toSpec = t.X.toSpec)
    (hk : ProperRestriction j s.K t.K)
    (Q : Prime t.X) (hq : t.B Q = 1) (A : OpenReplacement s (Open.prime j Q)) :
    Dlt t.K (Open.divisor j A.B) ∧ UniqueZero t.K (Open.divisor j A.B) Q := by
  have ek : t.K = Open.divisor j s.K := Finsupp.ext ((Open.proper j).mp hk).2
  have hc := Open.plt j hj t.pair.1.2.1.1 t.fac (plt A)
  rw [← ek] at hc
  have hu : UniqueZero t.K (Open.divisor j A.B) Q := by
    intro T hT a E hE
    obtain ⟨W,b,i,hW,hi,he⟩ := Open.extend j hj a hT
    obtain ⟨d,hd,_⟩ := A.pair.1.2.2 W hW b (Open.prime i E)
    have hd' := Open.discrepancy a b j i hj he hd
    rw [← ek] at hd'
    have hzero := Session4.discrepancyUnique hc.1.2.1 hT hd' hE
    have hz : b.f (i E.val) = j Q.val := A.unique W hW b _ (hzero ▸ hd)
    apply j.isOpenEmbedding.injective
    change (a.f ≫ j) E.val = _
    rw [← he]
    exact hz
  exact ⟨dlt_of_unique t.pair hq hc.1 hu,hu⟩

theorem restrict (j : t.X.S ⟶ s.X.S) [IsOpenImmersion j] (u : V.S ⟶ U.S)
    (hj : j ≫ s.X.toSpec = t.X.toSpec) (hsq : j ≫ s.π = t.π ≫ u)
    (hk : ProperRestriction j s.K t.K) (hb : ProperRestriction j s.B t.B)
    (Q : Prime t.X) (hq : t.B Q = 1) (A : OpenReplacement s (Open.prime j Q)) :
    ∃ B : OpenReplacement t Q, B.B = Open.divisor j A.B := by
  have eb : t.B = Open.divisor j s.B := Finsupp.ext ((Open.proper j).mp hb).2
  obtain ⟨hd,hu⟩ := restrict_zero j hj hk Q hq A
  have hr := Open.relative j u hsq A.rel
  rw [← eb] at hr
  exact ⟨⟨_,hd,hr,A.unit,hu⟩,rfl⟩

/-- The initial choice preserves half of the original fractional boundary.
The same estimate applies to any scaling divisor bounded by that fraction. -/
theorem start {p : ℕ} [CharP k p] (hp : p.Prime)
    (h : AmpleFraction s.π s.B) (hP : s.B P = 1) :
    ∃ A : OpenReplacement s P, (1/2 : ℝ) • Fraction s.B ≤ Fraction A.B ∧
      AmpleFraction s.π A.B := by
  obtain ⟨H,hH,ha,hf⟩ := h
  obtain ⟨G,hG,he,hu,hl⟩ := one_unit hp s.proj s.fac s.pair hP hH ha hf
    (half_pos one_pos) le_rfl
  let A : OpenReplacement s P := ⟨G,hG,he,(hu P).mpr rfl,dlt_unique hp hG hu⟩
  have hc : 0 < (1/2:ℝ) := half_pos one_pos
  have hl' : (1/2:ℝ) • s.B ≤ G := by
    rwa [show (1:ℝ)-1/2 = 1/2 by norm_num] at hl
  have hf' : (1/2:ℝ) • Fraction s.B ≤ Fraction G := by
    intro Q
    by_cases hq : G Q = 1
    · rw [(hu Q).mp hq]
      simp [Fraction,hP,(hu P).mpr rfl]
    simpa only [Fraction,Finsupp.filter_apply,if_pos hq] using
      ((smul_le_smul_of_nonneg_left (fraction_le s.pair.1.1) hc.le).trans hl') Q
  exact ⟨A,hf',_,smul_nonneg hc.le hH,Session5.scaleAmple ha hc,
    (smul_le_smul_of_nonneg_left hf hc.le).trans hf'⟩

end BCHM.Graphs.Single
end
