module

public import BCHM.Divisors
public import BCHM.Session3.OpenDiscrepancy
import BCHM.Session3.FlipPositivity
import BCHM.Session3.SpreadGeometry
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport
import Mathlib.Tactic.Linarith

/-! Restriction of a dlt pair to an open subvariety, independently
of the existence of any of the wall models. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Comparison.CrossingLocal
open Session3.Open
variable {k : Type u} [Field k] {X Y V W : Variety k}

private theorem snc (i : W.S ⟶ X.S) [IsOpenImmersion i]
    {B : Divisor X} (x : W.S) (hb : SNCAt B (i x)) : SNCAt (divisor i B) x := by
  have : IsDominant i := ⟨i.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty i)⟩
  obtain ⟨hr,n,t,hn,hs,j,hj,he⟩ := hb
  let e := (asIso (i.stalkMap x)).commRingCatIsoToRingEquiv
  let a : {P : Prime W // divisor i B P ≠ 0 ∧ x ∈ P.locus} →
      {P : Prime X // B P ≠ 0 ∧ i x ∈ P.locus} :=
    fun P => ⟨prime i P.val,P.property.1,specializes_iff_mem_closure.mp
      ((specializes_iff_mem_closure.mpr P.property.2).map i.continuous)⟩
  refine ⟨IsRegularLocalRing.of_ringEquiv e,n,e ∘ t,e.ringKrullDim.symm.trans hn,?_,
    j ∘ a, hj.comp (fun _ _ h => Subtype.ext ((prime i).injective
      (congrArg Subtype.val h))),?_⟩
  · rw [Set.range_comp]
    exact (Ideal.map_span (f := e.toRingHom) (s := Set.range t)).symm.trans
      (by rw [hs]; exact IsLocalRing.map_maximalIdeal_of_surjective _ e.surjective)
  · intro P
    obtain ⟨A,hA,hz,ht⟩ := he (a P)
    let s := t (j (a P))
    let f := algebraMap _ X.S.functionField s
    have heq : algebraMap _ W.S.functionField (e s) = dominantFunctionFieldMap i f :=
      (Graphs.dominant_stalk i x s).symm
    change LocalEquation P.val.divisor x (algebraMap _ W.S.functionField (e s))
    rw [heq]
    refine ⟨i ⁻¹ᵁ A,hA,(map_ne_zero (dominantFunctionFieldMap i)).mpr hz,fun Q hQ => ?_⟩
    have hd : P.val.divisor Q = (a P).val.divisor (prime i Q) := by
      simp [Prime.divisor,a,Finsupp.single_apply,(prime i).injective.eq_iff]
    rw [hd,ht (prime i Q) hQ]
    exact congrArg Int.cast (ord_dominantFunctionFieldMap_of_isOpenImmersion i f Q.val).symm

theorem dlt_on_open [IsAlgClosed k] (i : Y.S ⟶ X.S) [IsOpenImmersion i]
    (hi : i ≫ X.toSpec = Y.toSpec) (hy : IsNormal Y.S)
    {K B : Divisor X} (h : Dlt K B) : Dlt (divisor i K) (divisor i B) := by
  have hk := canonical i hi h.1.2.1.2.1
  have hcart : RCartier (divisor i K + divisor i B) := by
    obtain ⟨n,c,A,F,hF,_,he⟩ := restrict_real i h.1.2.1.2.2
    refine ⟨n,c,F,fun j => (hF j).2.1,?_⟩
    rw [← he]
    ext
    rfl
  obtain ⟨U,hU,hs⟩ := h.2
  refine ⟨⟨fun P => h.1.1 (prime i P),⟨hy,hk,hcart⟩,?_⟩,
    i ⁻¹ᵁ U,fun x hx => snc i x (hU (i x) hx),?_⟩
  · intro T ht a E
    obtain ⟨Z,b,j,hz,hj,he⟩ := extend i hi a ht
    obtain ⟨d,hd,hd'⟩ := h.1.2.2 Z hz b (prime j E)
    exact ⟨d,discrepancy a b i j hi he hd,hd'⟩
  · intro T ht a E hd
    obtain ⟨Z,b,j,hz,hj,he⟩ := extend i hi a ht
    obtain ⟨d,hd',_⟩ := h.1.2.2 Z hz b (prime j E)
    obtain ⟨L,hl,hp,hc⟩ := hd
    obtain ⟨M,hm,hr,hc'⟩ := discrepancy a b i j hi he hd'
    obtain rfl := (canonicalLift a hy ht _ hk).unique ⟨hl,hp⟩ ⟨hm,hr⟩
    have heq := hc.unique hc' hy
    have hd0 : d = 0 := by linarith
    subst d
    change (a.f ≫ i) E.val ∈ U
    rw [← he]
    exact hs Z hz b _ hd'

end BCHM.Comparison.CrossingLocal
end
end
