module
public import BCHM.Session3.NegativeOpen
import BCHM.Session1.Linear
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport
import Mathlib.Tactic.Linarith

/-! A neighbourhood of a closed generic failure, and dlt restriction
after decreasing the boundary. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Session3.Open
open Graphs
variable {k : Type u} [Field k] {X Y W U : Variety k}

theorem neighbourhood (f : W.S ⟶ U.S) (Z : Set W.S) (hz : IsClosed Z) (x : W.S)
    (hx : f x = genericPoint U.S)
    (hcl : ∀ z ∈ Z, f z = genericPoint U.S → z ⤳ x → z = x) :
    ∃ V : W.S.Opens, x ∈ V ∧ ∀ y ∈ V, y ∈ Z → x ⤳ y := by
  have := W.compact
  have : AlgebraicGeometry.IsNoetherian W.S := {}
  obtain ⟨S,hs,hc,hi,he⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hz
  let F := {s ∈ S | x ∉ s}
  have hf : IsClosed (⋃₀ F) := Set.Finite.isClosed_sUnion (s := F) (hs.subset (Set.sep_subset _ _))
    fun s h => hc s h.1
  refine ⟨⟨_,hf.isOpen_compl⟩,fun h => ?_,fun y hV hy => ?_⟩
  · obtain ⟨s,hs,hx⟩ := Set.mem_sUnion.mp h
    exact hs.2 hx
  rw [he] at hy
  obtain ⟨s,hs,hys⟩ := Set.mem_sUnion.mp hy
  have hxs : x ∈ s := by
    by_contra hn
    exact hV (Set.mem_sUnion.mpr ⟨s,⟨hs,hn⟩,hys⟩)
  obtain ⟨z,hz⟩ := QuasiSober.sober (hi s hs) (hc s hs)
  have hzx := hz.specializes hxs
  have hg : f z = genericPoint U.S :=
    (((hzx.map f.continuous).trans (specializes_of_eq hx)).antisymm (genericPoint_specializes _)).eq
  have heq := hcl z (by rw [he]; exact Set.mem_sUnion.mpr ⟨s,hs,hz.mem⟩) hg hzx
  exact heq ▸ hz.specializes hys

theorem snc (i : Y.S ⟶ X.S) [IsOpenImmersion i] {B D : Divisor X} (x : Y.S)
    (h : SNCAt B (i x)) (hd : ∀ P, D P ≠ 0 → B P ≠ 0) : SNCAt (divisor i D) x := by
  have : IsDominant i := dominant i
  let e := (asIso (i.stalkMap x)).commRingCatIsoToRingEquiv
  obtain ⟨hr,n,t,hD,ht,j,hj,he⟩ := h
  let c : {P : Prime Y // divisor i D P ≠ 0 ∧ x ∈ P.locus} →
      {Q : Prime X // B Q ≠ 0 ∧ i x ∈ Q.locus} := fun P =>
    ⟨prime i P.val,hd _ P.property.1,
      ((specializes_iff_mem_closure.mpr P.property.2).map i.continuous).mem_closure⟩
  have hc : Function.Injective c := fun _ _ h =>
    Subtype.ext ((prime i).injective (congrArg Subtype.val h))
  refine ⟨IsRegularLocalRing.of_ringEquiv e,n,e ∘ t,?_,?_,j ∘ c,hj.comp hc,fun E => ?_⟩
  · exact (ringKrullDim_eq_of_ringEquiv e).symm.trans hD
  · rw [Set.range_comp,← Ideal.map_span,ht,IsLocalRing.map_ringEquiv_maximalIdeal]
  change LocalEquation E.val.divisor x
    (algebraMap _ Y.S.functionField (i.stalkMap x (t (j (c E)))))
  rw [← dominant_stalk]
  obtain ⟨V,hv,ha,hV⟩ := he (c E)
  refine ⟨i ⁻¹ᵁ V,hv,(map_ne_zero_iff _ (dominantFunctionFieldMap i).injective).mpr ha,
    fun F hF => ?_⟩
  rw [ord,ord_dominantFunctionFieldMap_of_isOpenImmersion]
  change E.val.divisor F = (ord (prime i F) _ : ℝ)
  rw [← hV (prime i F) hF]
  change E.val.divisor F = (prime i E.val).divisor (prime i F)
  simp [Prime.divisor,Finsupp.single_apply,(prime i).injective.eq_iff]

theorem dlt [PerfectField k] (i : Y.S ⟶ X.S) [IsOpenImmersion i]
    (hi : i ≫ X.toSpec = Y.toSpec) (hy : IsNormal Y.S)
    (hf : QFactorial X) (hf' : QFactorial Y)
    {K B D : Divisor X} (h : Dlt K B) (hd : 0 ≤ D) (hle : D ≤ B) :
    Dlt (divisor i K) (divisor i D) := by
  have hk := canonical i hi h.1.2.1.2.1
  have hx := h.1.2.1.1
  obtain ⟨V,hV,hzero⟩ := h.2
  have ht (T : Variety k) (ht : IsNormal T.S) (a : Modification T Y) (E : Prime T) :
      ∃ d, LogDiscrepancy a (divisor i K) (divisor i D) E d ∧ 0 ≤ d ∧
        (d = 0 → i (a.f E.val) ∈ V) := by
    obtain ⟨W,b,j,hw,hj,he⟩ := extend i hi a ht
    obtain ⟨e,he',hn⟩ := h.1.2.2 W hw b (prime j E)
    obtain ⟨M,hm,_⟩ := pullbackExists hx hw b _ (realCartierOfFactorial hf ((K+B)-(K+D)))
    have hpos := (hm (prime j E)).nonneg hx (sub_nonneg.mpr (add_le_add_right hle K))
    refine ⟨e+M (prime j E),discrepancy a b i j hi he ?_,add_nonneg hn hpos,?_⟩
    · obtain ⟨L,hl,hp,hc⟩ := he'
      have h' := hc.add_smul (hm (prime j E)) (-1)
      rw [neg_one_smul,← sub_eq_add_neg,sub_sub_cancel,neg_one_mul,← sub_eq_add_neg,sub_sub] at h'
      exact ⟨L,hl,hp,h'⟩
    · intro heq
      have he0 : e = 0 := by linarith
      have hh := hzero W hw b (prime j E) (he0 ▸ he')
      change (j ≫ b.f) E.val ∈ V at hh
      rw [he] at hh
      exact hh
  refine ⟨⟨fun P => hd (prime i P),⟨hy,hk,realCartierOfFactorial hf' _⟩,?_⟩,
    i ⁻¹ᵁ V,fun y h => snc i y (hV _ h) (fun P hP h0 =>
      hP (le_antisymm ((hle P).trans_eq h0) (hd P))),?_⟩
  · intro T hn a E
    obtain ⟨e,he,hpos,_⟩ := ht T hn a E
    exact ⟨e,he,hpos⟩
  · intro T hn a E hE
    obtain ⟨e,⟨L,hl,hp,hc⟩,_,h0⟩ := ht T hn a E
    obtain ⟨M,hm,hr,hc'⟩ := hE
    obtain rfl := (canonicalLift a hy hn _ hk).unique ⟨hl,hp⟩ ⟨hm,hr⟩
    have := hc.unique hc' hy
    exact h0 (by linarith)

end BCHM.Session3.Open
end
