module

public import BCHM.Session5.MovFieldSpan
import BCHM.Session5.MovActions
import Mathlib.RingTheory.Localization.Integral
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.Algebra.MonoidAlgebra.Cardinal
import Mathlib.Data.Finsupp.Encodable

/-! Countable fields of definition, preserving finite generation and a
bound on transcendence degree. Only polynomials in fixed finite sets of
generators and relations among their subsets are needed. -/
@[expose] public noncomputable section
open scoped Classical TensorProduct
universe u
namespace BCHM.NV.FieldJet
variable {K : Type u} [Field K] {Ω : Type u} [Field Ω] [Algebra K Ω]
    {R S E : Type u} [Field R] [Field S] [Field E]
    [Algebra K R] [Algebra K S] [Algebra K E]

open scoped IntermediateField.algebraAdjoinAdjoin
open MvPolynomial

lemma represented (T : Finset E) [Algebra Ω E]
    (h : IntermediateField.adjoin Ω (T : Set E) = ⊤) (z : E) :
    ∃ p q : MvPolynomial T Ω,
      z = aeval (Subtype.val : T → E) p / aeval (Subtype.val : T → E) q := by
  let t : T → E := Subtype.val
  have hz : z ∈ IntermediateField.adjoin Ω (Set.range t) := by
    rw [show Set.range t = (T : Set E) from Subtype.range_val,h]
    exact IntermediateField.mem_top
  rw [IntermediateField.mem_adjoin_iff_div,Algebra.adjoin_range_eq_range_aeval] at hz
  obtain ⟨_,⟨p,rfl⟩,_,⟨q,rfl⟩,he⟩ := hz
  exact ⟨p,q,he⟩

theorem countable_of_finite [Countable K] [Algebra.EssFiniteType K E] : Countable E := by
  obtain ⟨T,hT⟩ := IntermediateField.fg_top_iff.mpr (inferInstance : Algebra.EssFiniteType K E)
  let f (a : MvPolynomial T K × MvPolynomial T K) :=
    aeval (Subtype.val : T → E) a.1 / aeval (Subtype.val : T → E) a.2
  apply Function.Surjective.countable (f := f)
  intro z
  obtain ⟨a,b,he⟩ := represented T hT z
  exact ⟨(a,b),he.symm⟩

variable {k : Type u} [Field k] [Algebra k E]

lemma coefficients {ι : Type*} (x : ι → E) (p : MvPolynomial ι k) (F : Subfield k)
    (h : (p.coeffs : Set k) ⊆ F) :
    ∃ q : MvPolynomial ι F, aeval x q = aeval x p ∧ p = q.map F.subtype := by
  have h' : (p.coeffs : Set k) ⊆ F.subtype.range := fun a ha => ⟨⟨a,h ha⟩,rfl⟩
  obtain ⟨q,rfl⟩ := MvPolynomial.mem_range_map_iff_coeffs_subset.mpr h'
  exact ⟨q,MvPolynomial.map_aeval_eq_aeval_map F.subtype (RingHom.id E) rfl q x,rfl⟩

lemma markIndependent {ι : Type*} (x : ι → E) :
    ∃ S : Set k, S.Countable ∧ ∀ F : Subfield k, S ⊆ F →
      AlgebraicIndependent F x → AlgebraicIndependent k x := by
  by_cases h : AlgebraicIndependent k x
  · exact ⟨∅,Set.countable_empty,fun _ _ _ => h⟩
  obtain ⟨p,q,hp,hq⟩ := Function.not_injective_iff.mp h
  refine ⟨(p.coeffs : Set k) ∪ q.coeffs,
    p.coeffs.finite_toSet.countable.union q.coeffs.finite_toSet.countable,?_⟩
  intro F hF h'
  obtain ⟨p',hp',ep⟩ := coefficients x p F (Set.Subset.trans Set.subset_union_left hF)
  obtain ⟨q',hq',eq⟩ := coefficients x q F (Set.Subset.trans Set.subset_union_right hF)
  exact (hq (ep.trans ((congrArg (MvPolynomial.map F.subtype)
    (h' (hp'.trans (hp.trans hq'.symm)))).trans eq.symm))).elim

lemma markElement (T : Finset E) (ht : IntermediateField.adjoin k (T : Set E) = ⊤)
    (z : E) : ∃ S : Set k, S.Countable ∧ ∀ F : Subfield k, S ⊆ F →
      z ∈ IntermediateField.adjoin F (T : Set E) := by
  obtain ⟨p,q,h⟩ := represented T ht z
  refine ⟨(p.coeffs : Set k) ∪ q.coeffs,
    p.coeffs.finite_toSet.countable.union q.coeffs.finite_toSet.countable,?_⟩
  intro F hF
  obtain ⟨p',hp',_⟩ := coefficients Subtype.val p F (Set.Subset.trans Set.subset_union_left hF)
  obtain ⟨q',hq',_⟩ := coefficients Subtype.val q F (Set.Subset.trans Set.subset_union_right hF)
  rw [IntermediateField.mem_adjoin_iff_div,← Subtype.range_val (s := (T : Set E)),
    Algebra.adjoin_range_eq_range_aeval]
  exact ⟨_,⟨p',rfl⟩,_,⟨q',rfl⟩,h.trans (congrArg₂ (· / ·) hp'.symm hq'.symm)⟩

set_option maxHeartbeats 1000000 in
lemma trdegBound (T : Finset E) (F : Subfield k)
    (h : ∀ n : ℕ, ∀ x : Fin n → T, AlgebraicIndependent F (fun i => (x i).val) →
      AlgebraicIndependent k (fun i => (x i).val)) :
    Algebra.trdeg F (IntermediateField.adjoin F (T : Set E)) ≤ Algebra.trdeg k E := by
  let L := IntermediateField.adjoin F (T : Set E)
  let U : Set L := {z | z.val ∈ T}
  have hu : IntermediateField.adjoin F U = ⊤ := by
    have he : L.val '' U = (T : Set E) := by
      ext x
      constructor
      · rintro ⟨x,hx,rfl⟩; exact hx
      intro hx
      exact ⟨⟨x,IntermediateField.subset_adjoin _ _ hx⟩,hx,rfl⟩
    have hg := IntermediateField.adjoin_map F U L.val
    rw [he] at hg
    apply top_unique
    intro x _
    have hm : x.val ∈ IntermediateField.map L.val (IntermediateField.adjoin F U) :=
      hg.symm ▸ x.property
    obtain ⟨z,hz,hze⟩ := hm
    exact L.val.injective hze ▸ hz
  have : Algebra.IsAlgebraic (Algebra.adjoin F U) L :=
    (IsFractionRing.comap_isAlgebraic_iff (K := IntermediateField.adjoin F U)).mpr
      (by rw [hu]; infer_instance)
  have : FaithfulSMul F L := (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap F L).injective
  obtain ⟨s,hs,hb⟩ := exists_isTranscendenceBasis_subset (R := F) U
  have : Algebra.EssFiniteType F L := IntermediateField.essFiniteType_iff.mpr
    (IntermediateField.fg_adjoin_of_finite T.finite_toSet)
  have := finite_of_isTranscendenceBasis hb
  let _ := Fintype.ofFinite s
  let e := Fintype.equivFin s
  let t : s → T := fun z => ⟨z.val.val,hs z.property⟩
  have hi : AlgebraicIndependent F (fun i => (t i).val) :=
    hb.1.map (f := L.val) L.val.injective.injOn
  have hk := h _ (t ∘ e.symm) (hi.comp _ e.symm.injective)
  have hk' : AlgebraicIndependent k (fun i => (t i).val) := by
    simpa only [Function.comp_def,Equiv.symm_apply_apply] using hk.comp e e.injective
  exact hb.cardinalMk_eq_trdeg.ge.trans hk'.cardinalMk_le_trdeg

theorem fieldModel [Algebra.EssFiniteType k E] (U : Set E) (hu : U.Countable) :
    ∃ (F : Subfield k) (L : IntermediateField F E), Countable F ∧ Countable L ∧
      Algebra.EssFiniteType F L ∧ U ⊆ L ∧ Algebra.trdeg F L ≤ Algebra.trdeg k E := by
  obtain ⟨T,hT⟩ := IntermediateField.fg_top_iff.mpr (inferInstance : Algebra.EssFiniteType k E)
  have : Countable U := hu.to_subtype
  choose S hS hs using fun z : U => markElement T hT z.val
  choose R hR hr using fun (n : ℕ) (x : Fin n → T) =>
    markIndependent (k := k) (fun i => (x i).val)
  obtain ⟨F,hF,hc⟩ := countableFieldOfDefinition
    ((⋃ z, S z) ∪ (⋃ n, ⋃ x, R n x))
    ((Set.countable_iUnion hS).union (Set.countable_iUnion fun n => Set.countable_iUnion (hR n)))
  let L := IntermediateField.adjoin F (T : Set E)
  have : Algebra.EssFiniteType F L := IntermediateField.essFiniteType_iff.mpr
    (IntermediateField.fg_adjoin_of_finite T.finite_toSet)
  refine ⟨F,L,hc,countable_of_finite (K := F),this,?_,trdegBound T F ?_⟩
  · exact fun z hz => hs ⟨z,hz⟩ F fun a ha => hF (.inl (Set.mem_iUnion.mpr ⟨_,ha⟩))
  exact fun n x => hr n x F fun a ha =>
    hF (.inr (Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr ⟨x,ha⟩⟩))

end BCHM.NV.FieldJet
end

