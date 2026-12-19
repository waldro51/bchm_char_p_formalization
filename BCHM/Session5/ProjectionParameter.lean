module

public import BCHM.Session5.Origin
public import BCHM.Session5.ProjectionClear
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-! The pencil parameter removes one transcendence degree. Translating an
affine chart by a closed point in the domain of the pencil puts its
origin outside the generic member. -/
@[expose] public noncomputable section
open scoped Classical
open Cardinal MvPolynomial
universe u
namespace BCHM.NR.Projection
variable {k R E : Type u} [Field k] [CommRing R] [Algebra k R] [Field E] [Algebra k E]
  {n m : ℕ}

theorem parameterDegree (y : E) (hy : Transcendental k y)
    (hd : Algebra.trdeg k E = ↑(n+1 : ℕ)) :
    Algebra.trdeg (IntermediateField.adjoin k {y}) E = n := by
  let K := IntermediateField.adjoin k {y}
  let r : K := ⟨y,IntermediateField.subset_adjoin k _ (Set.mem_singleton _)⟩
  have hr : Transcendental k r := by
    apply transcendental_iff.mpr
    intro p hp
    apply transcendental_iff.mp hy p
    exact (Polynomial.aeval_algHom_apply K.val r p).trans (by rw [hp,map_zero])
  have htop : IntermediateField.adjoin k {r} = ⊤ := by
    let B := IntermediateField.adjoin k {r}
    have hle : K ≤ B.map K.val := by
      apply IntermediateField.adjoin_le_iff.mpr
      exact Set.singleton_subset_iff.mpr
        ⟨r,IntermediateField.subset_adjoin k _ (Set.mem_singleton _),rfl⟩
    apply top_unique
    intro a _
    obtain ⟨b,hb,e⟩ := hle a.property
    exact (show b = a from Subtype.ext e) ▸ hb
  have ha : Algebra.IsAlgebraic (Algebra.adjoin k {r}) K := by
    constructor
    intro a
    have hm : a ∈ IntermediateField.adjoin k {r} := by rw [htop]; trivial
    obtain ⟨b,hb,c,hc,e⟩ := IntermediateField.mem_adjoin_iff_div.mp hm
    rw [e,div_eq_mul_inv]
    exact (isAlgebraic_algebraMap (A := K) (⟨b,hb⟩ : Algebra.adjoin k {r})).mul
      (IsAlgebraic.inv_iff.mpr
        (isAlgebraic_algebraMap (A := K) (⟨c,hc⟩ : Algebra.adjoin k {r})))
  have hdim : Algebra.trdeg k K = 1 := by
    apply le_antisymm
    · simpa using Algebra.IsAlgebraic.trdeg_le_cardinalMk k ({r} : Set K)
    apply Cardinal.one_le_iff_pos.mpr
    apply pos_of_ne_zero
    intro h
    exact hr ((trdeg_eq_zero_iff.mp h).isAlgebraic _)
  have : FaithfulSMul k K := (faithfulSMul_iff_algebraMap_injective k K).mpr (RingHom.injective _)
  have : FaithfulSMul K E := (faithfulSMul_iff_algebraMap_injective K E).mpr (RingHom.injective _)
  rw [← trdeg_add_eq k K (A := E),hdim,add_comm,Nat.cast_add,Nat.cast_one] at hd
  exact (Cardinal.add_right_inj_of_lt_aleph0 Cardinal.one_lt_aleph0).mp hd

theorem chartEquation (z : Fin m → R) (hz : Algebra.adjoin k (Set.range z) = ⊤)
    (α : R →ₐ[k] E) (φ : R →ₐ[k] k) (hφ : ∀ j, φ (z j) = 0)
    (y : E) (hy : Transcendental k y) (a b : R) (he : α a = y * α b) (hb : φ b ≠ 0) :
    let K := IntermediateField.adjoin k {y}
    ∃ p : MvPolynomial (Fin m) K, aeval (α ∘ z) p = 0 ∧ aeval (fun _ => (0 : K)) p ≠ 0 := by
  let K := IntermediateField.adjoin k {y}
  let r : K := ⟨y,IntermediateField.subset_adjoin k _ (Set.mem_singleton _)⟩
  let ev : MvPolynomial (Fin m) K →ₐ[K] E := aeval (α ∘ z)
  let e₀ : MvPolynomial (Fin m) K →ₐ[K] E := aeval (fun _ => 0)
  have gen (x : R) : ∃ p, ev p = α x ∧ e₀ p = algebraMap k E (φ x) := by
    have hx : x ∈ Algebra.adjoin k (Set.range z) := by rw [hz]; trivial
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨j,rfl⟩ := hx
      exact ⟨X j,aeval_X _ _,by simp [e₀,hφ]⟩
    | algebraMap c =>
      exact ⟨C (algebraMap k K c),by simp [ev,← IsScalarTower.algebraMap_apply],
        by simp [e₀,← IsScalarTower.algebraMap_apply]⟩
    | add _ _ _ _ hu hv =>
      obtain ⟨p,hp,hp'⟩ := hu
      obtain ⟨q,hq,hq'⟩ := hv
      exact ⟨p+q,by rw [map_add,hp,hq,map_add],by rw [map_add,hp',hq',map_add,map_add]⟩
    | mul _ _ _ _ hu hv =>
      obtain ⟨p,hp,hp'⟩ := hu
      obtain ⟨q,hq,hq'⟩ := hv
      exact ⟨p*q,by rw [map_mul,hp,hq,map_mul],by rw [map_mul,hp',hq',map_mul,map_mul]⟩
  obtain ⟨p,hp,hp'⟩ := gen a
  obtain ⟨q,hq,hq'⟩ := gen b
  let g := p - C r*q
  refine ⟨g,?_,?_⟩
  · change ev g = 0
    unfold g
    rw [map_sub,map_mul,hp,hq,he,sub_eq_zero]
    exact congrArg (· * α b) (aeval_C _ r).symm
  have hn : e₀ g ≠ 0 := by
    unfold g
    rw [map_sub,map_mul,hp',hq',sub_ne_zero]
    intro h
    have he' : algebraMap k E (φ a) = y * algebraMap k E (φ b) :=
      h.trans (congrArg (· * algebraMap k E (φ b)) (aeval_C _ r))
    have hy' : algebraMap k E (φ a / φ b) = y := by
      rw [map_div₀,div_eq_iff ((map_ne_zero _).mpr hb)]
      exact he'
    exact hy (hy' ▸ isAlgebraic_algebraMap (x := φ a / φ b))
  intro h
  apply hn
  have h' : Algebra.ofId K E (aeval (fun _ => (0 : K)) g) = 0 :=
    (congrArg (Algebra.ofId K E) h).trans (map_zero _)
  have h'' := (comp_aeval_apply (fun _ => (0 : K)) (Algebra.ofId K E) g).symm.trans h'
  simp only [map_zero] at h''
  exact h''

end BCHM.NR.Projection
end
